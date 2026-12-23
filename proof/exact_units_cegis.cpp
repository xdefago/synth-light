// Exact distances with a unit for each robot: exact_cegis.cpp with the options below.
// Experiment of 2026-12-22, not in the paper.
//
// Each robot has its own unit, a whole number of grid points. A robot reads the distance
// in its own unit: a multiple of the unit is an exact reading, anything else lies in an
// open interval between two of them, where an entry is a step value, as in exact_cegis.cpp.
// It moves by whole numbers of its own unit. With coprime units a, b and a table up to N,
// below their least common multiple, no distance is exact for both robots.
//
//   units=a,b    the units of robots 0 and 1, in grid points (default 1,1). The option may be
//                repeated: a table is refuted if it is refuted for one of the pairs.
//   allstarts    start at every grid distance; default: at the distances that are an exact
//                reading, a multiple of step=S, for at least one robot.
//   table=FILE   check the table of FILE (lines "own read D next m") for each unit pair, and
//                print SOLVES, a fair cycle without gathering, or a Look outside the table.
//   FILL=1       (environment) a same-colour entry at a non-integer distance may also keep
//                and move away by N, which leaves the table; the published tables of option
//                simple use this value for the entries that are never read.
//   Option multi is refused.
//
// Results (FD=1, step=2, simple): with equal units the program gives the published result
// for N=2 (no table, 503 refutations). N=4 with FILL=1: equal units, a table after 172,028
// refutations (1,800 states); units=5,4, no table (171,133 refutations, 17,156 by an endless
// simple run). The tables found with equal units leave the table with units 5,4 and 4,5.
// Without simple, tables exist with units 3,2 (N=2), 4,3 (N=3) and 5,4 (N=4); they keep and
// stay at non-integer distances, which Corollary thm:fixed(2) forbids.
// Caveat: an entry at a non-integer distance cannot halve or reach, so this says little
// about algorithms that do.
//
//   c++ -O2 -std=c++17 -o exact_units_cegis exact_units_cegis.cpp
//   FILL=1 FD=1 ./exact_units_cegis 4 step=2 simple units=5,4
//
// The header of exact_cegis.cpp follows.
//
// Exact distances (paper, Section 9, paragraph "Exact distances"): two-colour tables
// on a lattice, synthesised against the asynchronous adversary with regular lights.
//
// Model. Two robots on a line, fixed common unit, adversarial orientation. Positions are
// doubled: an even coordinate is a lattice point, an odd one a point inside an open unit
// interval. A robot that Looks and finds the other one at doubled distance D > 0 uses the
// entry f[own][read][D] = (next colour, m) and heads for pos + 2*m*sign(p - pos), i.e. m
// whole units towards the point p where it saw the other robot (m < 0: away). Odd D are the
// open intervals between two integer distances: there an entry is a step value, the same
// on the whole interval. D = 0 (the other robot stands at the same point without being
// settled there): the robot stays, and the next colour is an entry. Moves are rigid
// (allowed for every delta), so idle robots always stand at lattice points.
// Phases LOOK, BW, EW, BM, EM as in Definition def:step. In the write window (EW) a Look
// reads either colour (regular lights; option atomic: only the old one). A robot in flight
// is read anywhere on its segment, at every Look and in any order (Definition def:places);
// option mono: only at a point that advances monotonically; option noflight: no Look while
// the other robot flies.
//
// Starts: both robots idle, any colours, at lattice distance S, 2S, ... <= N (step=S), or
// only up to K with smax=K.
// The adversary wins by a Look at a distance > N (outside the table), by an escape (below),
// or by a fair cycle: a strongly connected set of non-gathered states with events of both
// robots. Gathered = both robots at one point and settled there (Definition def:gathered).
//
// Method. z3 (on the PATH, read through a pipe) proposes a whole table; the explicit-state
// explorer refutes it or reports a survivor; a refutation gives a constraint: not all the
// entries used on a path from a start to the cycle (or to the Look outside the table) and
// around the cycle. "NO SURVIVOR" means that z3 found the constraints unsatisfiable.
//
// Restrictions on the entries at non-integer distances (odd D):
//   ignore            every such entry stays and keeps the colour
//   iv=c,g,nc,m       every such entry of (own c, read g) is (nc, m)
//   inpl=c,g,D        the entry of (c, g) at doubled distance D flips in place
//   esc=c,g           a Look by colour c reading g at a non-integer distance is an escape
//   escd=c,g,D        the same at doubled distance D only
// (colours: 0 = W, 1 = B). An escape stands for a move by a length outside the field K.
//
// Option simple: the necessary conditions that every algorithm of the open case meets.
// Corollary thm:fixed(2): no same-colour entry keeps and stays, or keeps and reaches (left
// out of the domains); (3): at no doubled distance do both colours stay or reach (a
// constraint given to z3 once). Lemma lem:simple: before each exploration the simple run
// from every colour and doubled distance is followed (a solo step where the entry keeps, a
// synchronous step where it flips) while it stays in the table, does not reach 0 and meets
// no escape; if it comes back to a colour and distance already seen, the run is endless and
// its entries become the constraint. Option multi: explore each start on its own and add a
// constraint for every start refuted (same verdict, fewer iterations); with simple, every
// endless simple run found is added at once. Environment FD=1 asks z3 for the finite-domain
// logic, which is faster on these problems.
//
// Output: the table found, also written to out=FILE (default survivor.txt) as lines
// "own read D next m"; proof/exact_verify.py checks such a file independently.
//
//   c++ -O2 -std=c++17 -o exact_cegis exact_cegis.cpp
//   ./exact_cegis N [step=S] [smax=K] [atomic] [mono|noflight] [ignore] [iv=..] [inpl=..]
//                   [esc=..] [escd=..] [simple] [multi] [out=FILE] [maxit=K]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <string>
#include <unistd.h>
#include <sys/wait.h>
#include <chrono>
using namespace std;

enum { LOOK, BW, EW, BM, EM };
static int N, DMAX, STEP = 1, SMAX = 0;
static int UN[2] = {2, 2};                       // own unit of each robot, in doubled grid coordinates
static vector<pair<int,int>> UNITS;              // unit pairs to test (grid units)
static string TABF;                                // table=FILE: check this table only
static bool ALLSTARTS = false;                   // starts at every grid distance, not only the exact ones
static inline int rdclass(int i, int delta) { return delta % UN[i] == 0 ? 2 * (delta / UN[i]) : 2 * (delta / UN[i]) + 1; }
static vector<int> start_list() {
    vector<int> v; int lim = N * min(UN[0], UN[1]);
    for (int d = 2; d <= lim; d += 2) {
        bool ex = (d % (UN[0] * STEP) == 0) || (d % (UN[1] * STEP) == 0);
        if (ALLSTARTS || ex) v.push_back(d);
    }
    return v;
}

static int ONLYC0 = -1, ONLYC1 = -1, ONLYD = -1;   // multi: explore one start at a time
static bool MULTI = false;   // smax=K (SMAX): starts only up to K (default N)
static bool ATOMIC = false, NOFLIGHT = false, FREE = true;
static string OUTF = "survivor.txt";
static bool IGNORE = false;                         // ignore
static bool SIMPLE = false;                         // simple: Corollary thm:fixed and Lemma lem:simple at every distance
static long long nSimple = 0;
static bool ESC[2][2];                              // esc=c,g
static bool ESCD[2][2][256];                        // escd=c,g,D
static bool INPL[2][2][256];                        // inpl=c,g,D
static int FORCE[2][2][2]; static bool FORCED[2][2];   // iv=c,g,nc,m

// entries: id(c,g,D) for D = 0..DMAX; value index v -> (nc, m)
static int nEnt;
static inline int eid(int c, int g, int D) { return (c * 2 + g) * (DMAX + 1) + D; }
static vector<vector<pair<int,int>>> dom;   // dom[id] = list of (nc, m)
static vector<int> val;                     // current assignment: index into dom

struct Robot { int16_t pos, dest, cur; int8_t col, ph, ncol; };
struct State { Robot r[2]; };

static inline uint64_t key(const State &s) {
    uint64_t k = 0;
    for (int i = 0; i < 2; i++) {
        const Robot &a = s.r[i];
        k = (k << 8) | (uint64_t)(a.pos & 255);
        k = (k << 1) | (uint64_t)a.col;
        k = (k << 3) | (uint64_t)a.ph;
        k = (k << 1) | (uint64_t)a.ncol;
        k = (k << 8) | (uint64_t)(a.dest & 255);
        k = (k << 8) | (uint64_t)(a.cur & 255);
    }
    return k;
}

static State normalise(State s) {
    int lo = 100000, hi = -100000;
    for (int i = 0; i < 2; i++) {
        const Robot &a = s.r[i];
        int v[3] = {a.pos, a.dest, a.cur};
        for (int x : v) { lo = min(lo, x); hi = max(hi, x); }
    }
    if (lo & 1) lo--;
    State a = s, b = s;
    for (int i = 0; i < 2; i++) { a.r[i].pos -= lo; a.r[i].dest -= lo; a.r[i].cur -= lo; }
    int tot = hi - lo; if (tot & 1) tot++;
    for (int i = 0; i < 2; i++) {
        b.r[i].pos = tot - a.r[i].pos; b.r[i].dest = tot - a.r[i].dest; b.r[i].cur = tot - a.r[i].cur;
    }
    if (tot > 250) { fprintf(stderr, "coordinate overflow\n"); exit(1); }
    return key(a) <= key(b) ? a : b;
}

static inline bool settled_at(const Robot &a, int p) {
    if (a.ph == LOOK) return a.pos == p;
    if (a.ph == EM) return false;
    return a.pos == p && a.dest == p;
}
static inline bool gathered(const State &s) {
    return settled_at(s.r[0], s.r[0].pos) && settled_at(s.r[1], s.r[0].pos);
}

struct Succ { State s; int who; int ent; };
static bool oob;

static void successors(const State &st, int i, vector<Succ> &out) {
    const Robot &me = st.r[i];
    const Robot &ot = st.r[1 - i];
    Robot n = me;
    switch (me.ph) {
    case LOOK: {
        int cols[2], nc = 0;
        if (NOFLIGHT && ot.ph == EM) return;
        if (!ATOMIC && ot.ph == EW && ot.ncol != ot.col) { cols[0] = ot.col; cols[1] = ot.ncol; nc = 2; }
        else { cols[0] = (ot.ph == BM || ot.ph == EM) ? ot.ncol : ot.col; nc = 1; }
        int plist[512], np = 0;
        if (FREE && ot.ph == EM) {
            // Definition def:places: anywhere on the segment, at every Look, in any order
            int lo = min(ot.pos, ot.dest), hi = max(ot.pos, ot.dest);
            for (int q = lo; q <= hi; q++) plist[np++] = q;
        } else plist[np++] = (ot.ph == EM) ? ot.cur : ot.pos;
        for (int pi = 0; pi < np; pi++) {
        int p = plist[pi];
        int D = rdclass(i, abs(p - me.pos));
        if (D > DMAX) { oob = true; return; }
        for (int k = 0; k < nc; k++) {
            int g = cols[k];
            if ((D % 2) && (ESC[me.col][g] || ESCD[me.col][g][D])) { oob = true; return; }
            int id = eid(me.col, g, D);
            auto [ncol, m] = dom[id][val[id]];
            n = me;
            n.ncol = ncol;
            if (D == 0) n.dest = me.pos;
            else { int sg = p > me.pos ? 1 : -1; n.dest = me.pos + UN[i] * m * sg; }
            n.ph = BW; n.cur = me.pos;
            State t = st; t.r[i] = n; out.push_back({t, i, id});
        }
        }
        break;
    }
    case BW: n.ph = EW; { State t = st; t.r[i] = n; out.push_back({t, i, -1}); } break;
    case EW: n.ph = BM; n.col = me.ncol; { State t = st; t.r[i] = n; out.push_back({t, i, -1}); } break;
    case BM:
        if (me.dest == me.pos) { n.ph = LOOK; n.cur = me.pos; n.dest = me.pos; }
        else { n.ph = EM; n.cur = me.pos; }
        { State t = st; t.r[i] = n; out.push_back({t, i, -1}); }
        break;
    case EM: {
        int sg = me.dest > me.cur ? 1 : -1;
        if (!NOFLIGHT && !FREE) for (int c = me.cur + sg; c != me.dest; c += sg) {
            n = me; n.cur = c; State t = st; t.r[i] = n; out.push_back({t, i, -1});
        }
        n = me; n.ph = LOOK; n.pos = me.dest; n.cur = me.dest; n.ncol = me.col;
        { State t = st; t.r[i] = n; out.push_back({t, i, -1}); }
        break;
    }
    }
}

struct Edge { int to; int8_t who; int ent; };
static vector<State> order;
static unordered_map<uint64_t, int> idx;
static vector<vector<Edge>> adj;
static vector<int> par, parEnt;
static int oobState;
static vector<int> comp;

// 0 survives, 1 fair cycle, 2 leaves the box
static int explore() {
    order.clear(); idx.clear(); adj.clear(); par.clear(); parEnt.clear();
    oob = false; oobState = -1;
    vector<int> SL = start_list();
    for (int c0 = 0; c0 < 2; c0++) for (int c1 = 0; c1 < 2; c1++) for (int d : SL) {
        if (ONLYD >= 0 && (c0 != ONLYC0 || c1 != ONLYC1 || d != ONLYD)) continue;
        State s;
        s.r[0] = {0, 0, 0, (int8_t)c0, LOOK, (int8_t)c0};
        s.r[1] = {(int16_t)d, (int16_t)d, (int16_t)d, (int8_t)c1, LOOK, (int8_t)c1};
        s = normalise(s);
        uint64_t k = key(s);
        if (!idx.count(k)) { idx[k] = order.size(); order.push_back(s); adj.push_back({}); par.push_back(-1); parEnt.push_back(-1); }
    }
    vector<Succ> out;
    for (size_t q = 0; q < order.size(); q++) {
        State st = order[q];
        vector<Edge> ed;
        for (int i = 0; i < 2; i++) {
            out.clear();
            successors(st, i, out);
            if (oob) { oobState = q; return 2; }
            for (auto &x : out) {
                if (gathered(x.s)) continue;
                State t = normalise(x.s);
                uint64_t k = key(t);
                auto it = idx.find(k);
                int j;
                if (it == idx.end()) {
                    j = order.size(); idx[k] = j; order.push_back(t); adj.push_back({});
                    par.push_back(q); parEnt.push_back(x.ent);
                } else j = it->second;
                ed.push_back({j, (int8_t)x.who, x.ent});
            }
        }
        adj[q] = ed;
    }
    int n = order.size();
    vector<int> ix(n, -1), low(n, 0);
    comp.assign(n, -1);
    vector<char> on(n, 0);
    vector<int> stk;
    int counter = 0, nc = 0;
    for (int root = 0; root < n; root++) {
        if (ix[root] != -1) continue;
        vector<pair<int,size_t>> work{{root, 0}};
        ix[root] = low[root] = counter++; stk.push_back(root); on[root] = 1;
        while (!work.empty()) {
            int v = work.back().first; size_t &pi = work.back().second;
            if (pi < adj[v].size()) {
                int w = adj[v][pi].to; pi++;
                if (ix[w] == -1) { ix[w] = low[w] = counter++; stk.push_back(w); on[w] = 1; work.push_back({w, 0}); }
                else if (on[w]) low[v] = min(low[v], ix[w]);
            } else {
                if (low[v] == ix[v]) {
                    while (true) { int w = stk.back(); stk.pop_back(); on[w] = 0; comp[w] = nc; if (w == v) break; }
                    nc++;
                }
                work.pop_back();
                if (!work.empty()) { int u = work.back().first; low[u] = min(low[u], low[v]); }
            }
        }
    }
    vector<char> e0(nc, 0), e1(nc, 0);
    for (int v = 0; v < n; v++) for (auto &e : adj[v]) if (comp[e.to] == comp[v]) (e.who ? e1 : e0)[comp[v]] = 1;
    for (int c = 0; c < nc; c++) if (e0[c] && e1[c]) return 1;
    return 0;
}

// entries used on the parent chain to state q
static void chain(int q, vector<int> &ents) {
    while (q >= 0 && par[q] >= 0) { if (parEnt[q] >= 0) ents.push_back(parEnt[q]); q = par[q]; }
}

// BFS inside component c from a to b; append entries used; false if unreachable
static bool path_in(int a, int b, int c, vector<int> &ents) {
    if (a == b) return true;
    unordered_map<int, pair<int,int>> pr; // node -> (prev, ent)
    vector<int> qu{a}; pr[a] = {-1, -1};
    for (size_t h = 0; h < qu.size(); h++) {
        int v = qu[h];
        for (auto &e : adj[v]) {
            if (comp[e.to] != c || pr.count(e.to)) continue;
            pr[e.to] = {v, e.ent};
            if (e.to == b) {
                int x = b;
                while (x != a) { auto [p, en] = pr[x]; if (en >= 0) ents.push_back(en); x = p; }
                return true;
            }
            qu.push_back(e.to);
        }
    }
    return false;
}

// Lemma lem:simple: the simple run from every distance halts. Followed while it stays in the
// box and meets no escape (a move of a length outside K there, which the lattice cannot follow);
// a repeated (colour, distance) is an endless simple run: its entries are returned.
static vector<int> simple_check() {
    for (int c0 = 0; c0 < 2; c0++) for (int D0 = 1; D0 <= DMAX; D0++) {
        int c = c0, D = D0; vector<int> ents; vector<pair<int,int>> seen;
        while (D != 0 && D <= DMAX) {
            if ((D % 2) && (ESC[c][c] || ESCD[c][c][D])) break;
            if (find(seen.begin(), seen.end(), make_pair(c, D)) != seen.end()) {
                sort(ents.begin(), ents.end()); ents.erase(unique(ents.begin(), ents.end()), ents.end());
                return ents;
            }
            seen.push_back({c, D});
            int id = eid(c, c, D); ents.push_back(id);
            auto [nc, m] = dom[id][val[id]];
            D = nc == c ? abs(D - 2 * m) : abs(D - 4 * m);
            c = nc;
        }
    }
    return {};
}
static vector<vector<int>> simple_all() {
    vector<vector<int>> res;
    for (int c0 = 0; c0 < 2; c0++) for (int D0 = 1; D0 <= DMAX; D0++) {
        int c = c0, D = D0; vector<int> ents; vector<pair<int,int>> seen;
        while (D != 0 && D <= DMAX) {
            if ((D % 2) && (ESC[c][c] || ESCD[c][c][D])) break;
            if (find(seen.begin(), seen.end(), make_pair(c, D)) != seen.end()) {
                sort(ents.begin(), ents.end()); ents.erase(unique(ents.begin(), ents.end()), ents.end());
                if (find(res.begin(), res.end(), ents) == res.end()) res.push_back(ents);
                break;
            }
            seen.push_back({c, D});
            int id = eid(c, c, D); ents.push_back(id);
            auto [nc, m] = dom[id][val[id]];
            D = nc == c ? abs(D - 2 * m) : abs(D - 4 * m);
            c = nc;
        }
    }
    return res;
}
static vector<int> witness(int r) {
    vector<int> best;
    if (r == 2) { chain(oobState, best); }
    else {
        // fair components
        int n = order.size();
        int nc = 0; for (int v = 0; v < n; v++) nc = max(nc, comp[v] + 1);
        vector<char> e0(nc, 0), e1(nc, 0);
        for (int v = 0; v < n; v++) for (auto &e : adj[v]) if (comp[e.to] == comp[v]) (e.who ? e1 : e0)[comp[v]] = 1;
        bool have = false;
        int tries = 0;
        for (int v = 0; v < n && tries < 40; v++) {
            int c = comp[v];
            if (!(e0[c] && e1[c])) continue;
            // edge of robot 0 from v inside c, then an edge of robot 1 inside c
            for (auto &e : adj[v]) {
                if (comp[e.to] != c || e.who != 0) continue;
                // find a robot-1 edge in c near v (BFS order)
                vector<int> qu{v}; unordered_map<int,int> seen; seen[v] = 1;
                int x = -1, y = -1, ent1 = -1;
                for (size_t h = 0; h < qu.size() && x < 0; h++) {
                    int u = qu[h];
                    for (auto &f : adj[u]) {
                        if (comp[f.to] != c) continue;
                        if (f.who == 1) { x = u; y = f.to; ent1 = f.ent; break; }
                        if (!seen.count(f.to)) { seen[f.to] = 1; qu.push_back(f.to); }
                    }
                }
                if (x < 0) continue;
                vector<int> ents;
                chain(v, ents);
                if (e.ent >= 0) ents.push_back(e.ent);
                if (ent1 >= 0) ents.push_back(ent1);
                if (!path_in(e.to, x, c, ents) || !path_in(y, v, c, ents)) continue;
                sort(ents.begin(), ents.end()); ents.erase(unique(ents.begin(), ents.end()), ents.end());
                if (!have || ents.size() < best.size()) { best = ents; have = true; }
                tries++;
                break;
            }
        }
    }
    sort(best.begin(), best.end()); best.erase(unique(best.begin(), best.end()), best.end());
    return best;
}

// ---- z3 over a pipe ----
static FILE *zin, *zout;
static void z3_start() {
    int a[2], b[2];
    if (pipe(a) || pipe(b)) { perror("pipe"); exit(1); }
    pid_t pid = fork();
    if (pid == 0) {
        dup2(a[0], 0); dup2(b[1], 1);
        close(a[1]); close(b[0]);
        execlp("z3", "z3", "-in", (char*)nullptr);
        perror("exec z3"); exit(1);
    }
    close(a[0]); close(b[1]);
    zin = fdopen(a[1], "w"); zout = fdopen(b[0], "r");
}
static string z3_line() {
    string s; int ch;
    while (true) {
        s.clear();
        while ((ch = fgetc(zout)) != EOF && ch != '\n') s += (char)ch;
        if (!s.empty() || ch == EOF) return s;
    }
}

static const char *CN = "WB";
static void print_table() {
    for (int c = 0; c < 2; c++) for (int g = 0; g < 2; g++) {
        printf("  %c reads %c:", CN[c], CN[g]);
        for (int D = 0; D <= DMAX; D++) {
            int id = eid(c, g, D);
            auto [nc, m] = dom[id][val[id]];
            if (D == 0) printf("  0:%c", CN[nc]);
            else if (D % 2) printf("  (%d,%d):%c%+d", D / 2, D / 2 + 1, CN[nc], m);
            else printf("  %d:%c%+d", D / 2, CN[nc], m);
        }
        printf("\n");
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: exact_cegis N [step=S] [smax=K] [atomic] [mono|noflight] [ignore] [iv=c,g,nc,m] [inpl=c,g,D] [esc=c,g] [escd=c,g,D] [simple] [multi] [out=FILE] [maxit=K]\n"); return 1; }
    N = atoi(argv[1]); DMAX = 2 * N;
    long long maxit = 0;
    for (int a = 2; a < argc; a++) {
        string o = argv[a];
        if (o == "atomic") ATOMIC = true;
        else if (o == "noflight") NOFLIGHT = true;
        else if (o == "mono") FREE = false;
        else if (o == "free") FREE = true;
        else if (o == "ignore") IGNORE = true;
        else if (o == "simple") SIMPLE = true;
        else if (o == "multi") MULTI = true;
        else if (o == "allstarts") ALLSTARTS = true;
        else if (o.rfind("table=", 0) == 0) TABF = o.substr(6);
        else if (o.rfind("units=", 0) == 0) { int a, b; sscanf(o.c_str() + 6, "%d,%d", &a, &b); UNITS.push_back({a, b}); }
        else if (o.rfind("escd=", 0) == 0) { int c, g, D; sscanf(o.c_str() + 5, "%d,%d,%d", &c, &g, &D); ESCD[c][g][D] = true; }
        else if (o.rfind("inpl=", 0) == 0) { int c, g, D; sscanf(o.c_str() + 5, "%d,%d,%d", &c, &g, &D); INPL[c][g][D] = true; }
        else if (o.rfind("esc=", 0) == 0) { int c, g; sscanf(o.c_str() + 4, "%d,%d", &c, &g); ESC[c][g] = true; }
        else if (o.rfind("iv=", 0) == 0) { int c, g, nc, m; sscanf(o.c_str() + 3, "%d,%d,%d,%d", &c, &g, &nc, &m); FORCED[c][g] = true; FORCE[c][g][0] = nc; FORCE[c][g][1] = m; }
        else if (o.rfind("out=", 0) == 0) OUTF = o.substr(4);
        else if (o.rfind("step=", 0) == 0) STEP = atoi(o.c_str() + 5);
        else if (o.rfind("smax=", 0) == 0) SMAX = atoi(o.c_str() + 5);
        else if (o.rfind("maxit=", 0) == 0) maxit = atoll(o.c_str() + 6);
        else { fprintf(stderr, "unknown option %s\n", o.c_str()); return 1; }
    }
    if (UNITS.empty()) UNITS.push_back({1, 1});
    if (MULTI) { fprintf(stderr, "multi is not supported with units\n"); return 1; }
    printf("units:"); for (auto &up : UNITS) printf(" %d:%d", up.first, up.second); printf("%s\n", ALLSTARTS ? " (all starts)" : "");
    nEnt = 4 * (DMAX + 1);
    dom.assign(nEnt, {});
    for (int c = 0; c < 2; c++) for (int g = 0; g < 2; g++) for (int D = 0; D <= DMAX; D++) {
        auto &d = dom[eid(c, g, D)];
        for (int nc = 0; nc < 2; nc++) {
            if (D == 0) { d.push_back({nc, 0}); continue; }
            if (INPL[c][g][D]) { if (nc != c) d.push_back({nc, 0}); continue; }
            if ((D % 2) && FORCED[c][g]) { if (nc == FORCE[c][g][0]) { int m = FORCE[c][g][1]; if (abs(2 * m - D) <= DMAX) d.push_back({nc, m}); } continue; }
            if (IGNORE && (D % 2)) { if (nc == c) d.push_back({nc, 0}); continue; }
            for (int m = -4 * N; m <= 4 * N; m++) {
                if (abs(2 * m - D) > DMAX) continue;
                if (SIMPLE && c == g && nc == c && (m == 0 || 2 * m == D)) continue;   // keeps and stays or reaches
                d.push_back({nc, m});
            }
            // FILL=1: a same-colour entry at a non-integer distance may also keep and move away by N (it leaves the table)
            if (getenv("FILL") && (D % 2) && c == g && nc == c && !INPL[c][g][D]) d.push_back({c, -N});
        }
    }
    val.assign(nEnt, 0);
    if (!TABF.empty()) {
        FILE *f = fopen(TABF.c_str(), "r"); if (!f) { perror("table"); return 1; }
        int c, g, D, nc, m;
        while (fscanf(f, "%d %d %d %d %d", &c, &g, &D, &nc, &m) == 5) {
            if (D > DMAX) continue;
            int id = eid(c, g, D); bool ok = false;
            for (size_t v = 0; v < dom[id].size(); v++) if (dom[id][v] == make_pair(nc, m)) { val[id] = v; ok = true; }
            if (!ok) { printf("entry %d %d %d -> %d %d is outside the domain\n", c, g, D, nc, m); return 1; }
        }
        fclose(f);
        for (auto &up : UNITS) {
            UN[0] = 2 * up.first; UN[1] = 2 * up.second;
            int r1 = explore();
            printf("units %d:%d: %s (%zu states)\n", up.first, up.second, r1 == 0 ? "SOLVES" : r1 == 1 ? "fair cycle without gathering" : "a Look outside the table", order.size());
        }
        return 0;
    }
    z3_start();
    if (getenv("FD")) fprintf(zin, "(set-logic QF_FD)\n");
    fprintf(zin, "(set-option :produce-models true)\n");
    for (int id = 0; id < nEnt; id++) {
        int k = dom[id].size();
        string ex = "";
        for (int v = 0; v < k; v++) { fprintf(zin, "(declare-const x%d_%d Bool)\n", id, v); ex += " x" + to_string(id) + "_" + to_string(v); }
        fprintf(zin, "(assert ((_ at-most 1)%s))\n(assert (or%s))\n", ex.c_str(), ex.c_str());
    }
    if (SIMPLE)   // Corollary thm:fixed(3): at no distance do both colours stay or reach
        for (int D = 1; D <= DMAX; D++) {
            string a[2];
            for (int c = 0; c < 2; c++) {
                int id = eid(c, c, D);
                for (size_t v = 0; v < dom[id].size(); v++) { int m = dom[id][v].second; if (m == 0 || 2 * m == D) a[c] += " x" + to_string(id) + "_" + to_string(v); }
            }
            if (!a[0].empty() && !a[1].empty()) fprintf(zin, "(assert (not (and (or%s) (or%s))))\n", a[0].c_str(), a[1].c_str());
        }
    fflush(zin);
    auto t0 = chrono::steady_clock::now();
    long long it = 0, sumlen = 0;
    while (true) {
        it++;
        fprintf(zin, "(check-sat)\n"); fflush(zin);
        string r = z3_line();
        if (r == "unsat") {
            double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            printf("N=%d step=%d%s%s: NO SURVIVOR (unsat after %lld refutations, avg nogood %.1f, %.0fs)\n",
                   N, STEP, ATOMIC ? " atomic" : "", NOFLIGHT ? " noflight" : (FREE ? "" : " mono"),
                   it - 1, it > 1 ? (double)sumlen / (it - 1) : 0.0, sec);
            if (SIMPLE) printf("  %lld of them by an endless simple run\n", nSimple);
            return 0;
        }
        if (r != "sat") { fprintf(stderr, "z3 said: %s\n", r.c_str()); return 1; }
        // read the model: one get-value per entry would be slow; ask for all true vars
        fprintf(zin, "(get-value (");
        for (int id = 0; id < nEnt; id++) for (size_t v = 0; v < dom[id].size(); v++) fprintf(zin, " x%d_%zu", id, v);
        fprintf(zin, "))\n"); fflush(zin);
        // output: ((x0_0 true) (x0_1 false) ...) possibly over several lines; read until balanced
        string all; int depth = 0; bool started = false;
        while (true) {
            int ch = fgetc(zout);
            if (ch == EOF) { fprintf(stderr, "z3 closed\n"); return 1; }
            all += (char)ch;
            if (ch == '(') { depth++; started = true; }
            else if (ch == ')') { depth--; if (started && depth == 0) break; }
        }
        // parse
        size_t pos = 0;
        while ((pos = all.find("(x", pos)) != string::npos) {
            int id, v; char tv[8];
            if (sscanf(all.c_str() + pos, "(x%d_%d %5s", &id, &v, tv) == 3 && tv[0] == 't') val[id] = v;
            pos += 2;
        }
        if (SIMPLE && MULTI) {
            auto ws = simple_all();
            if (!ws.empty()) {
                nSimple++;
                for (auto &w : ws) {
                    sumlen += w.size();
                    fprintf(zin, "(assert (or");
                    for (int id : w) fprintf(zin, " (not x%d_%zu)", id, (size_t)val[id]);
                    fprintf(zin, "))\n");
                }
                continue;
            }
        } else if (SIMPLE) {
            vector<int> w = simple_check();
            if (!w.empty()) {
                nSimple++; sumlen += w.size();
                fprintf(zin, "(assert (or");
                for (int id : w) fprintf(zin, " (not x%d_%zu)", id, (size_t)val[id]);
                fprintf(zin, "))\n");
                continue;
            }
        }
        if (MULTI) {
            // one start at a time: a fair cycle or an exit is reachable from some single start
            vector<vector<int>> ws;
            for (int c0 = 0; c0 < 2; c0++) for (int c1 = 0; c1 < 2; c1++) for (int d = STEP; d <= (SMAX ? SMAX : N); d += STEP) {
                ONLYC0 = c0; ONLYC1 = c1; ONLYD = d;
                int r1 = explore();
                if (r1 == 0) continue;
                vector<int> w = witness(r1);
                if (w.empty()) { printf("refuted by a table-free counterexample\n"); return 0; }
                if (find(ws.begin(), ws.end(), w) == ws.end()) ws.push_back(w);
            }
            ONLYD = -1;
            if (ws.empty()) {
                int res = explore();   // joint check (same verdict), for the printout
                double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                printf("N=%d step=%d: SURVIVOR after %lld refutations (%zu states, res %d, %.0fs)\n", N, STEP, it - 1, order.size(), res, sec);
                print_table();
                FILE *tf = fopen(OUTF.c_str(), "w");
                for (int c = 0; c < 2; c++) for (int g = 0; g < 2; g++) for (int D = 0; D <= DMAX; D++) {
                    auto [nc, m] = dom[eid(c, g, D)][val[eid(c, g, D)]];
                    fprintf(tf, "%d %d %d %d %d\n", c, g, D, nc, m);
                }
                fclose(tf);
                return 0;
            }
            for (auto &w : ws) {
                sumlen += w.size();
                fprintf(zin, "(assert (or");
                for (int id : w) fprintf(zin, " (not x%d_%d)", id, val[id]);
                fprintf(zin, "))\n");
            }
            if (it % (getenv("EVERY") ? atoi(getenv("EVERY")) : 2000) == 0) {
                double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                fprintf(stderr, "  it=%lld avg nogood %.1f %.0fs\n", it, (double)sumlen / it, sec);
            }
            if (maxit && it >= maxit) { printf("stopped after %lld iterations\n", it); return 0; }
            continue;
        }
        int res = 0; bool tablefree = false; vector<vector<int>> ws;
        for (auto &up : UNITS) {
            UN[0] = 2 * up.first; UN[1] = 2 * up.second;
            int r1 = explore();
            if (r1 == 0) continue;
            res = r1;
            vector<int> w1 = witness(r1);
            if (w1.empty()) { tablefree = true; break; }
            if (find(ws.begin(), ws.end(), w1) == ws.end()) ws.push_back(w1);
        }
        if (res == 0) {
            double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            printf("N=%d step=%d%s%s: SURVIVOR after %lld refutations (%zu states, %.0fs)\n",
                   N, STEP, ATOMIC ? " atomic" : "", NOFLIGHT ? " noflight" : (FREE ? "" : " mono"),
                   it - 1, order.size(), sec);
            print_table();
            FILE *tf = fopen(OUTF.c_str(), "w");
            for (int c = 0; c < 2; c++) for (int g = 0; g < 2; g++) for (int D = 0; D <= DMAX; D++) {
                auto [nc, m] = dom[eid(c, g, D)][val[eid(c, g, D)]];
                fprintf(tf, "%d %d %d %d %d\n", c, g, D, nc, m);
            }
            fclose(tf);
            return 0;
        }
        if (tablefree) { printf("N=%d: refuted by a table-free counterexample\n", N); return 0; }
        for (auto &w : ws) {
            sumlen += w.size();
            fprintf(zin, "(assert (or");
            for (int id : w) fprintf(zin, " (not x%d_%d)", id, val[id]);
            fprintf(zin, "))\n");
        }
        if (it % (getenv("EVERY") ? atoi(getenv("EVERY")) : 2000) == 0) {
            double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            fprintf(stderr, "  it=%lld avg nogood %.1f states %zu %.0fs\n", it, (double)sumlen / it, order.size(), sec);
        }
        if (maxit && it >= maxit) { printf("stopped after %lld iterations\n", it); return 0; }
    }
}
