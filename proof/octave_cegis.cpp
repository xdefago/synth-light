// Phase (A) with infinitely many bands: scale-invariant tables (paper, Section 9,
// paragraph "Infinitely many bands").
//
// A table repeats with period P octaves: the entry at a distance x depends on the colours,
// on floor(log2 x) mod P and on where x lies in its octave [u, 2u), u = 2^floor(log2 x):
// at one of the M breakpoints u (M + j)/M, or in the open sub-band between two of them.
// Moves are measured in the unit u of the octave of the distance read:
//   STEP c   dest = pos + s*c*u          (c in half-units; c > 0 towards the point read)
//   REACH c  dest = p - s*c*u            (c*u short of the point read; c = 0: ToOther)
//   HALF     dest = pos + s*x/2
// s = direction of the point p read, x = |p - pos|. A STEP of a sub-band thus takes one
// length per octave: infinitely many lengths, each at an interval of distances, so
// Theorem 32(3)(d) does not apply. At distance 0 the robot stays (colour entry).
//
// The dynamics commutes with translations, mirrors and scaling by 2^P. States are stored up
// to these maps (span normalised into [U, 2^P U)), and an edge of the reduced graph is a
// real transition from the representative. So a cycle of the reduced graph with events of
// both robots lifts to a fair execution that never gathers: a sound refutation, with no
// box and no size threshold.
//
// Positions are exact: int64 numerators over U = 1009 * 2^40, in Z[1/2] + Z[1/2] alpha,
// alpha = 432/1009 (a difference lies in K = Z[1/2] iff it is a multiple of 1009).
// Adversary: ASYNC, regular lights (a Look in a write window reads either colour), reads
// in flight at the ends of the segment, at every breakpoint distance it meets, and in each
// open sub-band it meets at the middle and the middle moved by +-alpha 2^t (generic); in
// octaves at most DEPTH below the farthest point (reads closer to the reader are not
// sampled). Starts: both idle, any colours, at two generic distances in every open
// sub-band of one period, and (unless noexact) at every breakpoint. Sampling the reads and
// bounding the Looks (burst=) only restrict the adversary: refutations stay sound.
//
// The search is a CEGIS loop with z3 (on the PATH, run as `z3 -in`): z3 proposes a table,
// and the first of these that applies refutes it and adds a constraint.
//   1. Static consequences of Theorem 32(1), (2), (3) (theory_constraints), from the start.
//   2. Theorem 32(3)(b): the closing run of each snare, followed symbolically as affine
//      pieces in the distance (snare_check); a class whose runs all end is a learned clause.
//   3. Exploration up to cap states: a fair cycle refutes the table, and the entries it
//      reads become the constraint (written as a certificate every cert= cycles, OUT.certs).
//   4. If exploration is unresolved: no_rendezvous_of_gen with K = Q (gen_check; Lean
//      no_rendezvous_of_rational): both colours flip at all irrational distances or have no
//      bad snare there. The constraint is the set of same-colour entries (OUT.gen).
//   5. Else an endless run (endless_check, OUT.endless): a simple run that never ends
//      (Lean halts_of_solves), or a run of one robot next to the other, which stays and
//      keeps its colour; both as affine pieces closing in a lasso up to scaling by 2^P.
//   6. Else exploration again up to bigcap states, at depth 1, 2, then DEPTH. A table still
//      unresolved is written to OUT.undecided and excluded: the final NO SURVIVOR line
//      refutes the family only if it reports 0 unresolved.
// A table that no exploration refutes (no fair cycle, every reachable state expanded) is a
// SURVIVOR, written to OUT; it solves rendezvous only against this restricted adversary.
//
//   octave_cegis P M [S=a,b,..] [R=a,b,..] [noH] [depth=D] [burst=B] [cap=K] [bigcap=K]
//                [maxit=K] [cert=K] [noexact] [nogeneric] [atomic] [notheory] [nosym]
//                [out=FILE]
// (S and R in half-units; defaults S=-2,-1,0,1,2,4 R=0,1, depth=3, cap=200000,
// bigcap=2000000, no burst bound, out=survivorO.txt). notheory drops steps 1, 2, 4, 5;
// nosym drops the colour symmetry (the plateau colour of Theorem 32(3) is W).
// LOAD=FILE octave_cegis P M  explores one table (as printed in the outputs) and runs every
// check on it; CERTL=FILE appends its certificate. ENDSTOP, NOSAMEX, LASSO, TRACE, STATS,
// PATHL, CAPL, DEPTHL, BURSTL are testing aids.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <climits>
#include <tuple>
#include <map>
#include <set>
#include <array>
#include <numeric>
#include <cmath>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <string>
#include <unistd.h>
#include <chrono>
using namespace std;
typedef long long ll;

enum { LOOK, BW, EW, BM, EM };
enum { STEP, REACH, HALF };
static int P = 2, M = 1, DEPTH = 3;
static const ll P1 = 1009, TW = 1LL << 40;
static const ll U = P1 * TW;
static const ll AU = 432 * TW;       // alpha * U
static bool ATOMIC = false, GENERIC = true, EXACT = true, ALLOW_H = true;
static vector<int> SSET = {-2, -1, 0, 1, 2, 4}, RSET = {0, 1};
static long long CAP = 200000, BIGCAP = 2000000;
static int KMIN = -34;               // deepest octave represented exactly (relative to U)
static string OUTF = "survivorO.txt";
static bool THEORY = true;
static bool SYMW = true;
static long long CERTEVERY = 0;   // write a certificate for every CERTEVERY-th cycle     // colour symmetry: the colour of the plateau is W   // add the static consequences of Theorems 28-32 as constraints

static int NCLS;                     // 0 = distance 0; then 2 P M classes
static inline int clsid(int kp, int j, int open) { return 1 + (kp * M + j) * 2 + open; }
static inline int eid(int c, int g, int cls) { return (c * 2 + g) * NCLS + cls; }
struct Opt { int nc, kind, a; };
static vector<vector<Opt>> dom;
static vector<int> val;

struct Robot { ll pos, dest; int8_t col, ph, ncol, cnt; };   // cnt: Looks since the other robot's last event
struct State { Robot r[2]; };
static inline bool operator==(const State &a, const State &b) { return memcmp(&a, &b, sizeof(State)) == 0; }
struct H { size_t operator()(const State &s) const {
    uint64_t h = 1469598103934665603ULL;
    const unsigned char *p = (const unsigned char *)&s;
    for (size_t i = 0; i < sizeof(State); i++) { h ^= p[i]; h *= 1099511628211ULL; }
    return h; } };

static bool unres;

static State mk(ll p0, int c0, ll p1, int c1) {
    State s; memset(&s, 0, sizeof s);
    s.r[0] = {p0, p0, (int8_t)c0, LOOK, (int8_t)c0, 0};
    s.r[1] = {p1, p1, (int8_t)c1, LOOK, (int8_t)c1, 0};
    return s;
}

// unit of octave k (U 2^k); valid for KMIN <= k <= 12
static inline ll unit(int k) { return k >= 0 ? (U << k) : (U >> (-k)); }
static int octave(ll x) {           // x > 0: the k with unit(k) <= x < unit(k+1); INT_MIN if too deep
    int k = 0;
    if (x >= U) { while (k < 12 && x >= unit(k + 1)) k++; return k; }
    while (x < unit(k)) { k--; if (k < KMIN) return INT_MIN; }
    return k;
}
// class of a distance x > 0, and the unit of its octave
static int classify(ll x, ll &u) {
    int k = octave(x);
    if (k == INT_MIN) { unres = true; return -1; }
    u = unit(k);
    int kp = ((k % P) + P) % P;
    ll step = u / M;                 // exact: u has at least 40 + KMIN >= 6 factors 2
    ll r = x - u;                    // in [0, u)
    int j = (int)(r / step);
    return clsid(kp, j, r % step != 0);
}

static State normalise(State s) {
    ll lo = LLONG_MAX, hi = LLONG_MIN;
    for (int i = 0; i < 2; i++) { lo = min({lo, s.r[i].pos, s.r[i].dest}); hi = max({hi, s.r[i].pos, s.r[i].dest}); }
    for (int i = 0; i < 2; i++) { s.r[i].pos -= lo; s.r[i].dest -= lo; }
    hi -= lo;
    if (hi > 0) {
        while (hi < U) { for (int i = 0; i < 2; i++) { s.r[i].pos <<= P; s.r[i].dest <<= P; } hi <<= P; }
        ll top = U << P;
        while (hi >= top) {
            ll mask = (1LL << P) - 1;
            for (int i = 0; i < 2; i++) if ((s.r[i].pos & mask) || (s.r[i].dest & mask)) { unres = true; return s; }
            for (int i = 0; i < 2; i++) { s.r[i].pos >>= P; s.r[i].dest >>= P; }
            hi >>= P;
        }
    }
    State a = s, b = s;
    for (int i = 0; i < 2; i++) { b.r[i].pos = hi - s.r[i].pos; b.r[i].dest = hi - s.r[i].dest; }
    auto tup = [](const State &t) { return make_tuple(t.r[0].pos, t.r[0].dest, t.r[0].col, t.r[0].ph, t.r[0].ncol, t.r[0].cnt,
                                                      t.r[1].pos, t.r[1].dest, t.r[1].col, t.r[1].ph, t.r[1].ncol, t.r[1].cnt); };
    return tup(a) <= tup(b) ? a : b;
}

static inline bool settled_at(const Robot &a, ll p) {
    if (a.ph == LOOK) return a.pos == p;
    if (a.ph == EM) return false;
    return a.pos == p && a.dest == p;
}
static inline bool gathered(const State &s) { return settled_at(s.r[0], s.r[0].pos) && settled_at(s.r[1], s.r[0].pos); }

struct Succ { State s; int who; int ent; ll p = 0; int g = -1; };

// representative points of the open distance interval (lo, hi): its coarsest point of K
// (the dyadic of least depth inside it, unique), and on each side of it the point moved by
// the largest alpha 2^t that stays inside (generic)
static void inner(ll lo, ll hi, vector<ll> &xs) {
    ll x = 0; bool found = false;
    for (int d = -6; d <= 40 && !found; d++) {
        ll g = P1 << (40 - d);             // the grid of K-numbers of depth d
        ll k = lo / g + 1;                 // least multiple of g above lo (lo >= 0)
        if (k * g < hi) { x = k * g; found = true; }
    }
    if (!found) { unres = true; return; }
    xs.push_back(x);
    for (int side = -1; side <= 1; side += 2) {
        bool ok = false;
        for (int t = 8; t >= -40; t--) {
            ll d = t >= 0 ? (AU << t) : (AU >> (-t));
            ll y = x + side * d;
            if (y > lo && y < hi) { xs.push_back(y); ok = true; break; }
        }
        if (!ok) unres = true;
    }
}

static void read_points(const Robot &me, const Robot &ot, vector<ll> &ps) {
    ps.clear();
    if (ot.ph != EM) { ps.push_back(ot.pos); return; }
    ll a = min(ot.pos, ot.dest), b = max(ot.pos, ot.dest), z = me.pos;
    ps.push_back(a); ps.push_back(b);
    if (a <= z && z <= b) ps.push_back(z);
    for (int side = -1; side <= 1; side += 2) {
        ll s0, s1;
        if (side < 0) { if (a >= z) continue; s0 = max(0LL, z - b); s1 = z - a; }
        else { if (b <= z) continue; s0 = max(0LL, a - z); s1 = b - z; }
        int ktop = octave(s1);
        if (ktop == INT_MIN) { unres = true; continue; }
        int kbot = ktop - DEPTH;
        if (s0 > 0) { int k0 = octave(s0); if (k0 != INT_MIN) kbot = max(kbot, k0); }
        if (kbot < KMIN) kbot = KMIN;
        for (int k = ktop; k >= kbot; k--) {
            ll u = unit(k), step = u / M;
            for (int j = 0; j < M; j++) {
                ll v = u + j * step, w = v + step;
                if (s0 <= v && v <= s1) ps.push_back(z + side * v);
                ll lo = max(v, s0), hi = min(w, s1);
                if (lo < hi) {
                    static vector<ll> xs; xs.clear();
                    inner(lo, hi, xs);
                    for (ll x : xs) if (x > lo && x < hi) ps.push_back(z + side * x);
                }
            }
        }
    }
    sort(ps.begin(), ps.end()); ps.erase(unique(ps.begin(), ps.end()), ps.end());
}

static int BURST = 0;    // > 0: a robot Looks at most BURST times while the other has no event
static void successors0(const State &st, int i, vector<Succ> &out);
static void successors(const State &st, int i, vector<Succ> &out) {
    size_t from = out.size();
    if (BURST > 0 && st.r[i].ph == LOOK && st.r[i].cnt >= BURST) return;
    successors0(st, i, out);
    for (size_t k = from; k < out.size(); k++) {
        out[k].s.r[1 - i].cnt = 0;
        if (st.r[i].ph == LOOK) out[k].s.r[i].cnt = BURST > 0 ? st.r[i].cnt + 1 : 0;
    }
}
static void successors0(const State &st, int i, vector<Succ> &out) {
    const Robot &me = st.r[i];
    const Robot &ot = st.r[1 - i];
    Robot n = me;
    switch (me.ph) {
    case LOOK: {
        int cols[2], nc;
        if (!ATOMIC && ot.ph == EW && ot.ncol != ot.col) { cols[0] = ot.col; cols[1] = ot.ncol; nc = 2; }
        else { cols[0] = (ot.ph == BM || ot.ph == EM) ? ot.ncol : ot.col; nc = 1; }
        static vector<ll> ps;
        read_points(me, ot, ps);
        for (ll p : ps) {
            ll x = llabs(p - me.pos);
            int cls = 0; ll u = 0;
            if (x > 0) { cls = classify(x, u); if (cls < 0) continue; }
            int sg = p > me.pos ? 1 : -1;
            for (int k = 0; k < nc; k++) {
                int g = cols[k];
                int id = eid(me.col, g, cls);
                Opt o = dom[id][val[id]];
                n = me; n.ncol = o.nc;
                if (cls == 0) n.dest = me.pos;
                else if (o.kind == STEP) n.dest = me.pos + sg * (o.a * (u / 2));
                else if (o.kind == REACH) n.dest = p - sg * (o.a * (u / 2));
                else { if (x % 2) { unres = true; continue; } n.dest = me.pos + sg * (x / 2); }
                n.ph = BW;
                State t = st; t.r[i] = n; out.push_back({t, i, id, p, g});
            }
        }
        break;
    }
    case BW: n.ph = EW; { State t = st; t.r[i] = n; out.push_back({t, i, -1}); } break;
    case EW: n.ph = BM; n.col = me.ncol; { State t = st; t.r[i] = n; out.push_back({t, i, -1}); } break;
    case BM:
        n.ph = (me.dest == me.pos) ? LOOK : EM;
        { State t = st; t.r[i] = n; out.push_back({t, i, -1}); }
        break;
    case EM:
        n.ph = LOOK; n.pos = me.dest; n.ncol = me.col;
        { State t = st; t.r[i] = n; out.push_back({t, i, -1}); }
        break;
    }
}

struct Edge { int to; int8_t who; int ent; ll p = 0; int8_t g = -1; };
static vector<State> order;
static unordered_map<State, int, H> idx;
static vector<vector<Edge>> adj;
static vector<int> par, parEnt, comp;
static vector<Edge> parEdge;   // the BFS edge into each state

static vector<ll> start_dists() {
    vector<ll> d;
    for (int k = 0; k < P; k++) {
        ll u = unit(k), step = u / M;
        for (int j = 0; j < M; j++) {
            ll v = u + j * step;
            if (EXACT) d.push_back(v);
            if (GENERIC) {
                ll g = (AU / M) << k;          // alpha * step
                d.push_back(v + g); d.push_back(v + step - g);
            }
        }
    }
    return d;
}

static bool fair_cycle();
// 0 survives, 1 fair cycle, 4 unresolved (cap or precision)
static int explore() {
    order.clear(); idx.clear(); adj.clear(); par.clear(); parEnt.clear(); parEdge.clear();
    unres = false;
    for (ll d : start_dists()) for (int c0 = 0; c0 < 2; c0++) for (int c1 = 0; c1 < 2; c1++) {
        State s = normalise(mk(0, c0, d, c1));
        if (!idx.count(s)) { idx[s] = order.size(); order.push_back(s); adj.push_back({}); par.push_back(-1); parEnt.push_back(-1); parEdge.push_back({}); }
    }
    vector<Succ> out;
    bool capped = false;
    size_t nextCheck = 4000;
    for (size_t q = 0; q < order.size(); q++) {
        if ((ll)order.size() > CAP) { capped = true; break; }
        if (q >= nextCheck) { nextCheck *= 4; if (fair_cycle()) return 1; }
        State st = order[q];
        vector<Edge> ed;
        for (int i = 0; i < 2; i++) {
            out.clear();
            successors(st, i, out);
            for (auto &x : out) {
                if (gathered(x.s)) continue;
                bool u0 = unres; unres = false;
                State t = normalise(x.s);
                if (unres) continue;          // not representable: the exploration is incomplete
                unres = u0;
                auto it = idx.find(t);
                int j;
                if (it == idx.end()) {
                    j = order.size(); idx[t] = j; order.push_back(t); adj.push_back({});
                    par.push_back(q); parEnt.push_back(x.ent); parEdge.push_back({j, (int8_t)x.who, x.ent, x.p, (int8_t)x.g});
                } else j = it->second;
                ed.push_back({j, (int8_t)x.who, x.ent, x.p, (int8_t)x.g});
            }
        }
        adj[q] = ed;
    }
    return fair_cycle() ? 1 : ((unres || capped) ? 4 : 0);
}
// a strongly connected component with events of both robots, in the graph explored so far
// (its edges are real transitions, whether or not every state has been expanded)
static bool fair_cycle() {
    int n = order.size();
    adj.resize(n);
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
    for (int c = 0; c < nc; c++) if (e0[c] && e1[c]) return true;
    return false;
}

static void chain(int q, vector<int> &ents) {
    while (q >= 0 && par[q] >= 0) { if (parEnt[q] >= 0) ents.push_back(parEnt[q]); q = par[q]; }
}
static bool path_in(int a, int b, int c, vector<int> &ents) {
    if (a == b) return true;
    unordered_map<int, pair<int,int>> pr;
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
static vector<int> cycWitness;   // states of the last witness cycle (for TRACE)
static vector<int> witness(int r) {
    vector<int> best;
    if (r == 4) {
        for (auto &v : adj) for (auto &e : v) if (e.ent >= 0) best.push_back(e.ent);
        for (int e : parEnt) if (e >= 0) best.push_back(e);
    } else {
        int n = order.size(), nc = 0;
        for (int v = 0; v < n; v++) nc = max(nc, comp[v] + 1);
        vector<char> e0(nc, 0), e1(nc, 0);
        for (int v = 0; v < n; v++) for (auto &e : adj[v]) if (comp[e.to] == comp[v]) (e.who ? e1 : e0)[comp[v]] = 1;
        bool have = false; int tries = 0;
        for (int v = 0; v < n && tries < 40; v++) {
            int c = comp[v];
            if (!(e0[c] && e1[c])) continue;
            for (auto &e : adj[v]) {
                if (comp[e.to] != c || e.who != 0) continue;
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

// A certificate of a refutation: the BFS path from a start to a state of a fair component,
// then a cycle through it with events of both robots; every Look with its read point and
// the colour read. Checked by octave_verify.py.
static void put_state(FILE *f, const State &t) {
    fprintf(f, "state %lld %lld %d %d %d %lld %lld %d %d %d\n", t.r[0].pos, t.r[0].dest, t.r[0].col, t.r[0].ph, t.r[0].ncol,
            t.r[1].pos, t.r[1].dest, t.r[1].col, t.r[1].ph, t.r[1].ncol);
}
static void put_step(FILE *f, const Edge &e) {
    if (e.g >= 0) fprintf(f, "step %d %lld %d\n", e.who, e.p, e.g); else fprintf(f, "step %d - -1\n", e.who);
}
static bool cert_path(int a, int b, int c, vector<Edge> &es) {   // BFS inside component c
    if (a == b) return true;
    unordered_map<int, pair<int,Edge>> pr; vector<int> qu{a}; pr[a] = {-1, Edge{}};
    for (size_t h = 0; h < qu.size(); h++) {
        int v = qu[h];
        for (auto &e : adj[v]) {
            if (comp[e.to] != c || pr.count(e.to)) continue;
            pr[e.to] = {v, e};
            if (e.to == b) {
                vector<Edge> rev; int x = b;
                while (x != a) { rev.push_back(pr[x].second); x = pr[x].first; }
                es.insert(es.end(), rev.rbegin(), rev.rend());
                return true;
            }
            qu.push_back(e.to);
        }
    }
    return false;
}
static bool write_cert(FILE *f) {
    int n = order.size(), nc = 0;
    for (int v = 0; v < n; v++) nc = max(nc, comp[v] + 1);
    vector<char> e0(nc, 0), e1(nc, 0);
    for (int v = 0; v < n; v++) for (auto &e : adj[v]) if (comp[e.to] == comp[v]) (e.who ? e1 : e0)[comp[v]] = 1;
    for (int v = 0; v < n; v++) {
        int c = comp[v];
        if (!(e0[c] && e1[c])) continue;
        for (auto &e : adj[v]) {
            if (comp[e.to] != c || e.who != 0) continue;
            int x = -1; Edge e1x;
            for (int u = 0; u < n && x < 0; u++) if (comp[u] == c) for (auto &f2 : adj[u]) if (comp[f2.to] == c && f2.who == 1) { x = u; e1x = f2; break; }
            vector<Edge> cyc{e};
            if (!cert_path(e.to, x, c, cyc)) continue;
            cyc.push_back(e1x);
            if (!cert_path(e1x.to, v, c, cyc)) continue;
            vector<Edge> pre; vector<int> pst;
            for (int q = v; par[q] >= 0; q = par[q]) { pre.push_back(parEdge[q]); pst.push_back(q); }
            int q0 = v; while (par[q0] >= 0) q0 = par[q0];
            reverse(pre.begin(), pre.end());
            fprintf(f, "start\n"); put_state(f, order[q0]);
            int cur = q0;
            for (auto &st : pre) { put_step(f, st); cur = st.to; put_state(f, order[cur]); }
            fprintf(f, "cycle\n");
            for (auto &st : cyc) { put_step(f, st); cur = st.to; put_state(f, order[cur]); }
            fprintf(f, "end\n");
            return cur == v;
        }
    }
    return false;
}

static FILE *zin, *zout;
static void z3_start() {
    int a[2], b[2];
    if (pipe(a) || pipe(b)) { perror("pipe"); exit(1); }
    pid_t pid = fork();
    if (pid == 0) {
        dup2(a[0], 0); dup2(b[1], 1); close(a[1]); close(b[0]);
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
static string optstr(const Opt &o) {
    char b[32];
    if (o.kind == STEP) snprintf(b, sizeof b, "%cS%+g", CN[o.nc], o.a / 2.0);
    else if (o.kind == REACH) snprintf(b, sizeof b, "%cR%g", CN[o.nc], o.a / 2.0);
    else snprintf(b, sizeof b, "%cH", CN[o.nc]);
    return b;
}
static string clsname(int cls) {
    if (cls == 0) return "0";
    int t = cls - 1, open = t % 2, kj = t / 2, kp = kj / M, j = kj % M;
    double v = (1 << kp) * (double)(M + j) / M, w = (1 << kp) * (double)(M + j + 1) / M;
    char b[48];
    if (open) snprintf(b, sizeof b, "(%g,%g)", v, w); else snprintf(b, sizeof b, "[%g]", v);
    return b;
}
static void print_table(FILE *f) {
    fprintf(f, "# P=%d M=%d (distances x %d^n)\n", P, M, 1 << P);
    for (int c = 0; c < 2; c++) for (int g = 0; g < 2; g++) {
        fprintf(f, "  %c reads %c:", CN[c], CN[g]);
        fprintf(f, "  0:%c", CN[dom[eid(c, g, 0)][val[eid(c, g, 0)]].nc]);
        for (int cls = 1; cls < NCLS; cls++) {
            int id = eid(c, g, cls);
            fprintf(f, "  %s:%s", clsname(cls).c_str(), optstr(dom[id][val[id]]).c_str());
        }
        fprintf(f, "\n");
    }
}
static bool load_table(const char *fn) {
    FILE *lf = fopen(fn, "r"); if (!lf) { perror(fn); return false; }
    char line[8192]; int rows = 0;
    while (rows < 4 && fgets(line, sizeof line, lf)) {
        char a, b; int off;
        if (sscanf(line, " %c reads %c:%n", &a, &b, &off) < 2 || (a != 'W' && a != 'B')) continue;
        int c = a == 'B', g = b == 'B';
        char *q = line + off, tok[64]; int n2;
        while (sscanf(q, "%63s%n", tok, &n2) == 1) {
            q += n2;
            string t = tok; size_t colon = t.rfind(':');
            string key = t.substr(0, colon), code = t.substr(colon + 1);
            int cls = -1;
            for (int k = 0; k < NCLS; k++) if (clsname(k) == key) cls = k;
            if (cls < 0) { fprintf(stderr, "unknown class %s\n", key.c_str()); return false; }
            int nc = code[0] == 'B', kind = code.size() > 1 ? (code[1] == 'S' ? STEP : code[1] == 'R' ? REACH : HALF) : STEP;
            int arg = code.size() > 2 ? (int)lround(2 * atof(code.c_str() + 2)) : 0;
            int id = eid(c, g, cls), found = -1;
            for (size_t v = 0; v < dom[id].size(); v++) if (dom[id][v].nc == nc && dom[id][v].kind == kind && (kind == HALF || dom[id][v].a == arg)) found = v;
            if (found < 0) { fprintf(stderr, "entry %s not in the domain\n", tok); return false; }
            val[id] = found;
        }
        rows++;
    }
    fclose(lf);
    return rows == 4;
}
// Static consequences of proved theorems for a P-periodic scale-invariant table (each class
// recurs at arbitrarily small and large distances, an open class is an interval, a
// breakpoint a countable set). Entries (k, x) are same-colour entries. With c = a/2 and the
// class (b, b') or [b] in units of the octave:
//   STEP c: lambda = c u / x;   REACH c: lambda = 1 - c u / x;   HALF: lambda = 1/2.
// Thm 32(1) (no_rendezvous_of_convex_near): some entry has lambda outside [0,1] somewhere.
// Thm 32(2) (no_rendezvous_of_flip_zones): some colour flips at every class, and at some class
//   it can reach (lambda = 1) or the other colour flips and can stay (lambda = 0).
// Thm 32(3) (no_rendezvous_of_no_snare): some colour k fails (a)-(f):
//   not (b): an open class I with k flipping in place, kbar flipping and halving, and k
//            flipping and reaching (R0) at the class of x/2 (uncountably many snare
//            offsets need kbar to halve on I: a step gives countably many, R c lands at a
//            distance of K, from which a run of keeps cannot reach a generic offset);
//   not (c): k keeps on an open class, or k flips in place and kbar keeps on one;
//   not (d): kbar flips with a step c != 0 on an open class (one length per octave);
//   not (e): no open class where kbar keeps with R or H;   not (f): implied by not (d).
//   (not (a) is part of not (b).)
static string member(int id, bool (*pred)(const Opt &, int, int, double, double), int c, int cls) {
    int t = cls - 1, open = t % 2, j = (t / 2) % M;
    double b = (double)(M + j) / M, b2 = (double)(M + j + 1) / M;
    string r;
    for (size_t v = 0; v < dom[id].size(); v++) {
        const Opt &o = dom[id][v];
        if (pred(o, c, open, b, b2)) r += " x" + to_string(id) + "_" + to_string(v);
    }
    return r.empty() ? "false" : "(or" + r + ")";
}
static bool pFlipS0(const Opt &o, int c, int, double, double) { return o.nc != c && o.kind == STEP && o.a == 0; }
static bool pFlipH(const Opt &o, int c, int, double, double) { return o.nc != c && o.kind == HALF; }
static bool pFlipR0(const Opt &o, int c, int, double, double) { return o.nc != c && o.kind == REACH && o.a == 0; }
static bool pFlipStepNZ(const Opt &o, int c, int, double, double) { return o.nc != c && o.kind == STEP && o.a != 0; }
static bool pKeepRH(const Opt &o, int c, int, double, double) { return o.nc == c && (o.kind == REACH || o.kind == HALF); }
static bool pKeep(const Opt &o, int c, int, double, double) { return o.nc == c; }
static bool pFlip(const Opt &o, int c, int, double, double) { return o.nc != c; }
static bool pOut01(const Opt &o, int, int, double b, double) {
    double cc = o.a / 2.0;
    if (o.kind == HALF) return false;
    return cc < 0 || cc > b;
}
static bool pCanReach(const Opt &o, int, int open, double b, double b2) {
    double cc = o.a / 2.0;
    if (o.kind == STEP) return open ? (cc > b && cc < b2) : cc == b;
    return o.kind == REACH && o.a == 0;
}
static bool pFlipCanStay(const Opt &o, int c, int open, double b, double b2) {
    double cc = o.a / 2.0;
    if (o.nc == c) return false;
    if (o.kind == STEP) return o.a == 0;
    if (o.kind == REACH) return open ? (cc > b && cc < b2) : cc == b;
    return false;
}
static void theory_constraints() {
    vector<int> opens;
    for (int cls = 1; cls < NCLS; cls++) if ((cls - 1) % 2) opens.push_back(cls);
    auto half = [&](int cls) { int t = cls - 1, j = (t / 2) % M, kp = (t / 2) / M; return clsid((kp - 1 + P) % P, j, 1); };
    string T = "(or";
    for (int k = 0; k < (SYMW ? 1 : 2); k++) {
        int kb = 1 - k;
        string c1 = "(or", c2 = "(or", c3 = "(and", c4 = "(or";
        for (int I : opens) {
            fprintf(zin, "(declare-const sn%d_%d Bool)\n(assert (=> sn%d_%d (and %s %s %s)))\n", k, I, k, I,
                    member(eid(k, k, I), pFlipS0, k, I).c_str(), member(eid(kb, kb, I), pFlipH, kb, I).c_str(),
                    member(eid(k, k, half(I)), pFlipR0, k, half(I)).c_str());
            c1 += " sn" + to_string(k) + "_" + to_string(I);
            c2 += " " + member(eid(kb, kb, I), pFlipStepNZ, kb, I);
            c3 += " (not " + member(eid(kb, kb, I), pKeepRH, kb, I) + ")";
            c4 += " " + member(eid(k, k, I), pKeep, k, I);
            c4 += " (and " + member(eid(k, k, I), pFlipS0, k, I) + " " + member(eid(kb, kb, I), pKeep, kb, I) + ")";
        }
        T += " (and " + c1 + " false) " + c2 + " false) " + c3 + " true) " + c4 + " false))";
    }
    T += ")";
    fprintf(zin, "(assert %s)\n", T.c_str());
    string c5 = "(or";
    for (int k = 0; k < 2; k++) for (int cls = 1; cls < NCLS; cls++) c5 += " " + member(eid(k, k, cls), pOut01, k, cls);
    fprintf(zin, "(assert %s false))\n", c5.c_str());
    string c6 = "(or";
    for (int k = 0; k < 2; k++) {
        string all = "(and", some = "(or";
        for (int cls = 1; cls < NCLS; cls++) {
            all += " " + member(eid(k, k, cls), pFlip, k, cls);
            some += " " + member(eid(k, k, cls), pCanReach, k, cls) + " " + member(eid(1 - k, 1 - k, cls), pFlipCanStay, 1 - k, cls);
        }
        c6 += " (and " + all + ") " + some + " false))";
    }
    fprintf(zin, "(assert %s)\n", (c6 + ")").c_str());
}
// ---- the closing run of a snare, followed symbolically (Theorem 32(3)(b)) ----
// Exact rationals.
typedef __int128 I128;
static I128 g128(I128 a, I128 b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { I128 t = a % b; a = b; b = t; } return a; }
struct Q { I128 n, d; };
static bool qover;
static Q mkq(I128 n, I128 d = 1) {
    if (d < 0) { n = -n; d = -d; }
    I128 g = g128(n, d); if (g > 1) { n /= g; d /= g; }
    const I128 LIM = (I128)1 << 62;     // products of two such numbers fit in 128 bits
    if (n > LIM || n < -LIM || d > LIM) { qover = true; return {0, 1}; }
    return {n, d};
}
static Q operator+(Q a, Q b) { return mkq(a.n * b.d + b.n * a.d, a.d * b.d); }
static Q operator-(Q a, Q b) { return mkq(a.n * b.d - b.n * a.d, a.d * b.d); }
static Q operator*(Q a, Q b) { return mkq(a.n * b.n, a.d * b.d); }
static Q operator/(Q a, Q b) { return mkq(a.n * b.d, a.d * b.n); }
static bool operator<(Q a, Q b) { return a.n * b.d < b.n * a.d; }
static bool operator==(Q a, Q b) { return a.n == b.n && a.d == b.d; }
static bool operator<=(Q a, Q b) { return !(b < a); }
static Q pow2(int k) { return k >= 0 ? mkq((I128)1 << k) : mkq(1, (I128)1 << (-k)); }
static int qsign(Q a) { return a.n > 0 ? 1 : a.n < 0 ? -1 : 0; }
static Q qabs(Q a) { return a.n < 0 ? mkq(-a.n, a.d) : a; }
static int qoct(Q y) {           // y > 0: the k with 2^k <= y < 2^(k+1)
    int k = 0;
    if (y.n <= 0) { qover = true; return 0; }
    while (k < 60 && pow2(k + 1) <= y) k++;
    while (k > -60 && y < pow2(k)) k--;
    if (k >= 60 || k <= -60) qover = true;
    return k;
}
// class of a distance y > 0; *u = unit of its octave; *bp = breakpoint?
static int qclass(Q y, Q *u, bool *bp) {
    int k = qoct(y);
    *u = pow2(k);
    Q r = (y / *u - mkq(1)) * mkq(M);          // in [0, M)
    I128 j = r.n / r.d;
    *bp = (r.d == 1);
    int kp = ((k % P) + P) % P;
    return clsid(kp, (int)j, *bp ? 0 : 1);
}
static int RUNCAP = 400;
// explicit run from a constant offset o with colour c: 0 ends, 1 endless (repeats up to 2^P), 2 unknown
static int run_const(Q o, int c, set<int> &ents) {
    vector<pair<Q,int>> seen;
    for (int step = 0; step < RUNCAP; step++) {
        if (o.n == 0) return 0;
        if (qover) return 2;
        Q a = qabs(o); int sg = qsign(o);
        Q z = a;                                 // normalise |o| into [1, 2^P)
        while (z < mkq(1)) z = z * pow2(P);
        while (pow2(P) <= z) z = z / pow2(P);
        if (qover) return 2;
        for (auto &pr : seen) if (pr.first == z && pr.second == c) return 1;
        seen.push_back({z, c});
        Q u; bool bp; int cls = qclass(a, &u, &bp);
        int id = eid(c, c, cls); ents.insert(id);
        const Opt &op = dom[id][val[id]];
        Q cu = mkq(op.a, 2) * u;
        if (op.kind == STEP) o = o - mkq(sg) * cu;
        else if (op.kind == REACH) o = mkq(sg) * cu;
        else o = o / mkq(2);
        c = op.nc;
    }
    return 2;
}
struct Piece { Q lo, hi, A, B; int col, depth; vector<array<Q,2>> hA; vector<int> hc; };
static int PIECECAP = 4000, DEPTHCAP = 120;
static int allState[2];            // run_all memo: -1 unknown yet, 3 computing, else result
static set<int> allEnts[2];
static int run_all(int col);
// The runs from the offsets A x + B, x in (lo, hi), with colour col, next to a frozen robot.
// Returns 0 (dead: every run ends, but for countably many x), 1 (live: an open set of x with
// endless runs), 2 (unknown). ents: the entries consulted.
static int run_family(Q lo0, Q hi0, Q A0, Q B0, int col0, set<int> &ents) {
    vector<Piece> st;
    st.push_back({lo0, hi0, A0, B0, col0, 0, {}, {}});
    int pieces = 0; bool unknown = false;
    while (!st.empty()) {
        Piece pc = st.back(); st.pop_back();
        if (++pieces > PIECECAP || pc.depth > DEPTHCAP || qover) { unknown = true; continue; }
        if (pc.A.n == 0) {
            int r = run_const(pc.B, pc.col, ents);
            if (r == 1 && !qover) return 1;
            unknown = unknown || r != 0 || qover;
            continue;
        }
        auto off = [&](Q x) { return pc.A * x + pc.B; };
        vector<Q> cuts{pc.lo, pc.hi};
        Q x0 = mkq(0) - pc.B / pc.A;
        bool zin_ = !(x0 < pc.lo) && !(pc.hi < x0);       // |offset| has infimum 0 on the piece
        if (pc.lo < x0 && x0 < pc.hi) cuts.push_back(x0);
        Q y1 = qabs(off(pc.lo)), y2 = qabs(off(pc.hi));
        Q ymax = y1 < y2 ? y2 : y1;
        Q ymin = zin_ ? mkq(0) : (y1 < y2 ? y1 : y2);
        Q theta = mkq(0);
        if (zin_) {   // below theta (a power of 2^P) the offsets are scaled copies of whole periods
            int m = qoct(ymax) / P - 1;
            if (qoct(ymax) < 0 && qoct(ymax) % P != 0) m--;
            theta = pow2(P * m);
            while (!(theta < ymax)) theta = theta / pow2(P);
            for (int sg = -1; sg <= 1; sg += 2) {
                Q x = (mkq(sg) * theta - pc.B) / pc.A;
                if (pc.lo < x && x < pc.hi) cuts.push_back(x);
            }
            ymin = theta;
        }
        int k0 = qoct(ymin), k1 = qoct(ymax);
        for (int oc = k0; oc <= k1 + 1; oc++) for (int jj = 0; jj < M; jj++) {
            Q v = pow2(oc) * mkq(M + jj, M);
            if (!(ymin < v && v < ymax)) continue;
            for (int sg = -1; sg <= 1; sg += 2) {
                Q x = (mkq(sg) * v - pc.B) / pc.A;
                if (pc.lo < x && x < pc.hi) cuts.push_back(x);
            }
        }
        sort(cuts.begin(), cuts.end(), [](Q a, Q b) { return a < b; });
        for (size_t q = 0; q + 1 < cuts.size(); q++) {
            Q a = cuts[q], b = cuts[q + 1];
            if (!(a < b)) continue;
            Q mid = (a + b) / mkq(2);
            Q om = off(mid);
            if (om.n == 0) { unknown = true; continue; }
            if (zin_ && qabs(om) < theta) {
                int r = run_all(pc.col);
                for (int id : allEnts[pc.col]) ents.insert(id);
                if (r == 1 && !qover) return 1;
                if (r != 0) unknown = true;
                continue;
            }
            int sg = qsign(om);
            Q u; bool bp; int cls = qclass(qabs(om), &u, &bp);
            int id = eid(pc.col, pc.col, cls); ents.insert(id);
            const Opt &op = dom[id][val[id]];
            Q cu = mkq(op.a, 2) * u;
            Piece nx{a, b, pc.A, pc.B, op.nc, pc.depth + 1, pc.hA, pc.hc};
            nx.hA.push_back({pc.A, pc.B}); nx.hc.push_back(pc.col);
            if (op.kind == STEP) nx.B = pc.B - mkq(sg) * cu;
            else if (op.kind == REACH) { if (op.a == 0) continue; nx.A = mkq(0); nx.B = mkq(sg) * cu; }
            else { nx.A = pc.A / mkq(2); nx.B = pc.B / mkq(2); }
            // lasso: the offsets of this piece, scaled by 2^(Pq) or mirrored, lie among the offsets
            // that an earlier step gave the same x (all of which follow the same path from there)
            if (nx.A.n != 0) {
                Q e1 = nx.A * a + nx.B, e2 = nx.A * b + nx.B;
                if (e2 < e1) swap(e1, e2);
                for (size_t m = 0; m < nx.hA.size(); m++) {
                    if (nx.hc[m] != nx.col) continue;
                    Q f1 = nx.hA[m][0] * a + nx.hA[m][1], f2 = nx.hA[m][0] * b + nx.hA[m][1];
                    if (f2 < f1) swap(f1, f2);
                    for (int qq = -3; qq <= 3; qq++) for (int mir = -1; mir <= 1; mir += 2) {
                        Q sc = mkq(mir) * pow2(P * qq);
                        Q g1 = sc * e1, g2 = sc * e2;
                        if (g2 < g1) swap(g1, g2);
                        if (!qover && f1 <= g1 && g2 <= f2) {
                            if (getenv("LASSO")) {
                                auto D = [](Q v) { return (double)v.n / (double)v.d; };
                                fprintf(stderr, "lasso: x in (%.6g, %.6g), colour %c, offsets (%.6g, %.6g) scaled by %+g^%d into (%.6g, %.6g) at step %zu of %d\n",
                                        D(a), D(b), CN[nx.col], D(e1), D(e2), (double)mir, P * qq, D(f1), D(f2), m, nx.depth);
                            }
                            return 1;
                        }
                    }
                }
            }
            st.push_back(nx);
        }
    }
    return (unknown || qover) ? 2 : 0;
}
// the runs of colour col from every offset of one period, (1, 2^P); by scale invariance and
// mirror symmetry this is the fate of every offset of colour col
static int run_all(int col) {
    // Needed while being computed: a cycle of passages near 0. Each passage maps infinitely many
    // disjoint intervals of offsets onto a whole period, so the offsets that pass for ever form
    // the limit set of a system with infinitely many branches: uncountable. Live.
    if (allState[col] == 3) return 1;
    if (allState[col] >= 0) return allState[col];
    allState[col] = 3;
    allEnts[col].clear();
    set<int> e;
    int r = run_family(mkq(1), pow2(P), mkq(1), mkq(0), col, e);
    allEnts[col] = e;
    allState[col] = r;
    return r;
}
// Theorem 32(3)(b) for colour k at the open class I: the snare is set at every x of I
// (k flips in place, kbar flips and halves, k flips and reaches at x/2), and the run of kbar
// from offset x/2 matters.
static int closing_run(int k, int I, set<int> &ents) {
    int t = I - 1, j = (t / 2) % M, kp = (t / 2) / M;
    qover = false;
    Q lo = pow2(kp) * mkq(M + j, M), hi = pow2(kp) * mkq(M + j + 1, M);
    int r = run_family(lo, hi, mkq(1, 2), mkq(0), 1 - k, ents);
    return qover ? 2 : r;
}
// Static parts of not (c), (d), (e) for colour k, on the current table
static bool static_rest(int k) {
    int kb = 1 - k; bool c2 = false, c3 = true, c4 = false;
    for (int cls = 1; cls < NCLS; cls++) {
        if ((cls - 1) % 2 == 0) continue;
        const Opt &a = dom[eid(k, k, cls)][val[eid(k, k, cls)]], &b = dom[eid(kb, kb, cls)][val[eid(kb, kb, cls)]];
        if (b.nc != kb && b.kind == STEP && b.a != 0) c2 = true;
        if (b.nc == kb && (b.kind == REACH || b.kind == HALF)) c3 = false;
        if (a.nc == k) c4 = true;
        if (a.nc != k && a.kind == STEP && a.a == 0 && b.nc == kb) c4 = true;
    }
    return c2 && c3 && c4;
}
static long long nDead = 0;

// ---- no_rendezvous_of_gen with K = Q ----
// If A solved rendezvous, halts_of_solves and reach_noSR_of_solves give the fields halts and
// part of Gen A K; in this model every exceptional distance and length is rational and a
// rational distance gives a rational length (exc, clo for K = Q). So A fails as soon as each
// colour c satisfies Flips Q c or Tame Q c (field side), and no_rendezvous_of_gen applies.
//   Flips Q c: at every irrational distance c flips, and where c flips in place the other
//   colour flips too.
//   Tame Q c: no plateau, or no bad snare at an irrational x: the run of cbar from h = x/2 ends,
//   or at a phase of colour cbar it is not astray (offset not = h mod Q, or a move of
//   irrational length away from h), or it sees the flight of the frozen robot, [0, h], at an
//   irrational distance where cbar moves by an irrational length (R or H), save at h itself
//   where flips are excused.
static const Opt &ent(int c, int cls) { return dom[eid(c, c, cls)][val[eid(c, c, cls)]]; }
static bool isRH(const Opt &o) { return o.kind == REACH || o.kind == HALF; }
static bool openRH(int c) {
    for (int cls = 1; cls < NCLS; cls++) if ((cls - 1) % 2 && isRH(ent(c, cls))) return true;
    return false;
}
static bool openKeepRH(int c) {
    for (int cls = 1; cls < NCLS; cls++) if ((cls - 1) % 2 && isRH(ent(c, cls)) && ent(c, cls).nc == c) return true;
    return false;
}
// does [d1, d2] (0 < d1 < d2) contain an open sub-interval of a class where c moves by R or H?
static bool meetsRH(Q d1, Q d2, int c) {
    if (!(d1 < d2)) return false;
    if (d1.n <= 0 || pow2(P) * d1 <= d2) return openRH(c);
    int k0 = qoct(d1), k1 = qoct(d2);
    for (int k = k0; k <= k1; k++) for (int j = 0; j < M; j++) {
        Q v = pow2(k) * mkq(M + j, M), w = pow2(k) * mkq(M + j + 1, M);
        Q lo = d1 < v ? v : d1, hi = d2 < w ? d2 : w;
        int kp = ((k % P) + P) % P;
        if (lo < hi && isRH(ent(c, clsid(kp, j, 1)))) return true;
    }
    return false;
}
// From any offset with colour c, a bound K on |offset at the next phase of colour cbar| / |offset|
// (or the run ends before); -1 if not established.
static Q growthCache[2]; static int growthState[2];
static Q keep_growth(int c) {
    if (growthState[c] == 1) return growthCache[c];
    if (growthState[c] == 2) return mkq(-1);
    growthState[c] = 2;
    struct GP { Q lo, hi, A, B; int depth; };
    vector<GP> st{{mkq(1), pow2(P), mkq(1), mkq(0), 0}};
    Q best = mkq(1); int pieces = 0;
    while (!st.empty()) {
        GP g = st.back(); st.pop_back();
        if (++pieces > PIECECAP || g.depth > 40 || qover) return mkq(-1);
        auto off = [&](Q x) { return g.A * x + g.B; };
        vector<Q> cuts{g.lo, g.hi};
        if (g.A.n == 0) {   // constant offset: one explicit step at a time
            Q o = g.B; if (o.n == 0) continue;
            Q u; bool bp; int cls = qclass(qabs(o), &u, &bp);
            const Opt &op = ent(c, cls);
            Q cu = mkq(op.a, 2) * u; int sg = qsign(o);
            Q o2 = op.kind == STEP ? o - mkq(sg) * cu : op.kind == REACH ? mkq(sg) * cu : o / mkq(2);
            Q r = qabs(o2) / g.lo; if (best < r) best = r;
            Q r1 = qabs(o) / g.lo; if (best < r1) best = r1;
            if (op.nc == c && o2.n != 0) st.push_back({g.lo, g.hi, mkq(0), o2, g.depth + 1});
            continue;
        }
        Q x0 = mkq(0) - g.B / g.A;
        if (!(x0 < g.lo) && !(g.hi < x0)) return mkq(-1);     // passes near 0: not handled
        Q y1 = qabs(off(g.lo)), y2 = qabs(off(g.hi));
        Q ymin = y1 < y2 ? y1 : y2, ymax = y1 < y2 ? y2 : y1;
        for (int oc = qoct(ymin); oc <= qoct(ymax) + 1; oc++) for (int jj = 0; jj < M; jj++) {
            Q v = pow2(oc) * mkq(M + jj, M);
            if (!(ymin < v && v < ymax)) continue;
            for (int sg = -1; sg <= 1; sg += 2) { Q x = (mkq(sg) * v - g.B) / g.A; if (g.lo < x && x < g.hi) cuts.push_back(x); }
        }
        sort(cuts.begin(), cuts.end(), [](Q a, Q b) { return a < b; });
        for (size_t q = 0; q + 1 < cuts.size(); q++) {
            Q a = cuts[q], b = cuts[q + 1];
            if (!(a < b)) continue;
            Q om = off((a + b) / mkq(2)); int sg = qsign(om);
            Q u; bool bp; int cls = qclass(qabs(om), &u, &bp);
            const Opt &op = ent(c, cls);
            Q cu = mkq(op.a, 2) * u;
            GP nx{a, b, g.A, g.B, g.depth + 1};
            if (op.kind == STEP) nx.B = g.B - mkq(sg) * cu;
            else if (op.kind == REACH) { if (op.a == 0) continue; nx.A = mkq(0); nx.B = mkq(sg) * cu; }
            else { nx.A = g.A / mkq(2); nx.B = g.B / mkq(2); }
            // ratio |offset| / x, monotone in x on the piece: at its ends
            for (Q x : {a, b}) {
                Q r = qabs(nx.A * x + nx.B) / x; if (best < r) best = r;
                Q r0 = qabs(g.A * x + g.B) / x; if (best < r0) best = r0;
            }
            if (op.nc == c) st.push_back(nx);
        }
    }
    growthState[c] = 1; growthCache[c] = best;
    return best;
}
// explicit run from a constant offset with colour c (not cbar) until a phase of colour cbar or
// the end: true if reached (then not astray), false if unknown
static bool const_reaches(Q o, int c, int cbar) {
    for (int step = 0; step < RUNCAP; step++) {
        if (o.n == 0 || qover) return o.n == 0 && !qover;
        if (c == cbar) return true;
        Q u; bool bp; int cls = qclass(qabs(o), &u, &bp);
        const Opt &op = ent(c, cls);
        Q cu = mkq(op.a, 2) * u; int sg = qsign(o);
        o = op.kind == STEP ? o - mkq(sg) * cu : op.kind == REACH ? mkq(sg) * cu : o / mkq(2);
        c = op.nc;
    }
    return false;
}
// Tame at the snare class I of colour c: true if every irrational x of I is excused
static bool tame_class(int c, int I) {
    int cb = 1 - c;
    if (openKeepRH(cb)) return true;       // phase 0: [0, h] meets a class where cbar keeps with R or H
    int t = I - 1, j = (t / 2) % M, kp = (t / 2) / M;
    Q lo0 = pow2(kp) * mkq(M + j, M), hi0 = pow2(kp) * mkq(M + j + 1, M);
    Q hmin = lo0 / mkq(2);
    bool rh = openRH(cb);
    struct TP { Q lo, hi, A, B; int col, depth; };
    vector<TP> st{{lo0, hi0, mkq(1, 2), mkq(0), cb, 0}};
    int pieces = 0;
    while (!st.empty()) {
        TP g = st.back(); st.pop_back();
        if (++pieces > PIECECAP || g.depth > DEPTHCAP || qover) return false;
        bool phase = (g.col == cb && g.depth >= 1);
        if (phase && !(g.A == mkq(1, 2))) continue;           // not astray: offset left the class of h
        if (g.A.n == 0) {                                     // constant offset, colour c
            if (!const_reaches(g.B, g.col, cb)) return false;
            continue;
        }
        auto off = [&](Q x) { return g.A * x + g.B; };
        vector<Q> cuts{g.lo, g.hi};
        Q x0 = mkq(0) - g.B / g.A;
        bool zin_ = !(x0 < g.lo) && !(g.hi < x0);
        if (g.lo < x0 && x0 < g.hi) cuts.push_back(x0);
        Q y1 = qabs(off(g.lo)), y2 = qabs(off(g.hi));
        Q ymax = y1 < y2 ? y2 : y1, ymin = zin_ ? mkq(0) : (y1 < y2 ? y1 : y2);
        Q theta = mkq(0);
        if (zin_) {
            // below theta: if the colour is cbar this phase sees the flight at all small scales;
            // if it is c, the next phase of cbar is within K theta, still small
            Q K = g.col == cb ? mkq(1) : keep_growth(g.col);
            if (K.n < 0 || !rh) return false;
            theta = hmin / (K * pow2(P + 2));
            if (!(theta < ymax)) theta = ymax / mkq(2);
            if (!(theta * K * pow2(P + 2) <= hmin)) return false;
            for (int sg = -1; sg <= 1; sg += 2) { Q x = (mkq(sg) * theta - g.B) / g.A; if (g.lo < x && x < g.hi) cuts.push_back(x); }
            ymin = theta;
        }
        for (int oc = qoct(ymin); oc <= qoct(ymax) + 1; oc++) for (int jj = 0; jj < M; jj++) {
            Q v = pow2(oc) * mkq(M + jj, M);
            if (!(ymin < v && v < ymax)) continue;
            for (int sg = -1; sg <= 1; sg += 2) { Q x = (mkq(sg) * v - g.B) / g.A; if (g.lo < x && x < g.hi) cuts.push_back(x); }
        }
        if (phase) { Q xs = mkq(-2) * g.B; if (g.lo < xs && xs < g.hi) cuts.push_back(xs); }   // where the offset meets 0... and h - B
        sort(cuts.begin(), cuts.end(), [](Q a, Q b) { return a < b; });
        for (size_t q = 0; q + 1 < cuts.size(); q++) {
            Q a = cuts[q], b = cuts[q + 1];
            if (!(a < b)) continue;
            Q mid = (a + b) / mkq(2);
            Q om = off(mid);
            if (om.n == 0) return false;
            if (zin_ && qabs(om) < theta) continue;           // excused (see above)
            int sg = qsign(om);
            Q u; bool bp; int cls = qclass(qabs(om), &u, &bp);
            const Opt &op = ent(g.col, cls);
            if (phase) {
                // A = 1/2: the offset is h + B. A move of irrational length (R, H) away from h: not astray
                if (isRH(op) && !(g.B.n == 0)) continue;
                // the flight [0, h] seen from h + B: common distances over the piece
                bool seen = false;
                if (g.B.n > 0) seen = meetsRH(g.B, a / mkq(2) + g.B, cb);
                else if (g.B.n < 0) {
                    if (!(a / mkq(2) + g.B < mkq(0))) seen = rh;                  // offset in [0, h): distances down to 0
                    else seen = meetsRH(mkq(0) - g.B - a / mkq(2), mkq(0) - g.B, cb);   // common to all x of (a, b)
                }
                if (seen) continue;
            }
            Q cu = mkq(op.a, 2) * u;
            TP nx{a, b, g.A, g.B, op.nc, g.depth + 1};
            if (op.kind == STEP) nx.B = g.B - mkq(sg) * cu;
            else if (op.kind == REACH) { if (op.a == 0) continue; nx.A = mkq(0); nx.B = mkq(sg) * cu; }   // R0: the run ends
            else { nx.A = g.A / mkq(2); nx.B = g.B / mkq(2); }
            st.push_back(nx);
        }
    }
    return !qover;
}
static bool flipsQ(int c) {
    for (int cls = 1; cls < NCLS; cls++) {
        if ((cls - 1) % 2 == 0) continue;
        const Opt &a = ent(c, cls);
        if (a.nc == c) return false;
        if (a.kind == STEP && a.a == 0 && ent(1 - c, cls).nc == 1 - c) return false;
    }
    return true;
}
static long long nGen = 0;
// true if no_rendezvous_of_gen (K = Q) refutes the current table
static bool gen_check(bool verbose = false) {
    growthState[0] = growthState[1] = 0;
    for (int c = 0; c < 2; c++) {
        qover = false;
        bool ok = flipsQ(c);
        if (verbose) printf("gen: colour %c flips outside Q: %s\n", CN[c], ok ? "yes" : "no");
        if (ok) continue;
        ok = true;
        for (int I = 1; I < NCLS && ok; I++) {
            if ((I - 1) % 2 == 0) continue;
            int t = I - 1, j = (t / 2) % M, kp = (t / 2) / M, hI = clsid((kp - 1 + P) % P, j, 1);
            if (!pFlipS0(ent(c, I), c, 1, 0, 0)) continue;
            if (!pFlipH(ent(1 - c, I), 1 - c, 1, 0, 0)) continue;
            if (!pFlipR0(ent(c, hI), c, 1, 0, 0)) continue;
            bool tm = tame_class(c, I);
            if (verbose) printf("gen: snare of %c on %s: %s\n", CN[c], clsname(I).c_str(), tm ? "tame" : "not shown tame");
            if (!tm) ok = false;
        }
        if (!ok) return false;
    }
    return true;
}
// ---- endless runs ----
// HALTS (Lean halts_of_solves, Chains.lean): both robots idle with colour col at distance |o|;
//   solo step (entry keeps the colour, lambda != 1): o -> o - len; synchronous step
//   (lambda != 1/2): o -> o - 2 len, colour nc. An endless sequence refutes the table.
// STOP (explicit execution): robot s idle at 0, robot m at offset o, colours s != m. Where s
//   reads m it stays and keeps its colour, so m runs alone: o -> o - len while it keeps m.
//   s Looks only while m is idle. An endless run of m is a fair execution that never gathers.
// Pieces: starting distances x in (lo, hi), offset A x + B after `depth` steps. A lasso: the
// offsets of the piece at step k, times +-2^(Pq), lie inside the offsets that step i < k gave
// the same x, with the same colour: then the steps i..k repeat forever (scale invariance).
struct EP { Q lo, hi, A, B; int col, cls, eidv; char ch = 0; };
static vector<EP> epath;
static int epieces, ECAP = 20000, EDEPTH = 40;
static bool eunknown;
static vector<int> elasso;          // entries of the certified run
static string ecert;                // its description
static void img(const EP &g, Q lo, Q hi, Q &a, Q &b) {
    a = g.A * lo + g.B; b = g.A * hi + g.B;
    if (b < a) swap(a, b);
}
// apply the recorded step st (of epath) to the piece offset A s + B, s in (lo, hi); false if
// the piece leaves the recorded class
static bool replay_step(int mode, int sm, int st, Q lo, Q hi, Q &A, Q &B, int &col) {
    Q e1 = A * lo + B, e2 = A * hi + B;
    if (qover || e1.n == 0 || e2.n == 0 || qsign(e1) != qsign(e2)) return false;
    Q d1 = qabs(e1), d2 = qabs(e2); if (d2 < d1) swap(d1, d2);
    Q u; bool bp; int cls = qclass((d1 + d2) / mkq(2), &u, &bp);
    if (cls != epath[st].cls) return false;
    if (A.n != 0) {
        if (bp) return false;
        int t = cls - 1, j = (t / 2) % M;
        Q clo = u * mkq(M + j, M), chi = u * mkq(M + j + 1, M);
        if (d1 < clo || chi < d2) return false;
    }
    int sg = qsign(e1);
    int id = epath[st].eidv % 100000;
    const Opt &op = dom[id][val[id]];
    Q cu = mkq(op.a, 2) * u;
    int f = epath[st].ch == 'Y' ? 2 : 1;
    if (op.kind == STEP) B = B - mkq(f * sg) * cu;
    else if (op.kind == REACH) { Q nA = A - mkq(f) * A, nB = B - mkq(f) * (B - mkq(sg) * cu); A = nA; B = nB; }
    else { A = A - mkq(f) * A / mkq(2); B = B - mkq(f) * B / mkq(2); }
    if (mode == 0 && epath[st].ch == 'Y') col = op.nc;
    return !qover && !(A.n == 0 && B.n == 0);
}
static void lasso_entries(int mode, int sm, int from, int to) {
    elasso.clear();
    for (int j = from; j <= to; j++) {
        elasso.push_back(epath[j].eidv % 100000);
        if (mode == 1) elasso.push_back(eid(sm, 1 - sm, epath[j].cls));
    }
}
static bool lasso_at(int mode, int sm) {
    const EP &k = epath.back();
    Q t1, t2; img(k, k.lo, k.hi, t1, t2);
    static bool nosamex = getenv("NOSAMEX") != nullptr;
    for (int i = (int)epath.size() - 2; i >= 0 && !nosamex; i--) {
        const EP &e = epath[i];
        if (e.col != k.col) continue;
        Q s1, s2; img(e, k.lo, k.hi, s1, s2);
        if (qover) return false;
        if (s1.n == 0 || s2.n == 0 || t1.n == 0 || t2.n == 0) continue;
        int sg = qsign(s1) * qsign(t1);
        if (qsign(s1) != qsign(s2) || qsign(t1) != qsign(t2)) continue;
        int q0 = (qoct(qabs(s1)) - qoct(qabs(t1))) / P;
        for (int q = q0 - 1; q <= q0 + 1; q++) {
            Q f = mkq(sg) * pow2(P * q);
            Q u1 = f * t1, u2 = f * t2; if (u2 < u1) swap(u1, u2);
            if (qover) return false;
            if (s1 <= u1 && u2 <= s2) {
                lasso_entries(mode, sm, 1, (int)epath.size() - 1);
                string chs;
                for (size_t j = 1; j < epath.size(); j++) chs += epath[j].ch;
                char buf[512];
                const EP &e0 = epath[0];
                snprintf(buf, sizeof buf, "%s x in (%lld/%lld, %lld/%lld) start %lld/%lld %lld/%lld col %c steps %s lasso %d %zu scale %c2^%d",
                         mode == 0 ? "HALTS" : "STOP", (long long)k.lo.n, (long long)k.lo.d, (long long)k.hi.n, (long long)k.hi.d,
                         (long long)e0.A.n, (long long)e0.A.d, (long long)e0.B.n, (long long)e0.B.d, CN[e0.col],
                         chs.c_str(), i, epath.size() - 1, sg > 0 ? '+' : '-', P * q);
                ecert = buf;
                return true;
            }
        }
    }
    // the whole class: node i and node k in the same class with the same colour; replay the
    // steps i+1..k on the open class J of node i and look for J -> J (times +-2^(Pq))
    int kk = (int)epath.size() - 1;
    for (int i = kk - 1; i >= 0; i--) {
        const EP &e = epath[i];
        if (e.col != k.col) continue;
        Q xm = (k.lo + k.hi) / mkq(2);
        Q oi = e.A * xm + e.B, ok = k.A * xm + k.B;
        if (qover || oi.n == 0 || ok.n == 0) return false;
        Q u, uk; bool bp, bpk;
        int ci = qclass(qabs(oi), &u, &bp), ck = qclass(qabs(ok), &uk, &bpk);
        if (bp || bpk || ci != ck || ci != epath[i + 1].cls) continue;
        int t = ci - 1, j = (t / 2) % M;
        Q lo = u * mkq(M + j, M), hi = u * mkq(M + j + 1, M);
        int sgi = qsign(oi);
        Q A = mkq(sgi), B = mkq(0); int col = e.col;
        bool good = true;
        for (int st = i + 1; st <= kk && good; st++) good = replay_step(mode, sm, st, lo, hi, A, B, col);
        if (!good || col != e.col) continue;
        Q t1 = A * lo + B, t2 = A * hi + B; if (t2 < t1) swap(t1, t2);
        if (qover || t1.n == 0 || t2.n == 0 || qsign(t1) != qsign(t2)) continue;
        Q s1 = mkq(sgi) * lo, s2 = mkq(sgi) * hi; if (s2 < s1) swap(s1, s2);
        int sg = qsign(s1) * qsign(t1);
        int q0 = (qoct(qabs(s1)) - qoct(qabs(t1))) / P;
        for (int q = q0 - 1; q <= q0 + 1; q++) {
            Q f = mkq(sg) * pow2(P * q);
            Q u1 = f * t1, u2 = f * t2; if (u2 < u1) swap(u1, u2);
            if (qover) return false;
            if (s1 <= u1 && u2 <= s2) {
                lasso_entries(mode, sm, i + 1, kk);
                string chs;
                for (int jj = i + 1; jj <= kk; jj++) chs += epath[jj].ch;
                char buf[512];
                snprintf(buf, sizeof buf, "%s x in (%lld/%lld, %lld/%lld) start %d/1 0/1 col %c steps %s lasso 0 %d scale %c2^%d",
                         mode == 0 ? "HALTS" : "STOP", (long long)lo.n, (long long)lo.d, (long long)hi.n, (long long)hi.d,
                         sgi, CN[e.col], chs.c_str(), kk - i, sg > 0 ? '+' : '-', P * q);
                ecert = buf;
                return true;
            }
        }
    }
    return false;
}
// mode 0: HALTS (sm unused); mode 1: STOP with stopper sm, mover 1 - sm
static bool endless_rec(int mode, int sm) {
    if (lasso_at(mode, sm)) return true;
    EP g = epath.back();
    if (++epieces > ECAP || (int)epath.size() > EDEPTH || qover) { eunknown = true; return false; }
    vector<pair<Q, Q>> parts;
    if (g.A.n == 0) parts.push_back({g.lo, g.hi});
    else {
        vector<Q> cuts{g.lo, g.hi};
        Q x0 = mkq(0) - g.B / g.A;
        if (g.lo < x0 && x0 < g.hi) cuts.push_back(x0);
        Q y1 = qabs(g.A * g.lo + g.B), y2 = qabs(g.A * g.hi + g.B);
        Q ymin = y1 < y2 ? y1 : y2, ymax = y1 < y2 ? y2 : y1;
        if (!(g.lo < x0 && x0 < g.hi) && ymin.n == 0) { eunknown = true; return false; }
        if (g.lo < x0 && x0 < g.hi) ymin = ymax / pow2(30);   // no lasso through 0: give up below
        for (int oc = qoct(ymin); oc <= qoct(ymax) + 1; oc++) for (int jj = 0; jj < M; jj++) {
            Q v = pow2(oc) * mkq(M + jj, M);
            if (!(ymin < v && v < ymax)) continue;
            for (int sg = -1; sg <= 1; sg += 2) { Q x = (mkq(sg) * v - g.B) / g.A; if (g.lo < x && x < g.hi) cuts.push_back(x); }
        }
        sort(cuts.begin(), cuts.end(), [](Q a, Q b) { return a < b; });
        for (size_t q = 0; q + 1 < cuts.size(); q++) if (cuts[q] < cuts[q + 1]) parts.push_back({cuts[q], cuts[q + 1]});
        if (g.lo < x0 && x0 < g.hi) { eunknown = true; }   // pieces near the zero are cut coarsely: not exhaustive
    }
    if (qover) { eunknown = true; return false; }
    for (auto &pr : parts) {
        Q a = pr.first, b = pr.second;
        Q om = g.A.n == 0 ? g.B : g.A * ((a + b) / mkq(2)) + g.B;
        if (om.n == 0) continue;
        int sg = qsign(om);
        Q u; bool bp; int cls = qclass(qabs(om), &u, &bp);
        if (g.A.n != 0 && bp) continue;                      // only at a cut: not an open piece
        if (g.A.n != 0) {                                    // the piece must stay in one class and one side
            Q e1 = g.A * a + g.B, e2 = g.A * b + g.B;
            if (qsign(e1) * qsign(e2) < 0) continue;
        }
        if (mode == 0) {
            int id = eid(g.col, g.col, cls);
            const Opt &op = dom[id][val[id]];
            Q cu = mkq(op.a, 2) * u;
            // solo
            if (op.nc == g.col && !(op.kind == REACH && op.a == 0)) {
                EP nx{a, b, g.A, g.B, g.col, cls, id, 'S'};
                if (op.kind == STEP) nx.B = g.B - mkq(sg) * cu;
                else if (op.kind == REACH) { nx.A = mkq(0); nx.B = mkq(sg) * cu; }
                else { nx.A = g.A / mkq(2); nx.B = g.B / mkq(2); }
                if (!(nx.A.n == 0 && nx.B.n == 0)) { epath.push_back(nx); bool r = endless_rec(mode, sm); epath.pop_back(); if (r) return true; }
            }
            // synchronous
            if (op.kind != HALF) {
                EP nx{a, b, g.A, g.B, op.nc, cls, id + 100000, 'Y'};
                if (op.kind == STEP) nx.B = g.B - mkq(2 * sg) * cu;
                else { nx.A = mkq(0) - g.A; nx.B = mkq(0) - g.B + mkq(2 * sg) * cu; }   // -o + 2 sg a u
                if (!(nx.A.n == 0 && nx.B.n == 0)) { epath.push_back(nx); bool r = endless_rec(mode, sm); epath.pop_back(); if (r) return true; }
            }
        } else {
            int mv = 1 - sm;
            int ids = eid(sm, mv, cls);
            const Opt &os = dom[ids][val[ids]];
            if (!(os.nc == sm && os.kind == STEP && os.a == 0)) continue;   // s must stay and keep there
            int id = eid(mv, sm, cls);
            const Opt &op = dom[id][val[id]];
            if (op.nc != mv || (op.kind == REACH && op.a == 0)) continue;
            Q cu = mkq(op.a, 2) * u;
            EP nx{a, b, g.A, g.B, mv, cls, id, 'M'};
            if (op.kind == STEP) nx.B = g.B - mkq(sg) * cu;
            else if (op.kind == REACH) { nx.A = mkq(0); nx.B = mkq(sg) * cu; }
            else { nx.A = g.A / mkq(2); nx.B = g.B / mkq(2); }
            if (nx.A.n == 0 && nx.B.n == 0) continue;
            epath.push_back(nx);
            bool r = endless_rec(mode, sm);
            epath.pop_back();
            if (r) return true;
        }
    }
    return false;
}
static long long nEnd = 0;
// true if an endless run (HALTS or STOP) is certified; the entries it uses in elasso
static bool endless_check(bool verbose = false) {
    for (int mode = getenv("ENDSTOP") ? 1 : 0; mode < 2; mode++) for (int c = 0; c < 2; c++) {
        int cls0 = 1;
        for (int I = cls0; I < NCLS; I++) {
            int t = I - 1, j = (t / 2) % M, kp = (t / 2) / M; bool open = t % 2;
            Q lo = pow2(kp) * mkq(M + j, M), hi = pow2(kp) * mkq(M + j + 1, M);
            qover = false; epieces = 0; eunknown = false; epath.clear();
            int col = mode == 0 ? c : 1 - c;
            if (open) epath.push_back({lo, hi, mkq(1), mkq(0), col, I, -1});
            else epath.push_back({mkq(1), mkq(2), mkq(0), lo, col, I, -1});
            if (endless_rec(mode, c)) {
                for (int &id : elasso) if (id >= 100000) id -= 100000;
                if (verbose) printf("endless run: %s (colour %c, from class %s), %zu entries\n", ecert.c_str(), CN[col], clsname(I).c_str(), elasso.size());
                return true;
            }
        }
    }
    if (verbose) printf("endless run: none found\n");
    return false;
}
// returns true if Theorem 32(3) refutes the current table; adds the learned clauses
static bool EMIT = true;
static bool snare_check() {
    bool alive = false;
    allState[0] = allState[1] = -1;
    for (int k = 0; k < 2; k++) {
        if (!static_rest(k)) continue;
        int kb = 1 - k;
        for (int I = 1; I < NCLS; I++) {
            if ((I - 1) % 2 == 0) continue;
            int t = I - 1, j = (t / 2) % M, kp = (t / 2) / M, hI = clsid((kp - 1 + P) % P, j, 1);
            if (!pFlipS0(dom[eid(k, k, I)][val[eid(k, k, I)]], k, 1, 0, 0)) continue;
            if (!pFlipH(dom[eid(kb, kb, I)][val[eid(kb, kb, I)]], kb, 1, 0, 0)) continue;
            if (!pFlipR0(dom[eid(k, k, hI)][val[eid(k, k, hI)]], k, 1, 0, 0)) continue;
            set<int> ents;
            int r = closing_run(k, I, ents);
            if (!EMIT) printf("closing run of %c from the snare of %c on %s: %s (%zu entries)\n", CN[kb], CN[k], clsname(I).c_str(),
                              r == 0 ? "dead" : r == 1 ? "live" : "unknown", ents.size());
            if (r == 0) {
                nDead++;
                if (EMIT && (!SYMW || k == 0)) {     // under the symmetry only the sn0_* are declared
                    fprintf(zin, "(assert (or (not sn%d_%d)", k, I);
                    for (int id : ents) fprintf(zin, " (not x%d_%d)", id, val[id]);
                    fprintf(zin, "))\n");
                }
            } else alive = true;
        }
    }
    return !alive;
}
static vector<int> parse_list(const string &s) {
    vector<int> v; size_t p = 0;
    while (p < s.size()) { size_t q = s.find(',', p); if (q == string::npos) q = s.size(); if (q > p) v.push_back(atoi(s.substr(p, q - p).c_str())); p = q + 1; }
    return v;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: octave_cegis P M [S=..] [R=..] [noH] [depth=D] [burst=B] [cap=K] [bigcap=K] [maxit=K] [cert=K] [noexact] [nogeneric] [atomic] [notheory] [nosym] [out=FILE]\n"); return 1; }
    P = atoi(argv[1]); M = atoi(argv[2]);
    if (P < 1 || P > 4 || (M != 1 && M != 2 && M != 4)) { fprintf(stderr, "P in 1..4, M in {1,2,4}\n"); return 1; }
    long long maxit = 0;
    for (int a = 3; a < argc; a++) {
        string o = argv[a];
        if (o == "atomic") ATOMIC = true;
        else if (o == "nogeneric") GENERIC = false;
        else if (o == "noexact") EXACT = false;
        else if (o == "noH") ALLOW_H = false;
        else if (o.rfind("S=", 0) == 0) SSET = parse_list(o.substr(2));
        else if (o.rfind("R=", 0) == 0) RSET = parse_list(o.substr(2));
        else if (o.rfind("depth=", 0) == 0) DEPTH = atoi(o.c_str() + 6);
        else if (o.rfind("burst=", 0) == 0) BURST = atoi(o.c_str() + 6);
        else if (o == "notheory") THEORY = false;
        else if (o == "nosym") SYMW = false;
        else if (o.rfind("cert=", 0) == 0) CERTEVERY = atoll(o.c_str() + 5);
        else if (o.rfind("cap=", 0) == 0) CAP = atoll(o.c_str() + 4);
        else if (o.rfind("bigcap=", 0) == 0) BIGCAP = atoll(o.c_str() + 7);
        else if (o.rfind("maxit=", 0) == 0) maxit = atoll(o.c_str() + 6);
        else if (o.rfind("out=", 0) == 0) OUTF = o.substr(4);
        else { fprintf(stderr, "unknown option %s\n", o.c_str()); return 1; }
    }
    NCLS = 1 + 2 * P * M;
    dom.assign(4 * NCLS, {});
    for (int c = 0; c < 2; c++) for (int g = 0; g < 2; g++) for (int cls = 0; cls < NCLS; cls++) {
        auto &d = dom[eid(c, g, cls)];
        for (int nc = 0; nc < 2; nc++) {
            if (cls == 0) { d.push_back({nc, STEP, 0}); continue; }
            for (int a : SSET) d.push_back({nc, STEP, a});
            for (int a : RSET) d.push_back({nc, REACH, a});
            if (ALLOW_H) d.push_back({nc, HALF, 0});
        }
    }
    val.assign(dom.size(), 0);
    if (getenv("LOAD")) {
        if (!load_table(getenv("LOAD"))) return 1;
        print_table(stdout);
        if (getenv("CAPL")) CAP = atoll(getenv("CAPL"));
        if (getenv("DEPTHL")) DEPTH = atoi(getenv("DEPTHL"));
        if (getenv("BURSTL")) BURST = atoi(getenv("BURSTL"));
        auto t1 = chrono::steady_clock::now();
        int r = explore();
        printf("result %d (0 survives, 1 cycle, 4 unresolved), %zu states, unres %d, %.1fs\n", r, order.size(), (int)unres,
               chrono::duration<double>(chrono::steady_clock::now() - t1).count());
        if (r == 1 && getenv("CERTL")) {
            FILE *cf = fopen(getenv("CERTL"), "a");
            fprintf(cf, "# certificate (LOAD)\n"); print_table(cf); write_cert(cf); fclose(cf);
        }
        EMIT = false;
        for (int k = 0; k < 2; k++) printf("colour %c: not (c),(d),(e) %s\n", CN[k], static_rest(k) ? "hold" : "fail");
        printf("Theorem 32(3)(b) check: %s\n", snare_check() ? "REFUTED" : "not refuted");
        printf("no_rendezvous_of_gen check (K = Q): %s\n", gen_check(true) ? "REFUTED" : "not refuted");
        endless_check(true);
        if (getenv("STATS")) {
            map<int,int> depthb, phb; int ex = 0;
            for (auto &t : order) {
                ll g = 0; for (int q = 0; q < 2; q++) for (ll v : {t.r[q].pos, t.r[q].dest}) g = std::gcd(g, llabs(v));
                int dep = 0; if (g) { ll q = g; while (q % 2 == 0 && dep < 60) { q /= 2; dep++; } }
                depthb[52 - dep]++;
                if (llabs(t.r[1].pos - t.r[0].pos) % P1 == 0) ex++;
                phb[t.r[0].ph * 5 + t.r[1].ph]++;
            }
            printf("dyadic depth below the span:"); for (auto [k, v] : depthb) printf(" %d:%d", k, v); printf("\n");
            printf("robots at a distance of K in %d of %zu states\n", ex, order.size());
            for (size_t q = order.size() > 12 ? order.size() - 12 : 0; q < order.size(); q++) {
                const State &t = order[q];
                printf("  [%zu] r0 %.9f->%.9f %c ph%d | r1 %.9f->%.9f %c ph%d\n", q,
                       (double)t.r[0].pos / U, (double)t.r[0].dest / U, CN[t.r[0].col], t.r[0].ph,
                       (double)t.r[1].pos / U, (double)t.r[1].dest / U, CN[t.r[1].col], t.r[1].ph);
            }
        }
        if (getenv("PATHL")) {   // BFS history of the deepest state
            size_t best = 0; int bd = -1;
            for (size_t q = 0; q < order.size(); q++) {
                const State &t = order[q];
                ll g = 0; for (int k = 0; k < 2; k++) for (ll v : {t.r[k].pos, t.r[k].dest}) g = std::gcd(g, llabs(v));
                int dep = 0; if (g) { ll z = g; while (z % 2 == 0 && dep < 60) { z /= 2; dep++; } }
                if (52 - dep > bd) { bd = 52 - dep; best = q; }
            }
            vector<int> ch; for (int q = best; q >= 0; q = par[q]) ch.push_back(q);
            reverse(ch.begin(), ch.end());
            for (int q : ch) {
                const State &t = order[q];
                printf("  [%d] via %s  r0 %.9f->%.9f %c%c ph%d | r1 %.9f->%.9f %c%c ph%d\n", q,
                       parEnt[q] >= 0 ? (string(1, CN[parEnt[q] / NCLS / 2]) + CN[parEnt[q] / NCLS % 2] + clsname(parEnt[q] % NCLS)).c_str() : "-",
                       (double)t.r[0].pos / U, (double)t.r[0].dest / U, CN[t.r[0].col], CN[t.r[0].ncol], t.r[0].ph,
                       (double)t.r[1].pos / U, (double)t.r[1].dest / U, CN[t.r[1].col], CN[t.r[1].ncol], t.r[1].ph);
            }
        }
        if (r == 1) {
            vector<int> w = witness(1);
            printf("entries used by the refutation:");
            for (int id : w) { int c = id / NCLS / 2, g = id / NCLS % 2, cls = id % NCLS; printf(" %c%c%s", CN[c], CN[g], clsname(cls).c_str()); }
            printf("\n");
        }
        return 0;
    }
    z3_start();
    fprintf(zin, "(set-option :produce-models true)\n");
    for (size_t id = 0; id < dom.size(); id++) {
        string ex;
        for (size_t v = 0; v < dom[id].size(); v++) { fprintf(zin, "(declare-const x%zu_%zu Bool)\n", id, v); ex += " x" + to_string(id) + "_" + to_string(v); }
        fprintf(zin, "(assert ((_ at-most 1)%s))\n(assert (or%s))\n", ex.c_str(), ex.c_str());
    }
    if (THEORY) theory_constraints();
    fflush(zin);
    auto t0 = chrono::steady_clock::now();
    long long it = 0, sumlen = 0, nunres = 0, ncyc = 0, nthm = 0;
    while (true) {
        it++;
        fprintf(zin, "(check-sat)\n"); fflush(zin);
        string r = z3_line();
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (r == "unsat") {
            printf("P=%d M=%d: NO SURVIVOR (%lld refutations: %lld cycles, %lld by Theorem 32(3)(b) (%lld dead snare classes), %lld by tameness (no_rendezvous_of_gen), %lld by endless runs, %lld unresolved; avg constraint %.1f; %.0fs)\n",
                   P, M, it - 1, ncyc, nthm, nDead, nGen, nEnd, nunres, it > 1 ? (double)sumlen / (it - 1) : 0.0, sec);
            return 0;
        }
        if (r != "sat") { fprintf(stderr, "z3 said: %s\n", r.c_str()); return 1; }
        fprintf(zin, "(get-value (");
        for (size_t id = 0; id < dom.size(); id++) for (size_t v = 0; v < dom[id].size(); v++) fprintf(zin, " x%zu_%zu", id, v);
        fprintf(zin, "))\n"); fflush(zin);
        string all; int depth = 0; bool started = false;
        while (true) {
            int ch = fgetc(zout);
            if (ch == EOF) { fprintf(stderr, "z3 closed\n"); return 1; }
            all += (char)ch;
            if (ch == '(') { depth++; started = true; }
            else if (ch == ')') { depth--; if (started && depth == 0) break; }
        }
        size_t pos = 0;
        while ((pos = all.find("(x", pos)) != string::npos) {
            int id, v; char tv[8];
            if (sscanf(all.c_str() + pos, "(x%d_%d %5s", &id, &v, tv) == 3 && tv[0] == 't') val[id] = v;
            pos += 2;
        }
        if (THEORY && snare_check()) { nthm++; continue; }
        int res = explore();
        if (res == 4 && THEORY && gen_check()) {
            // tameness (no_rendezvous_of_gen, K = Q) settles what exploration cannot; the
            // conclusion depends on the same-colour entries only
            nGen++;
            fprintf(zin, "(assert (or");
            for (int c = 0; c < 2; c++) for (int cls = 1; cls < NCLS; cls++) fprintf(zin, " (not x%d_%d)", eid(c, c, cls), val[eid(c, c, cls)]);
            fprintf(zin, "))\n");
            FILE *gf = fopen((OUTF + ".gen").c_str(), "a"); fprintf(gf, "# refuted by tameness\n"); print_table(gf); fclose(gf);
            continue;
        }
        if (res == 4 && THEORY && endless_check()) {
            nEnd++;
            fprintf(zin, "(assert (or");
            set<int> ids(elasso.begin(), elasso.end());
            for (int id : ids) fprintf(zin, " (not x%d_%d)", id, val[id]);
            fprintf(zin, "))\n");
            FILE *ef = fopen((OUTF + ".endless").c_str(), "a"); fprintf(ef, "# endless %s\n", ecert.c_str()); print_table(ef); fclose(ef);
            sumlen += ids.size();
            continue;
        }
        if (res == 4) {
            // coarser read points let the search go deeper: depth 1, then 2, then the given one
            long long oc = CAP; int od = DEPTH; CAP = BIGCAP;
            for (int dd : {1, 2, od}) { if (dd > od) continue; DEPTH = dd; res = explore(); if (res != 4) break; }
            CAP = oc; DEPTH = od;
            if (res == 4) {
                FILE *lf = fopen((OUTF + ".undecided").c_str(), "a");
                fprintf(lf, "# unresolved (%zu states, precision %d)\n", order.size(), (int)unres); print_table(lf); fclose(lf);
            }
        }
        if (res == 0) {
            printf("P=%d M=%d: SURVIVOR after %lld refutations (%zu states, %.0fs)\n", P, M, it - 1, order.size(), sec);
            print_table(stdout);
            FILE *tf = fopen(OUTF.c_str(), "w"); print_table(tf); fclose(tf);
            return 0;
        }
        if (res == 1) ncyc++; else nunres++;
        if (res == 1 && CERTEVERY > 0 && (ncyc - 1) % CERTEVERY == 0) {
            FILE *cf = fopen((OUTF + ".certs").c_str(), "a");
            fprintf(cf, "# certificate %lld\n", ncyc); print_table(cf); write_cert(cf); fclose(cf);
        }
        vector<int> w = witness(res);
        sumlen += w.size();
        if (w.empty()) { printf("P=%d M=%d: refuted whatever the table (%d, %.0fs)\n", P, M, res, sec); return 0; }
        fprintf(zin, "(assert (or");
        for (int id : w) fprintf(zin, " (not x%d_%d)", id, val[id]);
        fprintf(zin, "))\n");
        if (getenv("TRACE")) fprintf(stderr, "  it=%lld res=%d states=%zu nogood=%zu %.1fs\n", it, res, order.size(), w.size(), sec);
        if (it % 500 == 0)
            fprintf(stderr, "  it=%lld cycles %lld thm %lld gen %lld endless %lld unresolved %lld avg %.1f states %zu %.0fs\n",
                    it, ncyc, nthm, nGen, nEnd, nunres, (double)sumlen / it, order.size(), sec);
        if (maxit && it >= maxit) { printf("stopped after %lld iterations\n", it); return 0; }
    }
}
