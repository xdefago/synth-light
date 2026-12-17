"""Search the adversary's choices in the total-blindness schedule."""
import itertools
import blind_schedule as blind, two_colour_lemmas as lemmas
S,H,O = 0,1,2
DELTA = 1.0

def mv(p,t,frac):
    if abs(t-p) <= DELTA: return t                      # forced to arrive
    step = DELTA + frac*(abs(t-p)-DELTA)                # anywhere in [delta, full]
    return p + step*(1 if t>p else -1)

def tgt(k,me,ot): return me if k==S else ((me+ot)/2.0 if k==H else ot)

def flips(D,c): return [x for x in (0,1) if D[c][x][0] == 1-c]

def run(D, c1, c2, pol, fr1, fr2, rounds=300, a=0.0, b=13.7):
    """pol[c] = observation to show a robot of colour c (must be in flips(c))"""
    act = lambda c: D[c][pol[c]]
    n1,m1 = act(c1); t1 = tgt(m1,a,b)
    for _ in range(rounds):
        n2,m2 = act(c2); t2 = tgt(m2,b,a)               # R2 Look (start of round)
        c1 = n1; a = mv(a,t1,fr1)                       # R1 finishes write, moves
        if abs(a-b) < 1e-9: return False
        n1,m1 = act(c1); t1 = tgt(m1,a,b)               # R1 Look
        c2 = n2; b = mv(b,t2,fr2)                       # R2 finishes write, moves
        if abs(a-b) < 1e-9: return False
    return True                                          # survived: no gathering

res = blind.residue()
MV={0:'S',1:'H',2:'O'}; f=lambda t:f"{MV[t[1]]}{t[0]}"
survive = 0
print(f"{len(res)} residual rule sets\n")
print("      (0,0) (0,1) (1,0) (1,1)   adversary policy found?")
for i,D in enumerate(res):
    F0, F1 = flips(D,0), flips(D,1)
    ok = None
    for p0 in F0:
        for p1 in F1:
            for c1,c2 in [(0,0),(0,1),(1,0),(1,1)]:
                for fr1 in (0.0,0.3,0.5,1.0):
                    for fr2 in (0.0,0.37,0.5,1.0):
                        if run(D,c1,c2,{0:p0,1:p1},fr1,fr2):
                            ok = (p0,p1,c1,c2,fr1,fr2); break
                    if ok: break
                if ok: break
            if ok: break
        if ok: break
    if ok: survive += 1
    print(f"{i:3d}   {f(D[0][0]):4s}  {f(D[0][1]):4s}  {f(D[1][0]):4s}  {f(D[1][1]):4s}   "
          + (f"YES  show({ok[0]},{ok[1]}) start({ok[2]},{ok[3]}) frac({ok[4]},{ok[5]})" if ok else "no"))
print(f"\nblind schedule defeats {survive} of {len(res)}")
