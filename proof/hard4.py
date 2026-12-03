import blind_schedule, cycle_search as C, async_search as A
res = blind_schedule.residue()
MV={0:'S',1:'H',2:'O'}; f=lambda t:f"{MV[t[1]]}{t[0]}"
HARD=[1,11,20,25]
for idx in HARD:
    Dd=res[idx]
    D={True:[[(0,A.S),(0,A.S)],[(1,A.S),(1,A.S)]], False:Dd}
    print(f"row {idx}: {f(Dd[0][0])} {f(Dd[0][1])} {f(Dd[1][0])} {f(Dd[1][1])}")
    for c1,c2 in [(0,0),(0,1),(1,0),(1,1)]:
        cyc,st = C.find_cycle(D,c1,c2,limit=60000)
        print(f"   start ({c1},{c2}): {st}" + (f", period {len(cyc)}: {cyc}" if cyc else ""))
        if cyc: break
