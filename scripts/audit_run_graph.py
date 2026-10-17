import sys
sys.path.insert(0, '/private/tmp/claude-501/-Users-tixeuil-src-spin-synth-light/6ce11ddb-b335-4346-9a7c-3e6bcbd7ebc4/scratchpad/fn')
from graph_indep import rebuild_full, fair_gatherfree_scc
n = int(sys.argv[1])
for line in sys.stdin:
    code = line.split()[-1].strip()
    if not code: continue
    ns, adj = rebuild_full(code, n)
    if ns is None:
        print("TRUNCATED", code); continue
    print(("LIVELOCK" if fair_gatherfree_scc(adj) else "NO-FAIR-SCC"), ns, code)
