import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from audit_graph_indep import rebuild_full, fair_gatherfree_scc
n = int(sys.argv[1])
for line in sys.stdin:
    code = line.split()[-1].strip()
    if not code: continue
    ns, adj = rebuild_full(code, n)
    if ns is None:
        print("TRUNCATED", code); continue
    print(("LIVELOCK" if fair_gatherfree_scc(adj) else "NO-FAIR-SCC"), ns, code)
