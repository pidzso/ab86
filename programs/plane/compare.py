"""Compare verdicts per (graph id, outer face, grid) across programs in results.csv; report any
disagreement, and node-count equality of search2-go and search2-py where both ran.
Usage: python compare.py results.csv   (exit status 0 iff no verdict disagreement)"""
import csv
import sys
from collections import defaultdict

rows = list(csv.DictReader(open(sys.argv[1])))
by = defaultdict(dict)
for r in rows:
    by[r["id"], r["outer"], r["grid"]][r["program"]] = r
dis = 0
nodes_eq = nodes_ne = 0
for k, d in sorted(by.items()):
    vs = {p: r["verdict"] for p, r in d.items()}
    if len(set(vs.values())) > 1:
        dis += 1
        print("DISAGREE", k, vs)
    if "search2-go" in d and "search2-py" in d and d["search2-go"]["how"] == "search" == d["search2-py"]["how"]:
        if d["search2-go"]["nodes"] == d["search2-py"]["nodes"]:
            nodes_eq += 1
        else:
            nodes_ne += 1
            print("NODES DIFFER", k, d["search2-go"]["nodes"], d["search2-py"]["nodes"])
multi = sum(1 for d in by.values() if len(d) > 1)
print("%d (graph, outer, grid) keys, %d decided by 2+ programs, %d disagreements; "
      "go/py node counts equal on %d, differ on %d" % (len(by), multi, dis, nodes_eq, nodes_ne))
sys.exit(1 if dis else 0)
