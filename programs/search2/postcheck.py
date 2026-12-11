"""Check and summarise a CSV written by gosearch/ndgsearch.exe.

Usage: python postcheck.py GRAPHJSON CSV_OR_GLOB [--python-compare K] [--partial]
  * every 'yes' row: the witness is re-verified with ndg.verify_drawing (generic edge-pair
    crossing test, exact integers) against that row's grid, and the edge list must equal the
    graph's edge list in GRAPHJSON;
  * every graph must have exactly one row per grid (with --partial: only graphs that appear);
  * --python-compare K: re-decide the first K graphs (by index) with the Python reference
    ndg.decide on every grid that was searched (not inherited) and require identical verdict
    and identical node count;
  * prints, per grid, counts of yes / no / unknown, and the graphs with 'no' on all
    2n+2 grids (n x (n+2) and (n+1) x (n+1); (n+2) x n is the transpose of n x (n+2)).
"""
import collections
import csv
import glob
import json
import sys

from ndg import decide, verify_drawing


def main():
    gpath, cpath = sys.argv[1], sys.argv[2]
    K = int(sys.argv[sys.argv.index("--python-compare") + 1]) if "--python-compare" in sys.argv else 0
    gs = {g["id"]: g for g in json.load(open(gpath))}
    order = {gid: i for i, gid in enumerate(gs)}
    rows = [r for path in sorted(glob.glob(cpath)) for r in csv.DictReader(open(path))]
    per = collections.defaultdict(dict)
    bad = 0
    for r in rows:
        g = gs[r["id"]]
        W, H = map(int, r["grid"].split("x"))
        es = " ".join("%d-%d" % tuple(e) for e in g["edges"])
        if es != r["edges"]:
            print("EDGE MISMATCH", r["id"])
            bad += 1
        if r["grid"] in per[r["id"]]:
            print("DUPLICATE", r["id"], r["grid"])
            bad += 1
        per[r["id"]][r["grid"]] = r
        if r["verdict"] == "yes":
            coords = [tuple(map(int, p.split(":"))) for p in r["witness"].split()]
            ok, why = verify_drawing(g["n"], g["edges"], coords, W, H)
            if not ok:
                print("INVALID WITNESS", r["id"], r["grid"], why)
                bad += 1
    grids = sorted({r["grid"] for r in rows})
    ids = per if "--partial" in sys.argv else gs
    missing = [gid for gid in ids if set(per[gid]) != set(grids)]
    if missing:
        print("MISSING ROWS for", len(missing), "graphs, e.g.", missing[:5])
        bad += 1
    print("graphs %d, rows %d, grids %s" % (len(per), len(rows), grids))
    for gr in grids:
        c = collections.Counter(per[gid][gr]["verdict"] for gid in per if gr in per[gid])
        print("  %s: yes %d, no %d, unknown %d" % (gr, c["yes"], c["no"], c["unknown"]))
    n = next(iter(gs.values()))["n"]
    big = ["%dx%d" % (n, n + 2), "%dx%d" % (n + 1, n + 1)]
    if all(b in grids for b in big):
        allno = [gid for gid in per if all(per[gid][b]["verdict"] == "no" for b in big)]
        unk = [gid for gid in per if any(per[gid][b]["verdict"] == "unknown" for b in big)
               and not any(per[gid][b]["verdict"] == "yes" for b in big)]
        print("  no drawing on both %s: %d %s" % (" and ".join(big), len(allno), allno[:20]))
        print("  undecided for 2n+2: %d %s" % (len(unk), unk[:20]))
        for gid in allno:
            print("    ", gid, per[gid][big[0]]["edges"])
    if K:
        mism = 0
        checked = 0
        for gid in sorted(per, key=lambda x: order[x])[:K]:
            for gr in grids:
                r = per[gid][gr]
                if r["method"] != "search":
                    continue
                W, H = map(int, gr.split("x"))
                v, c, nodes = decide(gs[gid], W, H, 10 ** 12)
                checked += 1
                if v != r["verdict"] or nodes != int(r["nodes"]):
                    mism += 1
                    print("PY/GO MISMATCH", gid, gr, v, nodes, r["verdict"], r["nodes"])
        print("python compare: %d searched rows re-decided, %d mismatches" % (checked, mism))
        bad += mism
    print("POSTCHECK OK" if not bad else "POSTCHECK FOUND %d PROBLEMS" % bad)


if __name__ == "__main__":
    main()
