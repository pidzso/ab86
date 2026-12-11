"""Decide (graph, fixed outer face, grid) with the search programs of ../search1 and ../search2.

  run_plane.py s1    GRAPHS.json GRIDS OUT.csv [--nosym] [--free] [--ids A,B]
      ../search1/gridsearch.py (imported unchanged). Plane mode: Searcher.run is called with
      the single fixed face instead of gridsearch.search's face_orbit_reps(T) list; with --nosym
      also the mirror rotation system, both again with that face only, and no translation or
      rotation normalisation. --free: the unmodified gridsearch.search (all face orbits), for
      the planar question.
  run_plane.py s2py  GRAPHS.json GRIDS OUT.csv      ../search2/ndg.py decide (Python reference;
      face_reps in the JSON = the fixed face). The Go port ../search2/gosearch is run directly
      on the same JSON files; convert its CSV with gocsv.
  run_plane.py gocsv GRAPHS.json GO.csv OUT.csv      convert a gosearch CSV to this layout
  run_plane.py check GRAPHS.json CSV [CSV ...]       re-check every witness with two checkers
      (search-1 is_drawing, search-2 verify_drawing) and test that the outer face is the fixed
      one (all other vertices strictly inside its triangle).
GRIDS: comma-separated WxH. A grid is skipped for a graph once a drawing was found on a grid it
contains (inheritance, recorded as such). Output CSV columns as in results.csv.
"""
import csv
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "search1"))
sys.path.insert(0, os.path.join(HERE, "..", "search2"))
FIELDS = ["program", "id", "n", "outer", "grid", "verdict", "how", "nodes", "seconds", "witness"]


def load(path, ids=None):
    gs = json.load(open(path))
    if ids:
        gs = [g for g in gs if g["id"] in ids]
    for g in gs:
        g["edges"] = [tuple(e) for e in g["edges"]]
    return gs


def grids_of(s):
    return [tuple(int(t) for t in x.split("x")) for x in s.split(",")]


_GRID1 = {}


def decide_s1(g, W, H, nosym=False, free=False):
    import gridsearch as gs
    n = g["n"]
    T = gs.tri_from_edges(n, g["edges"])
    if (W, H) not in _GRID1:
        _GRID1[W, H] = gs.Grid(W, H)
    grid = _GRID1[W, H]
    if free:
        code, orders = gs.canon(T)
        pts, nodes, _ = gs.search(T, orders, W, H, grid=grid, sym=not nosym)
        return ("yes" if pts else "no"), pts, nodes
    face = set(g["face_reps"][0])
    F = [f for f in T.faces if set(f) == face][0]
    pl = grid.outer_placements(n, not nosym)
    st = gs.Searcher(T, grid).run([F], pl)
    nodes = st["nodes"]
    if st["found"] is None and nosym:
        Tm = T.mirror()
        Fm = [f for f in Tm.faces if set(f) == face][0]
        st2 = gs.Searcher(Tm, grid).run([Fm], pl)
        nodes += st2["nodes"]
        st["found"] = st2["found"]
    pts = st["found"]
    return ("yes" if pts else "no"), pts, nodes


def decide_s2py(g, W, H):
    import ndg
    verdict, coords, nodes = ndg.decide(g, W, H, 10 ** 15)
    return verdict, coords, nodes


def outer_ok(pts, face):
    A, B, C = (pts[v] for v in face)
    o = lambda p, q, r: (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])
    s = o(A, B, C)
    if s == 0:
        return False
    sg = 1 if s > 0 else -1
    return all(sg * o(A, B, p) > 0 and sg * o(B, C, p) > 0 and sg * o(C, A, p) > 0
               for v, p in enumerate(pts) if v not in face)


def cmd_decide(prog, path, grids, out, opts):
    ids = None
    if "--ids" in opts:
        ids = set(opts[opts.index("--ids") + 1].split(","))
    nosym, free = "--nosym" in opts, "--free" in opts
    name = {"s1": "search1", "s2py": "search2-py"}[prog]
    if prog == "s1":
        name += ("-nosym" if nosym else "") + ("-free" if free else "")
    new = not os.path.exists(out)
    fh = open(out, "a", newline="")
    w = csv.writer(fh)
    if new:
        w.writerow(FIELDS)
    for g in load(path, ids):
        wit = []
        for (W, H) in grids:
            t = time.time()
            inh = [(w0, h0, p) for (w0, h0, p) in wit if all(x < W and y < H for x, y in p)]
            if inh:
                verdict, pts, nodes, how = "yes", inh[0][2], 0, "inherited:%dx%d" % inh[0][:2]
            else:
                if prog == "s1":
                    verdict, pts, nodes = decide_s1(g, W, H, nosym, free)
                else:
                    verdict, pts, nodes = decide_s2py(g, W, H)
                how = "search"
                if pts:
                    pts = [tuple(p) for p in pts]
                    wit.append((W, H, pts))
            outer = "free" if free else "-".join(map(str, g["face_reps"][0]))
            row = [name, g["id"], g["n"], outer, "%dx%d" % (W, H), verdict, how, nodes,
                   "%.2f" % (time.time() - t), " ".join("%d:%d" % p for p in pts) if pts else ""]
            w.writerow(row)
            fh.flush()
            print(",".join(map(str, row)), flush=True)
    fh.close()


def cmd_check(path, csvs):
    import gridsearch as gs
    import ndg
    graphs = {g["id"]: g for g in load(path)}
    bad = total = 0
    for c in csvs:
        for r in csv.DictReader(open(c)):
            if r["verdict"] != "yes" or r["id"] not in graphs:
                continue
            g = graphs[r["id"]]
            W, H = (int(t) for t in r["grid"].split("x"))
            pts = [tuple(int(t) for t in p.split(":")) for p in r["witness"].split()]
            ok1 = gs.is_drawing(pts, g["edges"], W, H)[0]
            ok2 = ndg.verify_drawing(g["n"], g["edges"], pts, W, H)[0]
            outer = r.get("outer", "")
            ok4 = True if outer in ("", "free") else outer_ok(pts, [int(v) for v in outer.split("-")])
            total += 1
            if not (ok1 and ok2 and ok4):
                bad += 1
                print("BAD", c, r["program"], r["id"], r["grid"], ok1, ok2, ok4)
    print("checked %d witnesses, %d bad" % (total, bad))
    return 0 if bad == 0 and total > 0 else 1


def cmd_gocsv(path, gocsv, out, label="search2-go"):
    """Convert a search2/gosearch CSV into the results.csv layout (appends to OUT)."""
    graphs = {g["id"]: g for g in load(path)}
    new = not os.path.exists(out)
    with open(out, "a", newline="") as fh:
        w = csv.writer(fh)
        if new:
            w.writerow(FIELDS)
        for r in csv.DictReader(open(gocsv)):
            g = graphs[r["id"]]
            reps = g["face_reps"]
            outer = "-".join(map(str, reps[0])) if len(reps) == 1 else "free"
            w.writerow([label, r["id"], r["n"], outer, r["grid"], r["verdict"], r["method"],
                        r["nodes"], r["seconds"], r["witness"]])


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "gocsv":
        cmd_gocsv(*a[1:])
        sys.exit(0)
    if a[0] == "check":
        sys.exit(cmd_check(a[1], a[2:]))
    cmd_decide(a[0], a[1], grids_of(a[2]), a[3], a[4:])
