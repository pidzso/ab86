// Fast port of the face-rooted containment search in ndg.py (same algorithm, same branching
// order, so node counts must agree with the Python reference). Standard library only.
//
// Build:  go build -o ndgsearch.exe .
// Run:    ndgsearch.exe -graphs stacked_11.json -grids 11x12,11x13,12x12 -workers 4 -out out.csv
//
// For each graph and each grid in -grids order: if an earlier grid in the list produced a
// witness whose coordinates fit in this grid, the verdict is inherited (the same point set is a
// drawing on the larger grid); otherwise the exhaustive search runs. Every witness is re-checked
// afterwards in Python by ndg.verify_drawing (postcheck.py).
package main

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

type Graph struct {
	N        int      `json:"n"`
	Edges    [][2]int `json:"edges"`
	FaceReps [][3]int `json:"face_reps"`
	ID       string   `json:"id"`
}

type Node struct {
	a, b, c int
	top     int
	size    int
	kids    []*Node
}

func popc(x uint32) int { return bits.OnesCount32(x) }

func orient(ax, ay, bx, by, cx, cy int) int {
	return (bx-ax)*(cy-ay) - (by-ay)*(cx-ax)
}

// ---------------------------------------------------------------- stacking tree
func decompose(adj []map[int]bool, a, b, c int, S map[int]bool) *Node {
	if len(S) == 0 {
		return nil
	}
	top := -1
	cnt := 0
	for v := range S {
		if adj[v][a] && adj[v][b] && adj[v][c] {
			top = v
			cnt++
		}
	}
	if cnt != 1 {
		panic("not a stacked triangulation w.r.t. this face")
	}
	keys := [3][3]int{{a, b, top}, {b, c, top}, {c, a, top}}
	groups := [3]map[int]bool{{}, {}, {}}
	seen := map[int]bool{}
	for s := range S {
		if s == top || seen[s] {
			continue
		}
		comp := map[int]bool{s: true}
		stack := []int{s}
		for len(stack) > 0 {
			x := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			for y := range adj[x] {
				if S[y] && y != top && !comp[y] {
					comp[y] = true
					stack = append(stack, y)
				}
			}
		}
		nb := map[int]bool{}
		for x := range comp {
			seen[x] = true
			for _, w := range []int{a, b, c, top} {
				if adj[x][w] {
					nb[w] = true
				}
			}
		}
		found := -1
		for i, k := range keys {
			if len(nb) == 3 && nb[k[0]] && nb[k[1]] && nb[k[2]] {
				found = i
			}
		}
		if found < 0 || len(groups[found]) > 0 {
			panic("bad decomposition")
		}
		groups[found] = comp
	}
	nd := &Node{a: a, b: b, c: c, top: top, size: len(S)}
	for i, k := range keys {
		if kid := decompose(adj, k[0], k[1], k[2], groups[i]); kid != nil {
			nd.kids = append(nd.kids, kid)
		}
	}
	return nd
}

// ---------------------------------------------------------------- grid
type Tri struct {
	rows     [32]uint32
	ylo, yhi int
	cx3, cy3 int
}

type Grid struct {
	W, H, n int
	triples [][3]int
}

func interiorCompute(W int, p1, p2, p3 int) *Tri {
	ax, ay := p1%W, p1/W
	bx, by := p2%W, p2/W
	cx, cy := p3%W, p3/W
	t := &Tri{ylo: 1 << 20, yhi: -1, cx3: ax + bx + cx, cy3: ay + by + cy}
	s := orient(ax, ay, bx, by, cx, cy)
	if s == 0 {
		return t
	}
	sg := 1
	if s < 0 {
		sg = -1
	}
	minx, maxx := min(ax, bx, cx), max(ax, bx, cx)
	miny, maxy := min(ay, by, cy), max(ay, by, cy)
	for y := miny + 1; y < maxy; y++ {
		for x := minx + 1; x < maxx; x++ {
			if sg*orient(ax, ay, bx, by, x, y) > 0 && sg*orient(bx, by, cx, cy, x, y) > 0 &&
				sg*orient(cx, cy, ax, ay, x, y) > 0 {
				t.rows[y] |= 1 << uint(x)
				if y < t.ylo {
					t.ylo = y
				}
				if y > t.yhi {
					t.yhi = y
				}
			}
		}
	}
	return t
}

type pt struct{ x, y int }

func lessTriple(a, b [3]pt) bool {
	for i := 0; i < 3; i++ {
		if a[i].x != b[i].x {
			return a[i].x < b[i].x
		}
		if a[i].y != b[i].y {
			return a[i].y < b[i].y
		}
	}
	return false
}

func sortPts(t [3]pt) [3]pt {
	s := t[:]
	sort.Slice(s, func(i, j int) bool {
		if s[i].x != s[j].x {
			return s[i].x < s[j].x
		}
		return s[i].y < s[j].y
	})
	var r [3]pt
	copy(r[:], s)
	return r
}

func newGrid(W, H, n int) *Grid {
	g := &Grid{W: W, H: H, n: n}
	sx, sy := W-n, H-n
	syms := []func(x, y int) pt{
		func(x, y int) pt { return pt{x, y} },
		func(x, y int) pt { return pt{W - 1 - x, y} },
		func(x, y int) pt { return pt{x, H - 1 - y} },
		func(x, y int) pt { return pt{W - 1 - x, H - 1 - y} },
	}
	if W == H {
		syms = append(syms,
			func(x, y int) pt { return pt{y, x} },
			func(x, y int) pt { return pt{H - 1 - y, x} },
			func(x, y int) pt { return pt{y, W - 1 - x} },
			func(x, y int) pt { return pt{H - 1 - y, W - 1 - x} })
	}
	var pts []pt
	for y := 0; y < H; y++ {
		for x := 0; x < W; x++ {
			pts = append(pts, pt{x, y})
		}
	}
	var out [][3]pt
	P := len(pts)
	for i := 0; i < P; i++ {
		for j := i + 1; j < P; j++ {
			for k := j + 1; k < P; k++ {
				t := [3]pt{pts[i], pts[j], pts[k]}
				if t[0].x == t[1].x || t[0].x == t[2].x || t[1].x == t[2].x ||
					t[0].y == t[1].y || t[0].y == t[2].y || t[1].y == t[2].y {
					continue
				}
				mnx, mxx := min(t[0].x, t[1].x, t[2].x), max(t[0].x, t[1].x, t[2].x)
				mny, mxy := min(t[0].y, t[1].y, t[2].y), max(t[0].y, t[1].y, t[2].y)
				if mnx+(W-1-mxx) > sx || mny+(H-1-mxy) > sy {
					continue
				}
				if orient(t[0].x, t[0].y, t[1].x, t[1].y, t[2].x, t[2].y) == 0 {
					continue
				}
				st := sortPts(t)
				canon := true
				for _, f := range syms {
					im := sortPts([3]pt{f(t[0].x, t[0].y), f(t[1].x, t[1].y), f(t[2].x, t[2].y)})
					if lessTriple(im, st) {
						canon = false
						break
					}
				}
				if canon {
					out = append(out, st)
				}
			}
		}
	}
	area := func(t [3]pt) int {
		a := orient(t[0].x, t[0].y, t[1].x, t[1].y, t[2].x, t[2].y)
		if a < 0 {
			a = -a
		}
		return a
	}
	sort.SliceStable(out, func(i, j int) bool { return area(out[i]) > area(out[j]) })
	full := uint32(1)<<uint(W) - 1
	fullR := uint32(1)<<uint(H) - 1
	for _, st := range out {
		var t [3]int
		freeC, freeR := full, fullR
		for i := 0; i < 3; i++ {
			t[i] = st[i].y*W + st[i].x
			freeC &^= 1 << uint(st[i].x)
			freeR &^= 1 << uint(st[i].y)
		}
		tr := interiorCompute(W, t[0], t[1], t[2])
		var cp, rp uint32
		for y := 0; y < H; y++ {
			if freeR>>uint(y)&1 == 1 {
				if m := tr.rows[y] & freeC; m != 0 {
					cp |= m
					rp |= 1 << uint(y)
				}
			}
		}
		if popc(cp) >= n-3 && popc(rp) >= n-3 {
			g.triples = append(g.triples, t)
		}
	}
	return g
}

// ---------------------------------------------------------------- search
type Searcher struct {
	g     *Grid
	n     int
	pos   []int
	nodes int64
	limit int64
	over  bool
	cache map[uint64]*Tri
}

func (s *Searcher) interior(p1, p2, p3 int) *Tri {
	if p1 > p2 {
		p1, p2 = p2, p1
	}
	if p2 > p3 {
		p2, p3 = p3, p2
	}
	if p1 > p2 {
		p1, p2 = p2, p1
	}
	key := uint64(p1)<<20 | uint64(p2)<<10 | uint64(p3) // 10-bit fields: grids with up to 1024 points
	if t, ok := s.cache[key]; ok {
		return t
	}
	t := interiorCompute(s.g.W, p1, p2, p3)
	if len(s.cache) > 2000000 {
		s.cache = map[uint64]*Tri{}
	}
	s.cache[key] = t
	return t
}

type cand struct{ sc, p int }

func (s *Searcher) rec(pending []*Node, freeC, freeR uint32, remaining int) bool {
	s.nodes++
	if s.nodes > s.limit {
		s.over = true
		return false
	}
	if len(pending) == 0 {
		return true
	}
	W := s.g.W
	pos := s.pos
	var best *Node
	var bestTri *Tri
	bestcnt := 1 << 30
	var ucols, urows uint32
	var pc, pr [64]uint32
	var pk [64]int
	L := 0
	for _, nd := range pending {
		tr := s.interior(pos[nd.a], pos[nd.b], pos[nd.c])
		var cp, rp uint32
		cnt := 0
		for y := tr.ylo; y <= tr.yhi; y++ {
			if freeR>>uint(y)&1 == 1 {
				if m := tr.rows[y] & freeC; m != 0 {
					cp |= m
					rp |= 1 << uint(y)
					cnt += popc(m)
				}
			}
		}
		if cnt == 0 {
			return false
		}
		k := nd.size
		if popc(cp) < k || popc(rp) < k {
			return false
		}
		pc[L], pr[L], pk[L] = cp, rp, k
		L++
		ucols |= cp
		urows |= rp
		if cnt < bestcnt || (cnt == bestcnt && k > best.size) {
			best, bestcnt, bestTri = nd, cnt, tr
		}
	}
	if popc(ucols) < remaining || popc(urows) < remaining {
		return false
	}
	if L > 2 {
		for i := 0; i < L; i++ {
			for j := i + 1; j < L; j++ {
				if popc(pc[i]|pc[j]) < pk[i]+pk[j] || popc(pr[i]|pr[j]) < pk[i]+pk[j] {
					return false
				}
			}
		}
	}
	cl := make([]cand, 0, bestcnt)
	for y := bestTri.ylo; y <= bestTri.yhi; y++ {
		if freeR>>uint(y)&1 == 1 {
			m := bestTri.rows[y] & freeC
			for m != 0 {
				x := bits.TrailingZeros32(m)
				m &= m - 1
				dx := 3*x - bestTri.cx3
				dy := 3*y - bestTri.cy3
				cl = append(cl, cand{dx*dx + dy*dy, y*W + x})
			}
		}
	}
	sort.Slice(cl, func(i, j int) bool {
		if cl[i].sc != cl[j].sc {
			return cl[i].sc < cl[j].sc
		}
		return cl[i].p < cl[j].p
	})
	rest := make([]*Node, 0, len(pending)-1+len(best.kids))
	for _, nd := range pending {
		if nd != best {
			rest = append(rest, nd)
		}
	}
	rest = append(rest, best.kids...)
	for _, c := range cl {
		x, y := c.p%W, c.p/W
		pos[best.top] = c.p
		if s.rec(rest, freeC&^(1<<uint(x)), freeR&^(1<<uint(y)), remaining-1) {
			return true
		}
		if s.over {
			return false
		}
	}
	pos[best.top] = -1
	return false
}

var perms = [6][3]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}

// decide returns verdict ("yes"/"no"/"unknown"), coordinates, node count.
func decide(gr *Graph, G *Grid, limit int64, cache map[uint64]*Tri) (string, []int, int64) {
	n := gr.N
	adj := make([]map[int]bool, n)
	for i := range adj {
		adj[i] = map[int]bool{}
	}
	for _, e := range gr.Edges {
		adj[e[0]][e[1]] = true
		adj[e[1]][e[0]] = true
	}
	s := &Searcher{g: G, n: n, pos: make([]int, n), limit: limit, cache: cache}
	full := uint32(1)<<uint(G.W) - 1
	fullR := uint32(1)<<uint(G.H) - 1
	for _, f := range gr.FaceReps {
		S := map[int]bool{}
		for v := 0; v < n; v++ {
			if v != f[0] && v != f[1] && v != f[2] {
				S[v] = true
			}
		}
		root := decompose(adj, f[0], f[1], f[2], S)
		var pend0 []*Node
		if root != nil {
			pend0 = []*Node{root}
		}
		for _, t := range G.triples {
			for _, pm := range perms {
				for i := range s.pos {
					s.pos[i] = -1
				}
				freeC, freeR := full, fullR
				for i := 0; i < 3; i++ {
					p := t[pm[i]]
					s.pos[f[i]] = p
					freeC &^= 1 << uint(p%G.W)
					freeR &^= 1 << uint(p/G.W)
				}
				if s.rec(pend0, freeC, freeR, n-3) {
					out := make([]int, n)
					copy(out, s.pos)
					return "yes", out, s.nodes
				}
				if s.over {
					return "unknown", nil, s.nodes
				}
			}
		}
	}
	return "no", nil, s.nodes
}

// ---------------------------------------------------------------- driver
type job struct {
	idx int
	g   *Graph
}

func main() {
	graphs := flag.String("graphs", "", "graph JSON file (from gen.py)")
	grids := flag.String("grids", "", "comma-separated WxH list, e.g. 11x12,11x13,12x12")
	limit := flag.Int64("limit", 1<<62, "node limit per (graph, grid)")
	workers := flag.Int("workers", 4, "parallel workers")
	outp := flag.String("out", "", "output CSV")
	first := flag.Int("first", 0, "first graph index")
	count := flag.Int("count", -1, "number of graphs (-1 = all)")
	flag.Parse()

	raw, err := os.ReadFile(*graphs)
	if err != nil {
		panic(err)
	}
	var gs []Graph
	if err := json.Unmarshal(raw, &gs); err != nil {
		panic(err)
	}
	end := len(gs)
	if *count >= 0 && *first+*count < end {
		end = *first + *count
	}
	gs = gs[*first:end]
	type wh struct{ W, H int }
	var gridList []wh
	for _, s := range strings.Split(*grids, ",") {
		p := strings.Split(s, "x")
		W, _ := strconv.Atoi(p[0])
		H, _ := strconv.Atoi(p[1])
		gridList = append(gridList, wh{W, H})
	}
	n := gs[0].N
	G := make([]*Grid, len(gridList))
	for i, q := range gridList {
		G[i] = newGrid(q.W, q.H, n)
		fmt.Fprintf(os.Stderr, "grid %dx%d n=%d: %d outer triples\n", q.W, q.H, n, len(G[i].triples))
	}
	f, err := os.Create(*outp)
	if err != nil {
		panic(err)
	}
	w := bufio.NewWriter(f)
	fmt.Fprintln(w, "id,n,edges,grid,verdict,method,nodes,seconds,witness")
	var mu sync.Mutex
	jobs := make(chan job)
	var wg sync.WaitGroup
	t0 := time.Now()
	done := 0
	for k := 0; k < *workers; k++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			cache := make([]map[uint64]*Tri, len(G))
			for i := range cache {
				cache[i] = map[uint64]*Tri{}
			}
			for jb := range jobs {
				g := jb.g
				var es []string
				for _, e := range g.Edges {
					es = append(es, fmt.Sprintf("%d-%d", e[0], e[1]))
				}
				edges := strings.Join(es, " ")
				var lines []string
				var wit [][]int
				var witGrid []int
				for gi, q := range gridList {
					verdict, method := "", "search"
					var coords []int
					var nodes int64
					st := time.Now()
					for k, c := range wit {
						fits := true
						for _, p := range c {
							W0 := gridList[witGrid[k]].W
							if p%W0 >= q.W || p/W0 >= q.H {
								fits = false
							}
						}
						if fits {
							verdict = "yes"
							method = fmt.Sprintf("inherited:%dx%d", gridList[witGrid[k]].W, gridList[witGrid[k]].H)
							coords = make([]int, len(c))
							W0 := gridList[witGrid[k]].W
							for i, p := range c {
								coords[i] = (p/W0)*q.W + p%W0
							}
							break
						}
					}
					if verdict == "" {
						if len(cache[gi]) > 2000000 {
							cache[gi] = map[uint64]*Tri{}
						}
						verdict, coords, nodes = decide(g, G[gi], *limit, cache[gi])
						if verdict == "yes" {
							wit = append(wit, coords)
							witGrid = append(witGrid, gi)
						}
					}
					ws := ""
					if coords != nil {
						var ps []string
						for _, p := range coords {
							ps = append(ps, fmt.Sprintf("%d:%d", p%q.W, p/q.W))
						}
						ws = strings.Join(ps, " ")
					}
					lines = append(lines, fmt.Sprintf("%s,%d,%s,%dx%d,%s,%s,%d,%.3f,%s", g.ID, g.N, edges,
						q.W, q.H, verdict, method, nodes, time.Since(st).Seconds(), ws))
				}
				mu.Lock()
				for _, l := range lines {
					fmt.Fprintln(w, l)
				}
				done++
				if done%200 == 0 {
					w.Flush()
					fmt.Fprintf(os.Stderr, "%d/%d graphs, %.0fs\n", done, len(gs), time.Since(t0).Seconds())
				}
				mu.Unlock()
			}
		}()
	}
	for i := range gs {
		jobs <- job{i, &gs[i]}
	}
	close(jobs)
	wg.Wait()
	w.Flush()
	f.Close()
	fmt.Fprintf(os.Stderr, "done %d graphs in %.1fs\n", len(gs), time.Since(t0).Seconds())
}
