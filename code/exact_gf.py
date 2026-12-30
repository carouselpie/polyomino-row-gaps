"""Exact generating functions L_k, computed from Propositions A and B of gap-theorems.md.

No series fitting and no guessing: every segment automaton is acyclic apart from self-loops,
so its generating function is an exact finite sum, carried here over Z[x] with denominator
prod (1 - x^m)^e_m.  Row lengths are tracked with u = 1 + eps, v = 1 + del, eps^2 = del^2 = 0.

usage:  python exact_gf.py test      automaton against direct enumeration
        python exact_gf.py K         exact L_K
Needs python-flint.
"""
import sys, time, itertools
from multiprocessing import Pool
from flint import fmpz_poly
X = fmpz_poly([0, 1]); ONE = fmpz_poly([1]); ZERO = fmpz_poly([0])
D = fmpz_poly([1, -5, 7, -4])

# ---------- the automaton, exactly as defined in Proposition A ----------
def step(b, p, blk, B):
    """b: bars per row; p: phases; blk: block label of each open row (-1 if not open);
    B: nonempty set of rows filled in the next column.  None if the move is forbidden."""
    R = len(b); q = []
    for r in range(R):
        inside = p[r] % 2 == 1
        if (r in B) == inside: q.append(p[r])
        elif inside: q.append(p[r] + 1)
        elif p[r] == 2 * b[r]: return None
        else: q.append(p[r] + 1)
    if {v for v in blk if v >= 0} - {blk[r] for r in B if blk[r] >= 0}: return None
    lab = {r: blk[r] if blk[r] >= 0 else R + r for r in B}
    for r in range(R - 1):
        if r in B and r + 1 in B and lab[r] != lab[r + 1]:
            old, new = lab[r + 1], lab[r]
            for t in lab:
                if lab[t] == old: lab[t] = new
    m = {}
    return tuple(q), tuple(m.setdefault(lab[r], len(m)) if r in B else -1 for r in range(R))

def accepting(b, s):
    return all(s[0][r] >= 2 * b[r] - 1 for r in range(len(b))) and len(set(s[1]) - {-1}) == 1

def start(b): return (0,) * len(b), (-1,) * len(b)
def subsets(R): return [frozenset(c) for n in range(1, R + 1) for c in itertools.combinations(range(R), n)]

# ---------- fractions num / prod (1 - x^m)^e[m] ----------
_pw = {}
def cyc(m, e):
    if (m, e) not in _pw: _pw[m, e] = ONE if e == 0 else cyc(m, e - 1) * (ONE - X ** m)
    return _pw[m, e]
def lift(f, e):
    n = f[0]
    for m, (have, want) in enumerate(zip(f[1], e), 1):
        if want > have: n = n * cyc(m, want - have)
    return n
def fsum(fs):
    fs = [f for f in fs if f and f[0] != 0]
    if not fs: return None
    e = tuple(map(max, zip(*(f[1] for f in fs)))); n = ZERO
    for f in fs: n += lift(f, e)
    return n, e
def up(f, m, d, sh, c=1):
    """f * c * x^sh / (1 - x^m)^d"""
    if not f or c == 0: return None
    e = list(f[1]); e[m - 1] += d
    return f[0] * (X ** sh) * c, tuple(e)

def segment(b):
    """The four sums over connected segments of x^cells * top^i * bottom^j, i, j in {0, 1}."""
    R = len(b); subs = subsets(R); s0 = start(b)
    order = {}; todo = [s0]; edges = {}; seen = {s0}
    while todo:
        s = todo.pop(); edges[s] = []
        for B in subs:
            t = step(b, *s, B)
            if t is None: continue
            edges[s].append((B, t))
            if t not in seen: seen.add(t); todo.append(t)
    inc = {s: [] for s in seen}; inc[s0] = [((ONE, (0,) * R), None, None, None)]
    fin = []; pot = lambda s: (sum(s[0]), -len(set(s[1]) - {-1}))
    for s in sorted(seen, key=pot):
        v = [fsum([w[i] for w in inc[s]]) for i in range(4)]; inc[s] = None
        O = [r for r in range(R) if s[1][r] >= 0]
        if O:                                   # one self-loop: repeat the column O
            m = len(O); i, j = int(0 in O), int(R - 1 in O); a, bb, c, d = v
            v = [up(a, m, 1, 0),
                 fsum([up(bb, m, 1, 0), up(a, m, 2, m, i)]),
                 fsum([up(c, m, 1, 0), up(a, m, 2, m, j)]),
                 fsum([up(d, m, 1, 0), up(bb, m, 2, m, j), up(c, m, 2, m, i),
                       up(a, m, 2, m, i * j), up(a, m, 3, 2 * m, 2 * i * j)])]
        if accepting(b, s): fin.append(v)
        for B, t in edges[s]:
            if t == s: assert B == frozenset(O); continue
            assert pot(t) > pot(s)
            i, j, n = int(0 in B), int(R - 1 in B), len(B); a, bb, c, d = v
            inc[t].append((up(a, 1, 0, n), fsum([up(bb, 1, 0, n), up(a, 1, 0, n, i)]),
                           fsum([up(c, 1, 0, n), up(a, 1, 0, n, j)]),
                           fsum([up(d, 1, 0, n), up(bb, 1, 0, n, j), up(c, 1, 0, n, i), up(a, 1, 0, n, i * j)])))
    out = [fsum([w[i] for w in fin]) for i in range(4)]
    return b, len(seen), {(0, 0): out[0], (1, 0): out[1], (0, 1): out[2], (1, 1): out[3]}

# ---------- Proposition B: assembly ----------
def comps(k):
    if k == 0: yield (); return
    for f in range(1, k + 1):
        for r in comps(k - f): yield (f + 1,) + r
def types(k):
    for g in comps(k):
        for seps in itertools.product((0, 1, 2), repeat=len(g) - 1):
            for u, d in itertools.product((0, 1), repeat=2):
                segs = [[g[0]]]
                for s, n in zip(seps, g[1:]):
                    if s == 2: segs.append([n])
                    else: segs[-1] += [1] * s + [n]
                Q = len(segs)
                yield [(tuple(([1] if u or i else []) + sg + ([1] if d or i < Q - 1 else []))) for i, sg in enumerate(segs)], u, d
p = lambda *c: fmpz_poly(list(c))
PHI = [p(1, -2, 1) * p(1, -3, 1), X * p(1, -3, 3, -1)]                      # times 1/D
PSI = [[-(p(1, -1) * p(1, -4, 2, -1)), PHI[0]], [PHI[0], PHI[1]]]           # times 1/D

def assemble(k, seg):
    R = 2 * k + 1; pad = lambda f: (f[0], f[1] + (0,) * (R - len(f[1]))) if f else None
    byN = {}
    for segs, u, d in types(k):
        M = [{ij: pad(f) for ij, f in seg[s].items()} for s in segs]
        vec = {i: ((PHI[i], (0,) * R) if u else ((ONE, (0,) * R) if i == 0 else None)) for i in (0, 1)}
        mul = lambda f, g: (f[0] * g[0], tuple(map(sum, zip(f[1], g[1])))) if f and g else None
        for t, m in enumerate(M):
            out = {j: fsum([mul(vec[i], m[i, j]) for i in (0, 1)]) for j in (0, 1)}
            if t < len(M) - 1:
                vec = {i: fsum([mul(out[j], (PSI[j][i], (0,) * R)) for j in (0, 1)]) for i in (0, 1)}
        tot = fsum([mul(out[j], (PHI[j], (0,) * R)) for j in (0, 1)]) if d else out[0]
        N = u + d + len(M) - 1; byN.setdefault(N, []).append(tot)
    e = [0] * R; fs = []
    for N, l in byN.items():
        f = fsum(l)
        if f: fs.append((f[0] * D ** (k + 1 - N), f[1]))
    return fsum(fs), max(byN)

def packed(b):                                  # polynomials as lists, to cross processes
    b, st, M = segment(b)
    return b, st, {ij: ([int(c) for c in f[0]], f[1]) if f else None for ij, f in M.items()}

def exactL(k, procs=8):
    shapes = sorted({s for t in types(k) for s in t[0]}, key=lambda s: (-len(s), -sum(s)))
    if k < 3: res = [segment(s) for s in shapes]
    else:
        with Pool(procs) as P: res = P.map(packed, shapes, chunksize=1)
        res = [(b, st, {ij: (fmpz_poly(f[0]), f[1]) if f else None for ij, f in M.items()}) for b, st, M in res]
    (n, e), N = assemble(k, {b: m for b, _, m in res})
    den = D ** (k + 1)
    for m, c in enumerate(e, 1): den *= cyc(m, c)
    g = n.gcd(den); n, den = n // g, den // g
    if den[0] < 0: n, den = -n, -den
    return n, den, N, len(shapes), sum(r[1] for r in res)

def series(n, den, T):
    a = []
    for i in range(T + 1):
        a.append(int(n[i]) - sum(int(den[j]) * a[i - j] for j in range(1, min(i, den.degree()) + 1)))
    return a

def check(k, n, den):
    """Against brute force (out20.txt), the stated formulas, and the saved k = 3 counts."""
    a = series(n, den, 100); ok = True
    for l in open("out20.txt", encoding="utf-8-sig"):
        q = l.split()
        if q: ok &= a[int(q[0])] == sum(int(t.split(":")[2]) for t in q[1:] if int(t.split(":")[0]) == k)
    print("series equals brute force for n <= 20:", ok)
    c = lambda m, e: (ONE - X ** m) ** e
    f13 = {1: c(2, 3) * D ** 2, 2: D ** 3 * c(2, 6) * c(3, 3),
           3: D ** 4 * c(1, 15) * p(1, 1) ** 9 * p(1, 1, 1) ** 5 * p(1, 0, 1) ** 3}[k]
    print("denominator is exactly the stated one, in lowest terms:", f13 == den, "| numerator degree", n.degree())
    if k == 1:
        print("L1 equals Theorem 1:", n == X ** 5 * p(2, 0, 0, 3, -4, 1, 2, -7, 4, 1))
    if k == 3:
        import json
        d = json.load(open("gk3_100.json"))
        print("first 100 terms equal gk3_100.json mod 2^61-1:", all(a[i] % d["P"] == d["total"][i] for i in range(101)))

def test():
    for b, W in [((2,), 6), ((1, 2), 6), ((2, 1), 6), ((1, 2, 1), 5), ((2, 2), 6), ((3, 1), 7), ((2, 1, 2), 5), ((1, 2, 2, 1), 4), ((1, 2, 1, 2), 4), ((1, 2, 1, 2, 1), 4)]:
        R = len(b)
        for w in range(1, W + 1):
            cnt = {}
            for g in itertools.product(range(1 << R), repeat=w):
                if not g[0] or not g[-1]: continue
                cells = {(r, c) for c in range(w) for r in range(R) if g[c] >> r & 1}
                if any(sum((r, c) in cells and (r, c - 1) not in cells for c in range(w)) != b[r] for r in range(R)): continue
                q = [next(iter(cells))]; vis = {q[0]}
                while q:
                    r, c = q.pop()
                    for z in ((r + 1, c), (r - 1, c), (r, c + 1), (r, c - 1)):
                        if z in cells and z not in vis: vis.add(z); q.append(z)
                if vis != cells: continue
                key = (len(cells), sum((0, c) in cells for c in range(w)), sum((R - 1, c) in cells for c in range(w)))
                cnt[key] = cnt.get(key, 0) + 1
            cur = {(start(b), 0, 0, 0): 1}
            for _ in range(w):
                nx = {}
                for (s, n, i, j), v in cur.items():
                    for B in subsets(R):
                        t = step(b, *s, B)
                        if t: z = (t, n + len(B), i + (0 in B), j + (R - 1 in B)); nx[z] = nx.get(z, 0) + v
                cur = nx
            aut = {}
            for (s, *z), v in cur.items():
                if accepting(b, s): aut[tuple(z)] = aut.get(tuple(z), 0) + v
            assert aut == cnt, (b, w)
        print("bars per row", b, "widths up to", W, "- counts by (cells, top length, bottom length) agree")

if __name__ == "__main__":
    t = time.time()
    if sys.argv[1] == "test": test()
    else:
        k = int(sys.argv[1]); n, den, N, sh, st = exactL(k)
        print(f"k={k}: {sh} segment shapes, {st} states, at most {N} stacks, {time.time()-t:.1f}s")
        print("numerator degree", n.degree(), n); print("denominator degree", den.degree(), "=", den.factor())
        if k <= 3: check(k, n, den)
