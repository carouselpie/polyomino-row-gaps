"""Checks for Theorem 3 of gap-theorems.md (roots of unity of order k + 1; not D-finite).

usage:  python pole_check.py shapes     exact: which roots of unity occur in each segment shape, up to 3 gaps
        python pole_check.py exact      exact L_1, L_2, L_3 against the predicted pole coefficient
        python pole_check.py numeric    k = 1..4 from the automaton at complex points; first compile
                                        g++ -O3 -o segval segval.cpp
Needs python-flint and mpmath.
"""
import sys, os, subprocess, time
from multiprocessing import Pool
from concurrent.futures import ThreadPoolExecutor
from mpmath import mp, mpc, mpf, exp, pi, nstr
from exact_gf import types, segment, cyc, exactL
from flint import fmpz_poly
mp.dps = 40

def predicted(k, x):
    """lim (1 - x^(k+1))^3 L_k(x) at a primitive (k+1)-th root of unity x."""
    T = x * (1 - x)**3 / (1 - 5*x + 7*x**2 - 4*x**3)
    q = lambda j: x**j / (1 - x**j)**2
    e = x * q(1); C = {0: None, 1: -3 * x * q(1) * e}
    if k > 1: C[2] = q(1)**2 * e - 3 * x * q(1) * x * q(1) * q(2) * C[1]
    for j in range(3, k + 1):
        C[j] = -3 * x * q(1) * x * q(j-1) * q(j) * C[j-1] + q(1)**2 * x * q(j-2) * q(j-1) * C[j-2]
    return 2 * T**2 * e * C[k]

def orders(b):
    """orders of the roots of unity that are poles of a moment of the segments of shape b, in lowest terms"""
    b, _, M = segment(b); R = len(b); found = {}
    for ij, f in M.items():
        if not f: continue
        den = fmpz_poly([1])
        for m, c in enumerate(f[1], 1): den *= cyc(m, c)
        den //= f[0].gcd(den)
        for m in range(1, R + 1):
            phi = fmpz_poly.cyclotomic(m); c = 0
            while den % phi == 0: den //= phi; c += 1
            if c: found[m] = max(found.get(m, 0), c)
    return b, found

def shapes_test():
    shapes = sorted({s for k in (1, 2, 3) for t in types(k) for s in t[0]}, key=lambda s: (-len(s), -sum(s)))
    with Pool(8) as P: res = P.map(orders, shapes, chunksize=1)
    top = []
    for b, f in res:
        g = sum(b) - len(b); assert max(f, default=0) <= g + 1, (b, f)     # no poles: no connected segment at all
        alt = len(b) % 2 == 1 and all(b[i] == 1 for i in range(0, len(b), 2)) and all(b[i] in (2, 3) for i in range(1, len(b), 2))
        if g and g + 1 in f: assert alt and f[g+1] == 3, (b, f); top.append(b)
        elif g: assert not alt, (b, f)
    print(len(res), "shapes: every order is at most gaps + 1; it equals gaps + 1, with exponent 3, exactly for", top)

def exact_test():
    for k in (1, 2, 3):
        n, den, *_ = exactL(k); phi = fmpz_poly.cyclotomic(k + 1); z = exp(2j * pi / (k + 1)); c = 0
        while den % phi == 0: den //= phi; c += 1
        ev = lambda p, x: sum(int(p[i]) * x**i for i in range(p.degree() + 1))
        # value of (1 - x^m) / Phi_m(x) at x = z, by l'Hopital
        r = (-(k + 1) * z**k / ev(phi.derivative(), z))**3
        print(f"k={k}: pole order {c}; exact {nstr(ev(n, z) / ev(den, z) * r, 15)}  predicted {nstr(predicted(k, z), 15)}")

def numeric_test():
    here = os.path.dirname(os.path.abspath(__file__))
    for k in range(1, 5):
        t = time.time(); shapes = sorted({s for ty in types(k) for s in ty[0]}, key=lambda s: (-len(s), -sum(s)))
        pts = []
        for m in range(k + 1, 2 * k + 2):
            z = exp(2j * pi / m); pts += [z * (1 + s * mpf(1) / n) for n in (200, 400) for s in (-1, 1)]
        args = [a for x in pts for a in (nstr(x.real, 25), nstr(x.imag, 25))]
        def one(s):
            o = subprocess.run([os.path.join(here, "segval"), " ".join(map(str, s))] + args, capture_output=True, text=True, check=True).stdout.split()[1:]
            v = [mpc(o[2*i], o[2*i+1]) for i in range(len(o) // 2)]
            return s, [{(0, 0): v[4*i], (1, 0): v[4*i+1], (0, 1): v[4*i+2], (1, 1): v[4*i+3]} for i in range(len(pts))]
        with ThreadPoolExecutor(6) as P: seg = dict(P.map(one, shapes))
        L = []
        for n, x in enumerate(pts):
            D = 1 - 5*x + 7*x**2 - 4*x**3; F = [(1-x)**2 * (1 - 3*x + x**2) / D, x * (1-x)**3 / D]
            K = [[-(1-x) * (1 - 4*x + 2*x**2 - x**3) / D, F[0]], [F[0], F[1]]]; tot = mpc(0)
            for segs, u, d in types(k):
                v = F if u else [mpc(1), mpc(0)]
                for i, s in enumerate(segs):
                    M = seg[s][n]; o = [v[0] * M[0, j] + v[1] * M[1, j] for j in (0, 1)]
                    if i < len(segs) - 1: v = [o[0] * K[0][j] + o[1] * K[1][j] for j in (0, 1)]
                tot += o[0] * F[0] + o[1] * F[1] if d else o[0]
            L.append(tot)
        g = [(1 - x**(k+1))**3 * y for x, y in zip(pts[:4], L[:4])]; val = (4 * (g[2] + g[3]) / 2 - (g[0] + g[1]) / 2) / 3
        print(f"k={k} ({len(shapes)} shapes, {time.time()-t:.0f}s): measured {nstr(val, 8)}  predicted {nstr(predicted(k, exp(2j*pi/(k+1))), 8)}")
        for i, m in enumerate(range(k + 1, 2 * k + 2)):
            if i: print(f"    order {m}: |L_k| at relative distance 1/200 and 1/400: {nstr(abs(L[4*i]), 7)}, {nstr(abs(L[4*i+2]), 7)}")

if __name__ == "__main__":
    {"shapes": shapes_test, "exact": exact_test, "numeric": numeric_test}[sys.argv[1]]()
