#!/usr/bin/env python3
"""Independent SymPy/mpmath cross-check of the constants of the monograph.

This script is deliberately independent of verify/*.py and of the Lean
files.  It recomputes from the formulas printed in paper/main.tex, at
50-digit precision (mpmath) or exactly (SymPy rationals and symbolic
integration):

  1. the spectral fee Phi of Proposition 4.1, from the definitions
     (C_P via the function H(T) of [E], D_+ and C^0 by symbolic
     integration), and its closed form;
  2. the eighteen calibration rows of Section 6 by adaptive quadrature
     with all kinks as breakpoints, printing the exact margins;
  3. the calibration consequences used in Lemma 6.1;
  4. every lambda budget of Propositions 5.3 and 7.1-7.3;
  5. the twenty cap cells of Theorem 1.2 (h, b), the reciprocal
     constants N, C, and the first covered order k_0 = 6;
  6. the unit sieve cutoffs j_* and the norm-test survivors of Section 9;
  7. the catalog of Theorem 1.1 (sum zero, norms, M^2 column).

Run:  python3 checks/check_independent_sympy.py
Exit status 0 and the final line ALL INDEPENDENT CHECKS PASSED mean success.
"""
import math
import os
import sys

import mpmath as mp
import sympy as sp
from sympy import Rational as Q

mp.mp.dps = 50
FAILURES = []


def ok(cond, label):
    status = "OK" if cond else "FAIL"
    if not cond:
        FAILURES.append(label)
    return status


def mpf(x):
    """Convert a SymPy number to an mpmath number at full precision."""
    return mp.mpf(sp.N(x, 60).__str__()) if not isinstance(x, mp.mpf) else x


# ---------------------------------------------------------------- profile
# a(z) = 1_[1,9/2)(z) + 1_[4/3,4)(z)
CUTS = [Q(1), Q(4, 3), Q(4), Q(9, 2)]


def order(z):
    return int(bool(1 <= z) and bool(z < Q(9, 2))) + int(bool(Q(4, 3) <= z) and bool(z < 4))


z = sp.symbols("z", positive=True)
R = sp.integrate(1 / z**2, (z, 1, Q(9, 2))) + sp.integrate(1 / z**2, (z, Q(4, 3), 4))
BSTAR = sp.simplify(sp.integrate(1 / z, (z, 1, Q(9, 2))) + sp.integrate(1 / z, (z, Q(4, 3), 4)))
print("== Profile")
print(f"  R = {R}  [{ok(R == Q(23, 18), 'R')}],  B_* = {sp.nsimplify(sp.expand_log(BSTAR))}"
      f"  [{ok(sp.simplify(BSTAR - sp.log(Q(27, 2))) == 0, 'B*')}]")

# ---------------------------------------------------------------- 1. fee Phi
print("\n== 1. Spectral fee Phi (Proposition 4.1)")
s, t = sp.symbols("s t", positive=True)
# reciprocal frequency s = 1/z: intervals [l,h] with order w
IV = [(Q(2, 9), Q(1, 4), 1), (Q(1, 4), Q(3, 4), 2), (Q(3, 4), Q(1), 1)]
gamma = mp.euler
GAM = gamma + mp.log(2 * mp.pi)


def Hfun(T):
    T = mp.mpf(T)
    return (T * mp.log(T) - (T - 1) * mp.log(T - 1)) / (T - 1)


# C_P = 1/2 sum a_I^2 R(I)(H(T_I) - Gamma_0) - 1/2 sum_{I<J} a_I a_J int int 1/|s-s'|
CP = mp.mpf(0)
for (l, h, w) in IV:
    CP += mp.mpf(w * w) / 2 * mpf(h - l) * (Hfun(mpf(h) / mpf(l)) - GAM)
for i, (l, h, w) in enumerate(IV):
    for (u, v, j) in IV[i + 1:]:
        cross = sp.integrate(sp.integrate(1 / (t - s), (t, u, v)), (s, l, h))
        CP -= mp.mpf(w * j) / 2 * mpf(cross)
# D_+ = 1/4 int int a(1/s)a(1/s')/(s+s') ds ds'  (reflection sign +1)
DP = mp.mpf(0)
for (l, h, w) in IV:
    for (u, v, j) in IV:
        DP += mp.mpf(w * j) / 4 * mpf(sp.integrate(sp.integrate(1 / (s + t), (t, u, v)), (s, l, h)))
# C^0 = sum_p log p sum_{i>=1} int a(z) a(z/p^i) dz/z^2, computed in z-frequency
C0 = mp.mpf(0)
coef = {}
for p in sp.primerange(2, 50):
    for i in range(1, 8):
        q = p**i
        pts = sorted(set(CUTS + [c * q for c in CUTS]))
        tot = Q(0)
        for a_, b_ in zip(pts, pts[1:]):
            mid = (a_ + b_) / 2
            tot += order(mid) * order(mid / q) * (1 / a_ - 1 / b_)
        if tot:
            coef[q] = tot
            C0 += mpf(tot) * mp.log(p)
print(f"  overlap coefficients by prime power: {coef}  "
      f"[{ok(coef == {2: Q(29, 36), 3: Q(2, 9), 4: Q(1, 36)}, 'overlaps')}]")
PHI = (CP + DP + C0) / (2 * mpf(R))
L = mp.log
PHI_CLOSED = (100 * L(2) + 626 * L(3) - 160 * L(5) - 88 * L(11) + 34 * L(17)
              - 38 * L(19) - 164 * GAM) / 368
print(f"  C_P = {mp.nstr(CP, 30)}")
print(f"  D_+ = {mp.nstr(DP, 30)}")
print(f"  C^0 = {mp.nstr(C0, 30)}")
print(f"  Phi (definitions)  = {mp.nstr(PHI, 40)}")
print(f"  Phi (closed form)  = {mp.nstr(PHI_CLOSED, 40)}  "
      f"[{ok(abs(PHI - PHI_CLOSED) < mp.mpf(10)**-45, 'Phi closed form')}]")
print(f"  Phi < -.33454 with margin {mp.nstr(mp.mpf('-0.33454') - PHI, 12)}  "
      f"[{ok(PHI < mp.mpf('-0.33454'), 'fee')}]")
print(f"  Gamma = {mp.nstr(GAM, 20)} > 2.41508  [{ok(GAM > mp.mpf('2.41508'), 'Gamma')}]")
print(f"  B_*/2 = {mp.nstr(mpf(BSTAR) / 2, 15)} < 1.302  [{ok(mpf(BSTAR) / 2 < mp.mpf('1.302'), 'B*/2')}]")
print(f"  r_* = (3-sqrt5)/2 = {mp.nstr((3 - mp.sqrt(5)) / 2, 15)};  log(1/.381966)/2 = "
      f"{mp.nstr(L(1 / mp.mpf('.381966')) / 2, 15)} < s = .48122  "
      f"[{ok((3 - mp.sqrt(5)) / 2 > mp.mpf('.381966') and L(1 / mp.mpf('.381966')) / 2 < mp.mpf('.48122'), 's')}]")

# ---------------------------------------------------------------- 2. calibration
print("\n== 2. Calibration rows of Section 6 (I_j = RI_j / R; margins in units of 1e-8)")
S = [L(2) / 2 - L(3) / 4, L(2) / 2 + L(3) / 4]
PSCALE = mp.mpf(10)**8
ROWS = [(1, 1, 0, 436, 31262342), (1, 1, 1, 331, 14878602), (3, 2, 0, 1233, 82082528),
        (3, 2, 1, 1000, 35414709), (5, 4, 0, 2135, 149420226), (5, 4, 1, 1622, 69156625),
        (6, 5, 0, 2578, 181849129), (6, 5, 1, 1959, 84921635), (7, 6, 0, 3020, 213938527),
        (7, 6, 1, 2294, 100428661), (8, 7, 0, 3460, 245818291), (8, 7, 1, 2628, 115776409),
        (Q(7, 2), Q(5, 2), 0, 1462, 99465213), (Q(9, 2), Q(7, 2), 1, 1453, 61121364),
        (2, 1, 0, 750, 44200000), (2, 1, 1, 750, 12001123),
        (Q(5, 2), 1, 0, 1000, 45500000), (Q(5, 2), 1, 1, 500, 19000000)]


def gainI(c0, d0, j, w):
    """I_j(c0,d0,w) of Lemma 5.1, by quadrature with every kink as a breakpoint."""
    c0, d0, w = mpf(c0), mpf(d0), mpf(w)

    def integrand(zz):
        x = w * zz
        o = (1 if 1 <= zz < 4.5 else 0) + (1 if mp.mpf(4) / 3 <= zz < 4 else 0)
        if o == 1:
            return min(x / 2, c0 - x / 2) / zz**2
        if o == 2:
            return min(x, d0, 2 * c0 - x) / zz**2
        return mp.mpf(0)

    pts = {mp.mpf(1), mp.mpf(4) / 3, mp.mpf(4), mp.mpf(9) / 2}
    for k in (c0 / w, 2 * c0 / w, d0 / w, (2 * c0 - d0) / w):
        if 1 < k < 4.5:
            pts.add(k)
    pts = sorted(pts)
    total = mp.mpf(0)
    for a_, b_ in zip(pts, pts[1:]):
        total += mp.quad(integrand, [a_, b_])
    return (total - w * S[j]) / mpf(R)


VAL = {}
tuned, extra = [], []
print(f"  {'c0':>4} {'d0':>4} {'j':>2} {'1000w':>6} {'P*I_j':>22} {'listed':>10} {'margin/1e-8':>16}")
for (c0, d0, j, wm, lb) in ROWS:
    v = gainI(c0, d0, j, Q(wm, 1000))
    VAL[(c0, d0, j)] = v
    marg = v * PSCALE - lb
    (extra if lb % 100000 == 0 else tuned).append(((c0, d0, j), marg))
    # closed form (6.1) where its hypothesis holds
    w = mpf(Q(wm, 1000))
    cf = ""
    if mp.mpf(4) / 3 <= mpf(d0) / w <= (2 * mpf(c0) - mpf(d0)) / w <= 4:
        X0 = mpf(d0)**2 * (2 * mpf(c0) - mpf(d0))**2 / (24 * w**4)
        closed = (w * (L(X0) / 2 - S[j]) + 2 * w - 17 * mpf(c0) / 36) / mpf(R)
        cf = "closed form " + ok(abs(closed - v) < mp.mpf(10)**-40, f"closed {c0},{d0},{j}")
        flo = int(mp.floor(PSCALE * L(X0)))
    print(f"  {str(c0):>4} {str(d0):>4} {j:>2} {wm:>6} {mp.nstr(v * PSCALE, 18):>22} {lb:>10} "
          f"{mp.nstr(marg, 10):>16}  [{ok(marg > 0, f'row {c0},{d0},{j}')}] {cf}")
mt = [m for _, m in tuned]
print(f"  15 tuned rows: margins from {mp.nstr(min(mt), 6)} to {mp.nstr(max(mt), 6)} units of 1e-8")
for key, m in extra:
    print(f"  coarse row {key}: margin {mp.nstr(m / PSCALE, 6)} (= {mp.nstr(m, 8)} units of 1e-8)")
print(f"  [{ok(mp.mpf('0.29') <= min(mt) and max(mt) <= mp.mpf('9.70'), 'tuned margin range 0.29-9.70')}]"
      " tuned margins lie in [0.29, 9.70] units of 1e-8")
print(f"  [{ok(all(mp.mpf('4.3e-4') <= m / PSCALE <= mp.mpf('8.5e-4') for _, m in extra), 'coarse margin range')}]"
      " coarse margins lie in [4.3e-4, 8.5e-4]")
# R I_j values of the last two rows, as printed after the table
v1 = (L(mp.mpf(4) / 3) / 2 + mp.mpf(1) / 2 + mp.mpf(5) / 72 - L(mp.mpf(9) / 8) / 2 - S[0])
v2 = (3 * L(mp.mpf(3) / 2) / 4 + mp.mpf(1) / 4 - S[1] / 2)
print(f"  printed R*I_j for (5/2,1,0),(5/2,1,1): "
      f"[{ok(abs(v1 / mpf(R) - VAL[(Q(5, 2), 1, 0)]) < 1e-40 and abs(v2 / mpf(R) - VAL[(Q(5, 2), 1, 1)]) < 1e-40, 'last two closed')}]")
# floors of P log X0 printed in the table
FLOORS = [14239831, 124449378, 14302835, 98082925, 14418724, 124341400, 14458667, 124290573,
          14332086, 124316011, 14314126, 124332321, 14346098, 124244675, 16989903, 16989903]
fl_ok = True
for (c0, d0, j, wm, lb), fl in zip(ROWS, FLOORS):
    w = mpf(Q(wm, 1000))
    X0 = mpf(d0)**2 * (2 * mpf(c0) - mpf(d0))**2 / (24 * w**4)
    fl_ok &= int(mp.floor(PSCALE * L(X0))) == fl
print(f"  column floor(P log X_0) for 16 rows  [{ok(fl_ok, 'floor column')}]")

# ---------------------------------------------------------------- 3. Lemma 6.1
print("\n== 3. Calibration consequences (Lemma 6.1)")
T = Q(11535, 100000)
DK = {5: Q(3030790, 10**8), 6: Q(2517312, 10**8), 7: Q(2153207, 10**8), 8: Q(1881325, 10**8)}
d = lambda k: DK[min(k, 8)]
G = lambda k: T - d(k) / k
LB = {(c0, d0, j): Q(lb, 10**8) for (c0, d0, j, wm, lb) in ROWS}
first = LB[(1, 1, 0)] + LB[(1, 1, 1)]
print(f"  first two lower bounds {float(first)} > 4T = {float(4 * T)}  [{ok(first > 4 * T, 'increment')}]")
for k in range(5, 9):
    pair = LB[(k, k - 1, 0)] + LB[(k, k - 1, 1)]
    print(f"  k={k}: {float(pair):.8f} >= 4(kT-d_k) = {float(4 * (k * T - d(k))):.8f}  "
          f"[{ok(pair >= 4 * (k * T - d(k)), f'pair {k}')}]")
print(f"  2(T+d_5-d_6) = {float(2 * (T + d(5) - d(6))):.8f} < .241  "
      f"[{ok(2 * (T + d(5) - d(6)) < Q(241, 1000), 'dyadic Y rate')}]")

# ---------------------------------------------------------------- 4. budgets
print("\n== 4. Local budgets (Propositions 5.3, 7.1-7.3), exact rationals")
RR = Q(23, 18)
D0 = lambda l: (Q(l) / 2 - Q(3, 8)) / RR
D1 = lambda l: (Q(l) / 2 - Q(29, 72)) / RR
# Proposition 5.3 word sums
for Lv in [Q(1), Q(3, 2), Q(2), Q(19, 8), Q(15, 8), Q(5, 2)]:
    close = Q(1, 9) * ((1 - Lv) / 2 + Q(1, 4)) + Q(5, 36) * (1 - Lv) / 2 + Q(1, 4) * (2 - 3 * Lv) / 2
    anyc = Q(1, 9) * (1 - Lv) / 2 + Q(5, 36) * (1 - Lv) / 2 + Q(1, 4) * (2 - 3 * Lv) / 2
    ok(close == -(Lv / 2 - Q(29, 72)) and anyc == -(Lv / 2 - Q(3, 8)), f"dyadic words {Lv}")
for Lv, c in [(Q(1), Q(7, 23)), (Q(1, 2), Q(5, 46))]:
    tot = Q(1, 12) * min(Q(1, 2), 1 - Lv) + Q(1, 36) * min(Q(0), 1 - 3 * Lv) - Lv / 3
    ok(-tot / RR == c, f"ternary words {Lv}")
ok(Q(1, 2) / (2 * RR) == Q(9, 46), "1/(4R)")
print(f"  Prop 5.3 cost table: D_1, D_0, 7/23, 5/46, 1/(4R)=9/46  "
      f"[{'FAIL' if any(f.startswith(('dyadic words', 'ternary words', '1/(4R)')) for f in FAILURES) else 'OK'}]")
a = lambda key: LB[key]
J = (a((Q(7, 2), Q(5, 2), 0)) + a((Q(9, 2), Q(7, 2), 1))) / 4
BUD = [
    ("7.1 X, e=2", 2 * T - (a((2, 1, 0)) + a((2, 1, 1))) / 4 + 1 / (24 * RR), Q(9, 46), "<"),
    ("7.1 Y, e=2", 6 * T - (a((3, 2, 0)) + a((3, 2, 1))) / 2, Q(9, 46), "<"),
    ("7.2 X, e=2", 5 * T / 2 + Q(7, 46) - Q(1, 8) - a((2, 1, 1)) / 4, Q(7, 23), "<"),
    ("7.2 Y, e=2", 5 * T - Q(1, 4) - a((2, 1, 1)) / 2, Q(7, 23), "<"),
    ("7.2 X, e=1", 5 * T + Q(5, 92) - Q(1, 8) - J, Q(5, 46), "<"),
    ("7.2 Y, e=1", 10 * T - Q(1, 4) - 2 * J, Q(5, 46), "<"),
    ("7.3 X unit, odd D: D_1(1)", D1(1), Q(7, 92), "<="),
    ("7.3 X unit, D=8: D_1(19/8)", D1(Q(19, 8)), Q(113, 184), "<="),
    ("7.3 X unit, D=12: D_1(15/8)", D1(Q(15, 8)), Q(77, 184), "<="),
    ("7.3 X nu(A)=5/2, D=8", 5 * T / 2 + D0(2) - Q(1, 6), Q(113, 184), "<"),
    ("7.3 X nu(A)=5/2, D=12", 5 * T / 2 + D0(Q(3, 2)) - Q(1, 6), Q(77, 184), "<"),
    ("7.3 X m>=3 unramified", 5 * T - Q(1, 4) - (a((3, 2, 0)) + a((3, 2, 1))) / 4, Q(7, 92), "<"),
    ("7.3 X m>=3, D=8", 3 * T - Q(1, 4) + D0(2) / 2 + (2 - 1) / (4 * RR), Q(113, 184), "<"),
    ("7.3 X m>=3, D=12", 3 * T - Q(1, 4) + D0(Q(3, 2)) / 2 + (Q(3, 2) - 1) / (4 * RR), Q(77, 184), "<"),
    ("7.3 Y unit, odd D: D_0(1)", D0(1), Q(241, 1000), "<="),
    ("7.3 Y unit, D=8: D_0(5/2)", D0(Q(5, 2)), Q(6921, 10000), "<="),
    ("7.3 Y unit, D=12: D_0(2)", D0(2), Q(45, 92), "<="),
    ("7.3 Y D=8: 6T", 6 * T, Q(6921, 10000), "<="),
    ("7.3 Y D=12, m=3", 6 * T - (a((2, 1, 0)) + a((2, 1, 1))) / 2, Q(45, 92), "<"),
    ("7.3 Y D=12, m>=7/2", 7 * T - (a((Q(5, 2), 1, 0)) + a((Q(5, 2), 1, 1))) / 2, Q(45, 92), "<"),
]
for k in range(6, 13):
    BUD.append((f"7.3 Y unramified k={k}", 2 * (T + d(k - 1) - d(k)), Q(241, 1000), "<"))
for name, lhs, rhs, rel in BUD:
    good = lhs < rhs if rel == "<" else lhs <= rhs
    print(f"  {name:<30} {float(lhs):.10f} {rel} {float(rhs):.10f}  margin {float(rhs - lhs):.3e}  "
          f"[{ok(good, name)}]")

# ---------------------------------------------------------------- 5. caps
print("\n== 5. Cap cells of Theorem 1.2 and reciprocal constants")
P = 10**8
U = lambda p: Q(1 + int(mp.floor(P * L(p))), P)
FLOORS_LOG = {2: 69314718, 3: 109861228, 5: 160943791, 11: 239789527, 13: 256494935,
              17: 283321334, 19: 294443897}
ok(all(int(mp.floor(P * L(p))) == v for p, v in FLOORS_LOG.items()), "log floors")
SH = Q(48122, 100000)


def L2(D, k):
    if k == 5:
        return {8: Q(113, 184), 12: Q(77, 184)}.get(D, Q(7, 92))
    return {8: Q(6921, 10000), 12: Q(45, 92)}.get(D, Q(241, 1000))


def cap(D, k):
    r = 1 if k == 5 else 2
    Fn = Q(368, 1000) if k == 5 else Q(2728, 10000)
    L3 = Q(7, 23) if D == 12 else Q(5, 46)
    B = Fn - Q(33454, 100000) + L2(D, k) * U(2) + (Q(1, 4) + L3) * U(3)
    if D % 2:
        B += Q(9, 46) * U(D)
    return (B + r * G(k) * SH) / (r * (G(k) - Q(1, 12)))


TABLE = {5: [(Q(3266215, 10**5), 48), (Q(1655657, 10**5), 24), (Q(1593473, 10**5), 23), (Q(1555739, 10**5), 23), 21, 298],
         8: [(Q(3489883, 10**5), 51), (Q(1651683, 10**5), 24), (Q(1589653, 10**5), 23), (Q(1552012, 10**5), 23), 42, 600],
         12: [(Q(3795527, 10**5), 55), (Q(1785139, 10**5), 26), (Q(1717946, 10**5), 25), (Q(1677173, 10**5), 25), 45, 695],
         13: [(Q(3986489, 10**5), 58), (Q(1991639, 10**5), 29), (Q(1916458, 10**5), 28), (Q(1870837, 10**5), 27), 32, 549],
         17: [(Q(4188709, 10**5), 61), (Q(2085967, 10**5), 31), (Q(2007137, 10**5), 29), (Q(1959303, 10**5), 29), 53, 957]}
RESULTS = {}
rpath = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "verify", "results.txt")
if os.path.exists(rpath):
    cur = None
    with open(rpath) as fh:
        lines = fh.read().splitlines()
    for line in lines:
        if line.startswith("D="):
            cur = int(line.split()[0][2:])
        elif "comparison=" in line and cur is not None:
            kk = int(line.split()[0][2:])
            RESULTS[(cur, kk)] = Q(line.split("comparison=")[1].split()[0])
l2 = Q(69314718, P)
lq = {5: Q(138629436, P), 13: Q(109861228, P)}
for D in (5, 8, 12, 13, 17):
    cells = []
    for k in range(5, 9):
        h, b = TABLE[D][k - 5]
        c = cap(D, k)
        good = (h - Q(1, 10**5) <= c < h < b * l2) and ((b - 1) * U(2) <= c)
        if RESULTS:
            good &= RESULTS.get((D, k)) == c
        cells.append(f"k={k}: {float(c):.7f} < {float(h)}, 2^{b} [{ok(good, f'cap {D},{k}')}]")
    print(f"  D={D:>2}  " + ";  ".join(cells))
    N, C = TABLE[D][4], TABLE[D][5]
    lqD = lq.get(D, l2)
    lastN = 2 * cap(D, N + 1) < (N + 1) * lqD and 2 * cap(D, N) >= N * lqD
    goodC = all((j - 1) * cap(D, j) < C for j in range(5, N + 1)) and \
        max((j - 1) * cap(D, j) for j in range(5, N + 1)) > C - 1
    mono = all(cap(D, k) > cap(D, k + 1) for k in range(6, N + 2)) and cap(D, 5) > 30 and cap(D, 5) > cap(D, 6)
    k0 = cap(D, 6) <= 40 * mpf(L(2)) and cap(D, 5) > 40 * mpf(L(2))
    print(f"        N={N} (2Cal(N+1)<(N+1)l_q, sharp) [{ok(lastN, f'N {D}')}],  C={C} [{ok(goodC, f'C {D}')}],"
          f"  strict decrease [{ok(mono, f'mono {D}')}],  k_0=6 [{ok(k0, f'k0 {D}')}]")
print(f"  comparison fractions match verify/results.txt: {'yes (20/20)' if RESULTS else 'results.txt not found, skipped'}")

# ---------------------------------------------------------------- 6. unit sieve
print("\n== 6. Unit sieve (Section 9)")
UNITS = {5: (0, 1), 8: (1, 1), 12: (2, 1), 13: (1, 1), 17: (3, 2)}
BEXP = {D: TABLE[D][0][1] for D in TABLE}
JSTAR = {5: 139, 8: 81, 12: 58, 13: 68, 17: 41}
SURV = {5: [(1, 1, 1), (1, -1, 1), (2, -1, 1)], 8: [(4, -1, 32)], 12: [], 13: [], 17: [(2, -1, 64)]}


def five_full(n):
    if n == 1:
        return True
    f = sp.factorint(n, limit=10**5)
    rest = 1
    for p, e in f.items():
        if p < 10**5:
            if e < 5:
                return False
        else:
            rest *= p**e
    if rest == 1:
        return True
    # every prime factor of rest exceeds 1e5 and rest < 10^50 = (1e5)^10,
    assert rest < 10**50
    # so rest must be p^e with e >= 5 for a single prime p
    pp = sp.perfect_power(rest)
    return bool(pp) and all(ee * pp[1] >= 5 for ee in sp.factorint(pp[0]).values())


for D, (ea, eb) in UNITS.items():
    th = (D % 2 + sp.sqrt(D)) / 2
    eps = ea + eb * th
    epsf = mpf(sp.N(eps, 60))
    js = int(mp.ceil(2 * BEXP[D] * L(2) / L(epsf)))
    jok = epsf**(js - 1) < mp.mpf(2)**(2 * BEXP[D]) <= epsf**js and js == JSTAR[D]
    # norm and fundamentality (no smaller unit in the box |a|,|b|<=9)
    Neps = sp.expand(eps * (ea + eb * ((D % 2 - sp.sqrt(D)) / 2)))
    t_, c_ = D % 2, D // 4
    smaller = [(x, y) for x in range(-9, 10) for y in range(-9, 10)
               if abs((2 * x + t_ * y)**2 - D * y * y) == 4 and 1 < (x + y * mp.mpf(sp.N(th, 60))) < epsf]
    tr = int(sp.expand(2 * ea + eb * t_))
    u_ = int(Neps)
    Lseq = [2, tr]
    while len(Lseq) < js:
        Lseq.append(tr * Lseq[-1] - u_ * Lseq[-2])
    found = []
    for j in range(js):
        for eta in (1, -1):
            n = abs(1 + u_**j + eta * Lseq[j])
            if n == 0:
                continue
            if five_full(n):
                found.append((j, eta, n))
    # exact check of the Lucas formula at the survivors
    luc = all(abs(sp.expand((1 + eta * eps**j) * (1 + eta * (ea + eb * ((D % 2 - sp.sqrt(D)) / 2))**j))) == n
              for (j, eta, n) in found)
    print(f"  D={D:>2}  eps={eps}, N(eps)={Neps} [{ok(not smaller and Neps in (1, -1), f'unit {D}')}]  "
          f"j_*={js} [{ok(jok, f'jstar {D}')}]  survivors={found} [{ok(found == SURV[D] and luc, f'sieve {D}')}]")

# ---------------------------------------------------------------- 7. catalog
print("\n== 7. Catalog of Theorem 1.1")
CAT = [(5, (-1, 1), (0, -1), (1, 0), (1, 1), "2.618034"),
       (8, (-3, 2), (0, -4), (3, 2), (17, 12), "33.970563"),
       (13, (-17, 2), (-15, -2), (32, 0), (1024, 0), "1024"),
       (17, (-151, 59), (-92, -59), (243, 0), (22388, 14337), "59112.982677"),
       (17, (-41, 16), (-11, -1), (52, -15), (1024, 0), "1024"),
       (17, (-25, -16), (-12, 1), (37, 15), (1024, 0), "1024"),
       (17, (-5, 2), (-4, 3), (9, -5), (64, 0), "64"),
       (17, (-3, -2), (-1, -3), (4, 5), (64, 0), "64")]
for (D, *X, M2, approx) in CAT:
    sq = sp.sqrt(D)
    th1, th2 = (D % 2 + sq) / 2, (D % 2 - sq) / 2
    s1 = [x[0] + x[1] * th1 for x in X]
    s2 = [x[0] + x[1] * th2 for x in X]
    zero = sum(x[0] for x in X) == 0 and sum(x[1] for x in X) == 0
    M1 = max(abs(mpf(sp.N(v, 60))) for v in s1)
    M2r = max(abs(mpf(sp.N(v, 60))) for v in s2)
    target = mpf(sp.N(M2[0] + M2[1] * th1, 60))
    norms = [int(sp.expand(a_ * b_)) for a_, b_ in zip(s1, s2)]
    good = zero and abs(M1 * M2r - target) < 1e-40 and abs(target - mp.mpf(approx)) < mp.mpf('5e-7')
    print(f"  D={D:>2} {X} norms={norms} M^2={mp.nstr(M1 * M2r, 14)}  [{ok(good, f'catalog {D} {X}')}]")

print()
if FAILURES:
    print("FAILURES:", FAILURES)
    sys.exit(1)
print("ALL INDEPENDENT CHECKS PASSED")
