#!/usr/bin/env python3
"""Exact checks for the classification of word cellular automata on U_(r+1)(F_p).
Self-contained (needs numpy). Exits 0 only if every check passes."""
import itertools, math, random, sys, time
import numpy as np

T0 = time.time()
random.seed(20261229)
def ok(c, msg):
    if not c:
        print("FAIL:", msg); sys.exit(1)
def done(name, info): print(f"[ok {time.time()-T0:5.1f}s] {name}: {info}", flush=True)

# ---------- truncated free algebra: list of coefficient arrays by degree ----------
class Alg:
    def __init__(s, p, n, L): s.p, s.n, s.L = p, n, L
    def zero(s): return [np.zeros(s.n**d, dtype=np.int64) for d in range(s.L+1)]
    def one(s): r = s.zero(); r[0][0] = 1; return r
    def mul(s, a, b):
        r = s.zero()
        for i in range(s.L+1):
            if a[i].any():
                for j in range(s.L+1-i):
                    if b[j].any(): r[i+j] += np.multiply.outer(a[i], b[j]).ravel()
        return [x % s.p for x in r]
    def inv(s, a):
        z = [(-x) % s.p for x in a]; z[0][0] = 0
        r = s.one()
        for _ in range(s.L):
            r = s.mul(r, z); r[0][0] = 1
        return r
    def shift(s, a, j):
        r = [a[0].copy()]
        for d in range(1, s.L+1):
            t = a[d].reshape((s.n,)*d)
            for ax in range(d): t = np.roll(t, j, axis=ax)
            r.append(t.ravel().copy())
        return r
    def deg(s, a):
        for d in range(1, s.L+1):
            if a[d].any(): return d
        return s.L+1            # means: > L
    def step(s, g, W):
        gi = s.inv(g) if any(x < 0 for _, x in W) else None
        r = s.one()
        for j, x in W: r = s.mul(r, s.shift(g if x > 0 else gi, j % s.n))
        return r
def degrees(p, n, L, W, tmax=80):
    A = Alg(p, n, L); g = A.one(); g[1][0] = 1; out = []
    for _ in range(tmax):
        out.append(A.deg(g))
        if out[-1] > L: return out
        g = A.step(g, W)
    ok(False, "no extinction in range")
def inv3(W):
    return (sum(x for _, x in W), sum(x*i for i, x in W),
            sum(W[a][1]*W[b][1]*(W[b][0]-W[a][0]) for a in range(len(W)) for b in range(a+1, len(W))))
def power(a, b): return [(0, 1 if a > 0 else -1)]*abs(a) + [(1, 1 if b > 0 else -1)]*abs(b)
def full(p, W):
    s, c, A = inv3(W)
    return (s % 4 == 2 and c % 2 == 1) if p == 2 else (s % p == 0 and (c*A) % p != 0)

# ---------- min-plus sequences ----------
def costs(M, N):
    C = [(1, u) for u in range(M)]
    for u in range(M, N):
        C.append(min((C[u-i][0]+C[u-M+i][0], C[u-i][1]+C[u-M+i][1]) for i in range(1, M//2+1)))
    return C
_c = {}
def Cseq(M):
    if M not in _c: _c[M] = costs(M, 14*M+60)
    return _c[M]
def tau(p, r, n):
    e = 1 if p == 2 else 0; C = Cseq(n+e)
    return next(t for t in range(len(C)-e) if C[t+e][0] > r)
def lam(m):
    lo, hi = 1.0, 2.0
    for _ in range(200):
        x = (lo+hi)/2
        if x**((m+1)//2) < x+1: lo = x
        else: hi = x
    return lo

# 1. Lemmas 2-4 and 9, tau values, growth bounds
cnt = 0
for M in range(2, 28):
    C = Cseq(M); add = lambda a, b: (a[0]+b[0], a[1]+b[1]); top = 5*M+10
    for u in range(top): ok(C[u] < C[u+1], "Lemma 2")
    for s in range(3*M):
        for a in range(M):
            for b in range(M-a):
                S = add(C[s+a], C[s+b]); ok(S > C[s+a+b], "Lemma 3b"); cnt += 1
                if a+b <= M-2:
                    ok(S >= C[s+a+b+1], "Lemma 3a")
                    if a+b < M-2 or s+a+b+1 < M: ok(S > C[s+a+b+1], "Lemma 3a strict")
    if M % 2:
        MS = lambda u: [i for i in range(1, M//2+1) if add(C[u-i], C[u-M+i]) == C[u]]
        for u in range(M, 8*M):
            for i in MS(u):
                if u-i >= M: ok(max(MS(u-i)) <= 2*i, "Lemma 9")
        l = lam(M)
        for u in range(8*M):
            ok(l**(u-M+1) <= C[u][0]*(1+1e-9) and C[u][0] <= l**u*(1+1e-9), "(3.2)")
for M in range(2, 8):
    C = Cseq(M)
    for l in range(2, 6):
        for A in itertools.combinations_with_replacement(range(M), l):
            for s in range(2*M+3):
                S = (l*0+sum(C[s+a][0] for a in A), sum(C[s+a][1] for a in A))
                for N in range(1, M+1):
                    if sum(A) >= N:
                        ok(S >= C[s+N], "Lemma 4a"); cnt += 1
                        if S == C[s+N]: ok(N == M and l == 2 and sum(A) == M, "Lemma 4a eq")
                    if l >= 3 and sum(A) >= N-1:
                        ok(S >= C[s+N], "Lemma 4b")
                        if M % 2 and S == C[s+N]: ok(M == N == 3 == l and s >= 1, "Lemma 4b eq")
for p, n in [(3, 3), (5, 5), (7, 7), (3, 9), (5, 25), (3, 27), (7, 49), (3, 81)]:
    ok(tau(p, 2, n) == (3*n-1)//2, "tau(2)"); ok(Cseq(n)[(3*n-3)//2] == (2, 2*n-3), "C_n(t0)")
ok(tau(2, 3, 2) == 4 and tau(2, 2, 2) == 3 and Cseq(2)[3][0] == 4, "n=2")
for n in (4, 8, 16, 32, 64, 128):
    ok(tau(2, 3, n) == 7*n//4, "tau_2(3)"); ok(Cseq(n)[7*n//4-1] == (3, 3*n-3), "C_n(t0), p=2")
done("min-plus lemmas", f"{cnt} main inequalities, M<=27")

# 2. Parts 1-3 on words, by degrees of Z_t
def examine(p, n, L, W):
    s, c, A = inv3(W); e = 1 if p == 2 else 0; C = Cseq(n+e)
    o = degrees(p, n, L, W)
    law = [min(C[t+e][0], L+1) for t in range(len(o))]
    ok(all(x >= y for x, y in zip(o, law)), f"universal bound {p,n,W,o}")
    if p == n == 3 and s % 9: return None
    TW = lambda r: next(t for t, d in enumerate(o) if d > r)
    eq = all(TW(r) == tau(p, r, n) for r in range(1, L+1)); r0 = 3 if p == 2 else 2
    ok(eq == full(p, W) == (TW(r0) == tau(p, r0, n)), f"classification {p,n,W,s,c,A,o}")
    if full(p, W): ok(o == law, "deg Z_t = D_m(t+e)")
    if p == 2 and s % 4 == 0:
        ok(all(d >= min(L+1, Cseq(n)[t][0]) for t, d in enumerate(o)), "Prop 5b")
        for r in range(1, L+1):
            ok(TW(r) <= n + n/2*math.log2(r) + 1e-9, "Part 5 upper")
            if c % 2: ok(TW(r) >= n//2*(int(math.log2(r))+1), "Part 5 lower")
    return full(p, W)
tot = [0, 0]
for p, n, L, N in [(2, 2, 9, 120), (2, 4, 6, 120), (2, 8, 4, 40), (3, 3, 8, 160), (3, 9, 4, 25), (5, 5, 5, 80), (7, 7, 4, 40)]:
    for _ in range(N):
        while True:
            W = [(random.randrange(5), random.choice((1, -1))) for _ in range(random.randrange(0, 10))]
            if inv3(W)[0] % p == 0: break
        f = examine(p, n, L, W)
        if f is not None: tot[f] += 1
for p, n, L in [(2, 2, 10), (2, 4, 7), (3, 3, 9), (5, 5, 6), (3, 9, 5)]:
    R = range(-3, 4) if n < 9 else (-2, -1, 1, 2)
    for a in R:
        for b in R:
            if a and b and (a+b) % p == 0:
                W = power(a, b); f = examine(p, n, L, W)
                if p == n == 3 and (a+b) % 9: continue
                ok(f == ((a % 2 == 1 and (a+b) % 4 == 2) if p == 2 else a % p != 0), "corollary")
                tot[f] += 1
f = examine(3, 9, 5, [(0, -1), (0, -1), (1, 1), (0, 1)]); ok(f is False, "A=0 word")
ok(examine(3, 3, 9, power(4, 5)) and examine(3, 3, 9, power(1, 8)), "9 | s")
done("word classification", f"{tot[1]} full and {tot[0]} non-full words agree with Parts 2, 3, 5")

# 3. Lowest components: component of Z_t at C_m(t+e) is c^t l_(t+e), in the letters eta_j
def to_eta(A, arr, d):
    n = A.n; B = np.array([[math.comb(a, j) % A.p for j in range(n)] for a in range(n)])  # X_a = sum binom(a,j) eta_j
    t = arr.reshape((n,)*d)
    for ax in range(d): t = np.moveaxis(np.tensordot(t, B, axes=(ax, 0)), -1, ax) % A.p
    return t
nl = 0
for p, n, L, W in [(2, 2, 8, power(1, 1)), (2, 4, 7, power(1, 1)), (2, 4, 7, power(3, -1)), (2, 8, 5, power(1, 1)),
                   (3, 3, 8, power(-1, 1)), (3, 3, 8, power(2, -2)), (5, 5, 5, power(2, 3)), (5, 5, 5, power(-1, 1)),
                   (3, 9, 5, power(1, 2)), (5, 5, 5, [(0, 1), (3, -1), (2, 1), (1, 1), (0, -1), (4, -1)]), (7, 7, 4, power(3, 4))]:
    ok(full(p, W), "test word full"); s, c, Aw = inv3(W); e = 1 if p == 2 else 0; m = n+e; C = Cseq(m)
    ell = {}
    for w in range(e, m):
        v = np.zeros(n, dtype=np.int64); v[w-e] = 1; ell[w] = v
    for u in range(m, 14*m):
        d = C[u][0]
        if d > L: break
        x = np.zeros((n,)*d, dtype=np.int64)
        for i in range(1, m//2+1):
            a, b = u-m+i, u-i
            if (C[a][0]+C[b][0], C[a][1]+C[b][1]) == C[u]:
                x += (-1)**i*(np.multiply.outer(ell[a], ell[b])-np.multiply.outer(ell[b], ell[a]))
        om = 1 if p == 2 else Aw*pow(c, u-m-1, p) if u-m-1 >= 0 else Aw*pow(c, -1, p)
        ell[u] = (om*x) % p; ok(ell[u].any(), "Prop 8")
    A = Alg(p, n, L); g = A.one(); g[1][0] = 1; t = 0
    while t+e in ell:
        d, w = C[t+e]; ok(A.deg(g) == d, "degree")
        z = to_eta(A, g[d], d); wt = sum(np.indices((n,)*d))+e*d
        ok(not z[wt < w].any(), "Prop 5a")
        ok(np.array_equal(np.where(wt == w, z, 0), pow(c, t, p)*ell[t+e] % p), f"Prop 7 {p,n,W,t}"); nl += 1
        g = A.step(g, W); t += 1
done("lowest components", f"{nl} explicit components agree with Prop. 7 and are nonzero")

# 4. Part 6
o = degrees(3, 3, 5, power(1, 2)); ok(o == [1, 1, 1, 2, 3, 6], "first example"); ok(tau(3, 5, 3) == 6, "tau")
ok(inv3(power(1, 2)) == (3, 2, 2) and full(3, power(1, 2)), "invariants")
o = degrees(2, 2, 3, power(-1, 1)); ok(o == [1, 1, 2, 4], "second example")
done("sharpness examples", "T(5,3)=5<6 for y0 y1^2, p=3; T(2,2)=T(3,2)=3 for y0^-1 y1, p=2")

# 5. Direct simulation on whole finite groups (multiplication tables)
def group(gens, mul, one):
    E = [one]; idx = {one: 0}
    for x in E:
        for g in gens:
            y = mul(x, g)
            if y not in idx: idx[y] = len(E); E.append(y)
    N = len(E); T = np.array([[idx[mul(x, y)] for y in E] for x in E]); I = np.argmin(T, axis=1)
    ok(all(T[i, I[i]] == 0 for i in range(N)), "inverse"); return T, I
def matgroup(p, d):
    def mul(x, y): return tuple(sum(x[i*d+k]*y[k*d+j] for k in range(d)) % p for i in range(d) for j in range(d))
    one = tuple(int(i == j) for i in range(d) for j in range(d)); G = []
    for a in range(d-1):
        g = list(one); g[a*d+a+1] = 1; G.append(tuple(g))
    return group(G, mul, one)
def brute(T, I, n, W, tmax=60):
    N = len(T); X = np.array(np.unravel_index(np.arange(N**n), (N,)*n))
    for t in range(tmax):
        if not X.any(): return t
        Y = np.zeros_like(X)
        for j, x in W:
            Z = np.roll(X, -j, axis=0); Y = T[Y, Z if x > 0 else I[Z]]
        X = np.unique(Y, axis=1)
    return None
nb = 0
for p, d, n in [(2, 2, 2), (2, 3, 2), (2, 4, 2), (2, 2, 4), (2, 3, 4), (2, 2, 8), (3, 2, 3), (3, 3, 3), (5, 2, 5)]:
    T, I = matgroup(p, d); ok(len(T) == p**(d*(d-1)//2), "order")
    Ws = [power(1, 1), power(-1, 1), power(1, 2), power(2, 1), power(1, 3), power(2, -2), [(0, -1), (0, -1), (1, 1), (0, 1)], power(2, 3), []]
    Ws += [[(random.randrange(4), random.choice((1, -1))) for _ in range(random.randrange(2, 7))] for _ in range(6)]
    for W in Ws:
        b = brute(T, I, n, W); s = inv3(W)[0]
        if s % p: ok(b is None, "Part 1"); nb += 1; continue
        o = degrees(p, n, d-1, W); ok(b == next(t for t, x in enumerate(o) if x > d-1), f"Lemma 1 {p,d,n,W,b,o}")
        ok(b <= tau(p, d-1, n), "Part 2"); nb += 1
done("exhaustive matrix configurations", f"{nb} (group, ring, word) cases")

# 6. Part 2 for other 2-groups: Q8, D4, Z/4, Z/8 with r from the augmentation filtration
def rank_basis(rows):
    B = {}
    for v in rows:
        while v:
            h = v.bit_length()
            if h in B: v ^= B[h]
            else: B[h] = v; break
    return B
def inspan(B, v):
    while v:
        h = v.bit_length()
        if h not in B: return False
        v ^= B[h]
    return True
def dimr(T):
    N = len(T); aug = [1 ^ (1 << g) for g in range(1, N)]; P = aug; r = 0
    def mult(a, b):
        x = 0
        for i in range(N):
            if a >> i & 1:
                for j in range(N):
                    if b >> j & 1: x ^= 1 << int(T[i, j])
        return x
    while True:            # P spans I^(r+1)
        B = rank_basis(P)
        if r >= 1 and not any(inspan(B, 1 ^ (1 << g)) for g in range(1, N)): return r
        P = list(rank_basis([mult(a, b) for a in B.values() for b in aug]).values()); r += 1
def perm(x, y): return tuple(y[i] for i in x)
def qmul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return (a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0)
Gs = {"Q8": group([(0, 1, 0, 0), (0, 0, 1, 0)], qmul, (1, 0, 0, 0)),
      "D4": group([(1, 2, 3, 0), (0, 3, 2, 1)], perm, (0, 1, 2, 3)),
      "Z4": group([1], lambda x, y: (x+y) % 4, 0), "Z8": group([1], lambda x, y: (x+y) % 8, 0)}
rs = {}
for nm, (T, I) in Gs.items():
    r = rs[nm] = dimr(T)
    for n in (2, 4):
        for W in [power(1, 1), power(-1, 1), power(1, 3), power(2, 2), [(0, 1), (2, 1)], [(1, 1), (0, -1), (3, 1), (0, 1)]]:
            ok(brute(T, I, n, W) <= tau(2, r, n), f"Part 2 for {nm}")
done("Part 2 on other 2-groups", f"r = {rs}")

# 7. Rate gap: inequalities (Q) with explicit nu, and Lemma 12
nq = 0
def lists(n, l): return itertools.combinations_with_replacement(range(n), l)
for p, n in [(2, 2), (2, 4), (2, 8), (3, 3), (5, 5), (7, 7), (3, 9), (11, 11)]:
    m = n+(p == 2); l_ = lam(m); h = (m-1)//2
    for l in range(2, 7 if n < 9 else 5):
        for a in lists(n, l):
            S = sum(a); v = sum(l_**x for x in a)
            for j in range(n):
                if p == 2: c = (l == 2 and S >= j and j <= n-2) or (l >= 3 and S >= j)
                else: c = (l == 2 and S >= j+1 and not (j == n-1 and S == n)) or (l == 3 and S >= j+(n < 5)) or (l >= 4 and S >= j)
                if c: ok(v > l_**(j+1)*(1+1e-9), f"Lemma 12 {p,n,a,j}"); nq += 1
                if p == 2 and S >= j+(l <= 3): ok(sum(2**(2*x/n) for x in a) >= 2**(2*(j+1)/n)*(1-1e-12), "Case 3")
    if p == 2: ok(l_ < 2**(2/n), "lambda < 2^(2/n)")
    nu = l_-1e-4; ok(nu**-h+nu**(1-h) > l_, "Case 1 rate")
for n in range(3, 400, 2): ok(lam(n)**n < 3**1.5 and (n < 5 or lam(n)**(2*n+1) < 27), "(7.1)")
done("rate inequalities", f"{nq} lists")
print("ALL CHECKS PASSED in %.1fs" % (time.time()-T0))
