# Proof

Notation is that of `target.md`. K denotes F_p, h = (m-1)/2 >= 1, [a,b] = ab - ba, and ad(a)(b) = [a,b]. Congruences between integers and elements of K are taken modulo p. S, Delta, Z_t, eta_j, C_M, v are defined below.

**Plan.** Section 1 turns extinction into the least degree of a noncommutative polynomial Z_t. Section 2 has the min-plus lemmas. Section 3 controls all the differences Delta^j Z_t (0 <= j < n) *simultaneously*; this gives the universal bound for every word in a few lines. Section 4 computes the lowest terms, Section 5 shows that they do not vanish for full words. Section 6 shows that words that are not full already fail on one small matrix group. Section 7 proves the rate gap, Section 8 the bounds in characteristic two, Section 9 the examples and the corollary.

## 1. Reduction to a free algebra

Let A = K<X_i : i in Z/nZ> be the free associative algebra. For an integer L >= 1 let A_L be the quotient of A by the span of the words of length > L. In A_L, 1 + f is invertible if f has zero constant term. Let S be the automorphism of A and of A_L with S(X_i) = X_(i+1), and Delta = S - 1. For a word W and t >= 0 let g_t = F_W^t((1+X_i)_i)_0 in A_L and Z_t = g_t - 1; Z_t has zero constant term. As F_W commutes with the shift of indices, F_W^t((1+X_i)_i)_i = S^i(g_t), so

(1.1) g_(t+1) = S^(i_1)(g_t)^(eps_1) ... S^(i_q)(g_t)^(eps_q), Z_0 = X_0.

The coefficient in Z_t of a word of length <= L does not depend on L. Let deg f be the least length of a word occurring in f, and deg 0 = infinity.

**Lemma 1.** Let r >= 1, t >= 0, L >= r. Then F_W^t(x) is the all-identity configuration for every x with entries in U_(r+1)(F_p) if and only if deg Z_t > r. Hence T_W(r,n) = min{ t >= 0 : deg Z_t > r }.

*Proof.* Write x_i = 1 + N_i with N_i strictly upper triangular. Products of r+1 such matrices vanish, so X_i -> N_i defines a homomorphism from A_r to matrices, and it sends Z_t to F_W^t(x)_0 - 1. If deg Z_t > r this is 0 for all x; applying this to the shifts of x gives F_W^t(x)_i = 1 for all i. Conversely, let X_(a_1)...X_(a_d) with 1 <= d <= r have coefficient b != 0 in Z_t. Let N_a be the sum of the matrix units E_(j,j+1) over the j in {1,...,d} with a_j = a. The (1,d+1) entry of N_(b_1)...N_(b_l) is 1 if l = d and b_j = a_j for all j, and is 0 otherwise, since the only path from 1 to d+1 uses the edges 1,...,d in order. So the (1,d+1) entry of F_W^t(x)_0 - 1 is b != 0. QED

**Difference letters.** Since n is a power of p and S^n = 1, Delta^n = S^n - 1 = 0 on A and A_L. Put eta_j = Delta^j(X_0) for 0 <= j <= n-1. As eta_j = X_j + (combination of X_0,...,X_(j-1)), the eta_j are a basis of the span of the X_i. So A is free on eta_0,...,eta_(n-1), and passing between the two alphabets preserves the part of each degree. Modulo p, (1+x)^(n-1)(1+x) = 1+x^n = 1-(-x)^n (signs do not matter for p = 2), so

(1.2) binom(n-1,i) = (-1)^i mod p for 0 <= i <= n-1, and therefore eta_(n-1) = sum_i binom(n-1,i)(-1)^(n-1-i) X_i = X_0 + ... + X_(n-1)

(since (-1)^(n-1) = 1 in K).

**The expansion of W.** Consider letters z_0, z_1, ... and expand the product over h of (1 + sum_(i>=0) binom(i_h,i) z_i)^(eps_h) in noncommuting power series over K. It is 1 plus a sum of gamma(j_1,...,j_l) z_(j_1)...z_(j_l) over l >= 1 and j_1,...,j_l >= 0. As S^(i_h) = (1+Delta)^(i_h), (1.1) gives

(1.3) Z_(t+1) = sum gamma(j_1,...,j_l) Delta^(j_1)(Z_t) ... Delta^(j_l)(Z_t) in A_L, for every t >= 0,

with coefficients that do not depend on t. We call a term with l >= 2 and j_1 = ... = j_l = 0 *pure*. We need the following values, with s, c, A for s(W), c(W), A(W).

- (1.4) The coefficient of z_0^l is binom(s,l): put z_i = 0 for i >= 1, and the product becomes (1+z_0)^s. In particular gamma(0) = s.
- (1.5) gamma(1) = c, clearly.
- (1.6) gamma(0,1) - gamma(1,0) = A. Indeed with V_h = z_0 + i_h z_1 + ..., the part of length 2 is the sum over h < h' of eps_h eps_h' V_h V_h' plus the sum of V_h^2 over the h with eps_h = -1. The second sum contributes equally to gamma(0,1) and gamma(1,0); the first contributes sum eps_h eps_h' i_h' and sum eps_h eps_h' i_h.

If p divides s, then binom(s,l) = 0 mod p for 1 <= l < p. If p = 3 and 9 divides s, it is 0 mod 3 for 1 <= l < 9. If p = 2 and 4 divides s, it is even for 1 <= l < 4. (In each case (1+z)^s is a power of 1+z^p, 1+z^9 or 1+z^4 respectively, or of its inverse.)

**Leibniz rule.** Delta(fg) = Delta(f) g + f Delta(g) + Delta(f) Delta(g). So, for j >= 0, Delta^j applied to Delta^(j_1)(Z)...Delta^(j_l)(Z) is an integer combination of products Delta^(a_1)(Z)...Delta^(a_l)(Z) with a_i >= j_i and sum a_i >= j + sum j_i. For l = 2, the coefficient of the products with a_1 + a_2 = j + j_1 + j_2 is binom(j, a_1-j_1). Products with some a_i >= n are 0. The a_i are called *offsets*.

**Part 1, first half.** If p does not divide s, let x_i = 1 + E_(1,2) for all i. A constant configuration with value x goes to the constant configuration with value x^s. As x has order p, x^(s^t) is never the identity. So T_W(r,n) = infinity.

**From now on p divides s**, so gamma(0) = 0.

## 2. Min-plus lemmas

Order Z^2 lexicographically; this total order is compatible with addition. For an integer M >= 2 and integers u >= 0 let

C_M(u) = (1,u) for u < M, and C_M(u) = min over 1 <= i <= floor(M/2) of ( C_M(u-i) + C_M(u-M+i) ) for u >= M.

The pair {u-i, u-M+i} does not change under i -> M-i, so

(2.1) C_M(u) <= C_M(u-i) + C_M(u-M+i) for 1 <= i <= M-1, u >= M.

The first coordinate of a lexicographic minimum is the minimum of the first coordinates. So the first coordinate of C_M(u), which we call D_M(u), satisfies the recurrence with first coordinates only; for M = m it is the D_m of the statement.

**Lemma 2.** C_M(u) < C_M(u+1) for u >= 0.

*Proof.* Induction on u. It is clear for u+1 < M, and for u+1 = M since D_M(M) = 2. Let u >= M and let i attain the minimum for u+1. By induction C_M(u+1) = C_M(u+1-i) + C_M(u+1-M+i) > C_M(u-i) + C_M(u-M+i) >= C_M(u). QED

**Lemma 3.** Let s_0, a, b >= 0 be integers and write C = C_M.

(a) If a+b <= M-2, then C(s_0+a) + C(s_0+b) >= C(s_0+a+b+1), and the inequality is strict if a+b < M-2 or s_0+a+b+1 < M.

(b) If a+b <= M-1, then C(s_0+a) + C(s_0+b) > C(s_0+a+b).

*Proof.* (a) Let w = s_0+a+b+1. If w < M the first coordinates are at least 2 and equal to 1. If w >= M, use (2.1) with the index b+1 in [1,M-1]: C(w) <= C(s_0+a) + C(w-M+b+1), where w-M+b+1 = s_0 + b - (M-2-a-b) <= s_0+b. Use Lemma 2. (b) If b = 0 this is C(s_0) > (0,0); the case a = 0 is the same. If a,b >= 1, then by Lemma 2 and (a) C(s_0+a)+C(s_0+b) > C(s_0+a)+C(s_0+b-1) >= C(s_0+a+b). QED

**Lemma 4.** Let s_0 >= 0, 1 <= N <= M, l >= 2, let a_1,...,a_l be integers in [0,M-1], and Sigma = sum C_M(s_0+a_i).

(a) If sum a_i >= N, then Sigma >= C_M(s_0+N). Equality implies N = M, l = 2 and a_1+a_2 = M.

(b) If l >= 3 and sum a_i >= N-1, then Sigma >= C_M(s_0+N). If M is odd, equality implies M = N = 3, l = 3 and s_0 >= 1.

*Proof.* (a) By Lemma 2 we may lower offsets until sum a_i = N; if anything is lowered, Sigma drops strictly. If l >= 3, let a,b be the two smallest offsets. The largest offset is >= 1 as N >= 1, so a+b <= N-1 <= M-1, and replacing a,b by the one offset a+b lowers Sigma strictly by Lemma 3(b), keeping the sum N. Repeat until l = 2. If then N <= M-1, Lemma 3(b) gives strict inequality. If N = M, then both offsets lie in [1,M-1], and (2.1) applies.

(b) Lower offsets until sum a_i = N-1. Let a <= b be the two smallest and g the largest offset. If N >= 2 then g >= 1 and a+b <= N-2 <= M-2; if N = 1 then a = b = 0 and a+b <= M-2. By Lemma 3(a) Sigma does not increase if a,b are replaced by the one offset a+b+1 <= M-1. Now there are l-1 >= 2 offsets of sum N, and (a) applies. Equality requires, by (a), N = M and l = 3, and by Lemma 3(a) a+b = M-2 and s_0+a+b+1 >= M. Then g = N-1-(a+b) = 1, so a+b <= 2 and M <= 4. For odd M this gives M = 3, a+b = 1, s_0+2 >= 3. QED

## 3. The profile bound; Parts 1 and 2

Let eps in {0,1}. Give the letter eta_j the *cost* (1,j+eps), and a word in the eta_j the sum of the costs of its letters. This grades A and A_L by Z^2. For f != 0 let v_eps(f) be the least cost at which f has a nonzero homogeneous component, and v_eps(0) = infinity, where infinity exceeds everything and absorbs sums. Then v_eps(f+g) >= min(v_eps(f),v_eps(g)) and v_eps(fg) >= v_eps(f)+v_eps(g). The first coordinate of v_eps(f) is deg f.

**Proposition 5.** Let L >= 1. For all t >= 0 and 0 <= j <= n-1, in A_L:

(a) v_e(Delta^j Z_t) >= C_m(t+e+j);

(b) if p = 2 and 4 divides s, then also v_0(Delta^j Z_t) >= C_n(t+j).

*Proof.* Induction on t. For t = 0, Delta^j Z_0 = eta_j has cost (1,j+e) = C_m(e+j) in (a), as e+j < m, and cost (1,j) = C_n(j) in (b). Suppose the claim holds for t. By (1.3) and the Leibniz rule, Delta^j Z_(t+1) is a combination of

- linear terms Delta^(i+j) Z_t with i >= 1 (as gamma(0) = 0). They vanish if i+j >= n; otherwise their cost is >= C_m(t+e+j+i) >= C_m(t+1+e+j), and similarly in (b);
- products of l >= 2 factors Delta^(a_i) Z_t with 0 <= a_i <= n-1, where sum a_i >= j+1 if they come from a term that is not pure, and sum a_i >= j if they come from a pure term. A pure term has l >= p, and l >= 4 in (b).

*(a), p odd.* Here e = 0, m = n. Apply Lemma 4 with M = n, s_0 = t, N = j+1 <= n: part (a) of the lemma to the terms that are not pure, part (b) to the pure ones, which have l >= 3. All costs are >= C_n(t+j+1).

*(a), p = 2.* Here e = 1, m = n+1. The product has cost >= sum C_m(t+b_i) with b_i = a_i+1 in [1,m-1], and sum b_i >= j+l >= j+2. Apply Lemma 4(a) with M = m, s_0 = t, N = j+2 <= m. The cost is >= C_m(t+j+2).

*(b).* Apply Lemma 4 with M = n, s_0 = t, N = j+1, part (a) to the terms that are not pure and part (b) to the pure ones. QED

We record when equality is possible in this proof.

(3.1) In (a), a term of Delta^j Z_(t+1) can contribute at cost exactly C_m(t+1+e+j) only in these cases: the linear term with i = 1, j <= n-2; for p = 2, products with j = n-1, l = 2, a_1+a_2 = n-1; for p odd, products with j = n-1, l = 2, a_1+a_2 = n; and, only if p = n = 3, 9 does not divide s, and t >= 1, further products with j = n-1 = 2, l = 3.

Indeed, linear terms with i >= 2 have larger cost by Lemma 2, and the rest is the equality statement in Lemma 4 (for p = 2, N = m means j = n-1, and a_1+a_2 = b_1+b_2-2 = n-1). For the last case, equality in Lemma 4(b) needs n = 3 and l = 3, so the pure term has a nonzero coefficient binom(s,3), which excludes 9 | s.

**Growth of D_m.** Recall h = (m-1)/2. The function x^(h+1)-x-1 is -1 at x = 1, has derivative >= h > 0 for x >= 1 and tends to infinity, so lambda = lambda_m exists and is unique. We have

(3.2) lambda^(-h) + lambda^(-h-1) = 1, and lambda^(u-m+1) <= D_m(u) <= lambda^u for u >= 0.

Both bounds hold for u < m. For u >= m, by induction and the index i = h, D_m(u) <= lambda^u (lambda^(-h)+lambda^(-h-1)) = lambda^u; and D_m(u-i)+D_m(u-m+i) >= lambda^(u-m+1)(lambda^(-i)+lambda^(-(m-i))) >= lambda^(u-m+1), since by convexity and symmetry about m/2 the bracket is least, over 1 <= i <= h, at i = h.

**Proof of Parts 1 and 2.** By (3.2) D_m is unbounded, so tau_p(r,n) is finite. By Lemma 2 D_m is nondecreasing. For t >= tau_p(r,n), Proposition 5(a) with j = 0 gives deg Z_t >= D_m(t+e) > r. By Lemma 1, T_W(r,n) <= tau_p(r,n). For the general statement, let G, I, r be as in Part 2 of the target. As G is a finite p-group and K has characteristic p, I is nilpotent; let I^(L+1) = 0 with L >= r. For a configuration x in G the map X_i -> x_i - 1 defines a homomorphism from A_L to K[G], sending g_t to F_W^t(x)_0. For t >= tau_p(r,n), deg Z_t > r, so F_W^t(x)_0 - 1 lies in I^(r+1) and F_W^t(x)_0 is the identity. Apply this to the shifts of x. QED

## 4. The lowest components

For f with v_e(f) >= (d,w), the *component of f at* (d,w) is its homogeneous part of that cost, possibly 0. For t >= 0 and 0 <= j <= n-1 let a_(t,j) be the component of Delta^j Z_t at C_m(t+e+j). For f,g with v_e(f) >= beta, v_e(g) >= beta', the component of fg at beta+beta' is the product of those of f and g.

**Lemma 6.** Let t >= 0.

(a) a_(t+1,j) = c a_(t,j+1) for 0 <= j <= n-2.

(b) Let p be odd, and if p = n = 3 suppose that 9 divides s or t = 0. Then a_(t+1,n-1) = A * sum (-1)^i a_(t,i) a_(t,n-i), over the i in [1,n-1] with C_n(t+i)+C_n(t+n-i) = C_n(t+n).

(c) Let p = 2. Then a_(t+1,n-1) = binom(s,2) * sum a_(t,i-1) a_(t,n-i), over the i in [1,n] with C_m(t+i)+C_m(t+m-i) = C_m(t+m).

*Proof.* (a) is (3.1) and (1.5). For (b), by (3.1) only products with l = 2 and a_1+a_2 = n matter. A pure term has l >= 3, so they come from gamma(0,1) Z_t Delta Z_t + gamma(1,0) Delta Z_t Z_t; the other terms with l = 2 have j_1+j_2 >= 2 and give a_1+a_2 >= n+1. By the Leibniz rule, (1.2) and Delta^n = 0,

(4.1) the products with a_1+a_2 = n are gamma(0,1) sum_(i=1)^(n-1) (-1)^i Delta^i(Z_t) Delta^(n-i)(Z_t) + gamma(1,0) sum_(i=1)^(n-1) (-1)^(i-1) Delta^i(Z_t) Delta^(n-i)(Z_t) = A sum_(i=1)^(n-1) (-1)^i Delta^i(Z_t) Delta^(n-i)(Z_t),

using (1.6). By Proposition 5 the i-th product has cost >= C_n(t+i)+C_n(t+n-i) >= C_n(t+n), and its component at C_n(t+n) is the product of components if equality holds, and is 0 otherwise. For (c), by (3.1) only a_1+a_2 = n-1 matters, which requires the pure term binom(s,2) Z_t Z_t. By (1.2) it gives binom(s,2) sum_(i=1)^n Delta^(i-1)(Z_t) Delta^(n-i)(Z_t), of costs >= C_m(t+i)+C_m(t+1+n-i), and m = n+1. QED

For u >= m let M(u) be the nonempty set of i in {1,...,h} attaining the minimum in the definition of C_m(u). By symmetry,

(4.2) equality holds in (2.1) (M = m) if and only if min(i,m-i) is in M(u).

**Proposition 7.** Let W be full, and if p = n = 3 let 9 divide s. Define elements l_u of A for u >= e by l_u = eta_(u-e) for e <= u < m, and

l_u = omega_u * sum over i in M(u) of (-1)^i [l_(u-m+i), l_(u-i)] for u >= m,

where omega_u = A c^(u-m-1) for p odd and omega_u = 1 for p = 2. Then a_(t,j) is the image of c^t l_(t+e+j) in A_L, for all t >= 0 and 0 <= j <= n-1.

*Proof.* c is not 0 in K, so omega_u is a well-defined nonzero element of K. Use induction on t. For t = 0, a_(0,j) = eta_j = l_(e+j). For j <= n-2, a_(t+1,j) = c a_(t,j+1) = c^(t+1) l_(t+1+e+j). Let j = n-1 and u = t+m = (t+1)+e+(n-1).

*p odd.* By Lemma 6(b) and (4.2), a_(t+1,n-1) = A c^(2t) times the sum of (-1)^i l_(t+i) l_(t+n-i) over the i in [1,n-1] with min(i,n-i) in M(u). As n is odd, the terms i and n-i (i in M(u), i <= h < n-i) add up to (-1)^i [l_(t+i), l_(t+n-i)] = (-1)^i [l_(u-m+i), l_(u-i)]. So a_(t+1,n-1) = A c^(2t) omega_u^(-1) l_u = c^(t+1) l_u, as omega_u = A c^(t-1).

*p = 2.* Here c = 1 and binom(s,2) = 1 in K, as s leaves the remainder 2 on division by 4. By Lemma 6(c), a_(t+1,n-1) is the sum of l_(t+i) l_(t+m-i) over the i in [1,m-1] with min(i,m-i) in M(u). As m is odd, i and m-i are distinct, and we get the sum of [l_(u-m+i), l_(u-i)] over M(u). Signs do not matter. QED

## 5. The components do not vanish

**Proposition 8.** l_u != 0 for every u >= e.

The argument works for all nonzero coefficients omega_u. This section uses only the definition of l_u with omega_u != 0. Costs are taken with eps = e, so eta_(u-e) has cost (1,u). By induction l_u is homogeneous of cost C(u) := C_m(u), or zero.

**Lemma 9 (second children).** Let u >= m, i in M(u), and u-i >= m. Then every i' in M(u-i) satisfies i' <= 2i.

*Proof.* Suppose i' > 2i. Put a = u-i-i', b = u-i-m+i', d = u-m+i. Then C(u) = C(a)+C(b)+C(d). Let w = u-m+i+i'. As 2 <= i+i' <= 2h = m-1, (2.1) gives C(u) <= C(a)+C(w). We show C(w) < C(b)+C(d), a contradiction. If w < m, compare first coordinates: 1 < 2. If w >= m, then 2i < i' <= h, and (2.1) with index 2i gives C(w) <= C(w-2i)+C(w-m+2i). Here w-2i = b, and w-m+2i = d+(2i+i'-m) with 2i+i' < 2i' <= 2h < m, so C(w-m+2i) < C(d) by Lemma 2. QED

Call a linear subspace V of A *free* if the natural map from the tensor algebra T(V) to A is injective, and *homogeneous* if it is spanned by homogeneous elements.

**Lemma 10 (elimination).** Let V be a free homogeneous subspace of A, 0 != a in V homogeneous, and V' a homogeneous subspace with V = Ka + V' and a not in V'. Let V'' = sum_(k>=0) ad(a)^k V'. Then V'' is free and homogeneous, ad(a) maps V'' injectively into V'', and ad(a)V'' intersects V' only in 0.

*Proof.* Let U be the direct sum of copies V'_k of V' for k >= 0, and write (x,k) for the copy of x in V'_k. Let B = T(U) and let partial be the derivation of B with partial(x,k) = (x,k+1). Let B[a;partial] be the Ore extension, a free left B-module on the powers of a, with ab - ba = partial(b) for b in B. As T(V) is free on a and a basis of V', there is an algebra map alpha: T(V) -> B[a;partial] with alpha(a) = a and alpha(x) = (x,0) for x in V'. Let beta: B -> T(V) be the algebra map with beta(x,k) = ad(a)^k(x). Then alpha(beta(x,k)) = partial^k(x,0) = (x,k), so beta is injective. Composing with the injection T(V) -> A we get an injective algebra map T(U) -> A which carries U onto V''. So V'' is free and U -> V'' is a linear isomorphism, under which ad(a) corresponds to (x,k) -> (x,k+1). This map is injective and its image meets V'_0 only in 0. V'' is homogeneous since a and V' are. QED

For u >= m let q(u) = u-m+max M(u), and for e <= u < m let q(u) = e-1. Always q(u) < u.

**Claim.** There are free homogeneous subspaces V_e, V_(e+1), ... of A such that for every u >= e:

- (i) l_u != 0;
- (ii) l_u is in V_d for every integer d with q(u) < d <= u;
- (iii) V_(u+1) = sum_(k>=0) ad(l_u)^k V'_u, for a homogeneous subspace V'_u with V_u = K l_u + V'_u and l_u not in V'_u.

*Proof.* Let V_e be the span of all eta_j; it is free and homogeneous. We prove (i) and (ii) by strong induction on u and then define V_(u+1) by (iii): this is possible because l_u is a nonzero homogeneous element of V_u, by (i) and by (ii) with d = u, and V_(u+1) is free and homogeneous by Lemma 10. So at step u the spaces V_e,...,V_u are defined and (i)-(iii) hold for smaller indices. Let e <= d < u.

*Fact A.* If f in V_d is homogeneous of cost C(u) (or zero), then f is in V'_d, hence in V_(d+1), and, repeating, in V_(d') for d <= d' <= u. Indeed V_d and V'_d are homogeneous, V_d = K l_d + V'_d, and l_d has cost C(d) != C(u) by Lemma 2; so V_d and V'_d have the same component at cost C(u). Moreover V'_d is contained in V_(d+1) (the term k = 0).

*Fact B.* By Lemma 10, ad(l_d) maps V_(d+1) injectively into V_(d+1), and ad(l_d)V_(d+1) meets V'_d only in 0.

*Case e <= u < m.* l_u = eta_(u-e) != 0 is in V_e, of cost C(u). Fact A gives (ii).

*Case u >= m.* For i in M(u) put d_i = u-m+i and w_i = u-i, so 1 <= d_i < w_i < u because i <= h < m-i. We claim q(w_i) <= d_i. If w_i < m, then q(w_i) = e-1 <= 0 < d_i. If w_i >= m, Lemma 9 gives max M(w_i) <= 2i, so q(w_i) <= u-i-m+2i = d_i. By (ii) for w_i, l_(w_i) is in V_(d_i+1). By Fact B, B_i := [l_(d_i), l_(w_i)] = ad(l_(d_i))(l_(w_i)) is in V_(d_i+1), and it is not 0 because l_(w_i) != 0. It is homogeneous of cost C(d_i)+C(w_i) = C(u). By Fact A, B_i is in V_d for d_i < d <= u. As d_i <= q(u) for all i in M(u), the combination l_u = omega_u sum (-1)^i B_i is in V_d for q(u) < d <= u. This is (ii).

For (i), let j = max M(u) and d = d_j = q(u). For i in M(u), i < j, we have d_i < d, so B_i is in V_d, and by Fact A in V'_d. But B_j is a nonzero element of ad(l_d)V_(d+1), which meets V'_d only in 0. So (-1)^j B_j is not the negative of the sum of the other terms, and l_u != 0. QED

This proves Proposition 8.

**Proof of (iii) => (i) in Part 3.** Let W be full, with 9 | s if p = n = 3. Let t >= 0 and L >= D_m(t+e). By Proposition 5, v_e(Z_t) >= C_m(t+e), and by Propositions 7 and 8 the component of Z_t at this cost is c^t l_(t+e) != 0 (it has degree D_m(t+e) <= L, so it survives in A_L). Hence

(5.1) deg Z_t = D_m(t+e) for all t >= 0.

By Lemma 1, T_W(r,n) = tau_p(r,n) for every r >= 1. (i) => (ii) is trivial.

## 6. One small group detects words that are not full

We prove (ii) => (iii) in contrapositive form, together with the values of tau_p. Let W be not full, and put t_0 = tau_p(r_0,n) - 1. We show deg Z_(t_0) > r_0. Then T_W(r_0,n) <= t_0 < tau_p(r_0,n) by Lemma 1.

**Fact C.** g_t is in the group generated by the elements 1+X_i of A_L. The homomorphism A_L -> K[X]/(X^(L+1)) with X_0 -> X and X_i -> 0 for i != 0 sends g_t to (1+X)^a for an integer a. So the coefficient of X_0^d in Z_t is binom(a,d) mod p, for 1 <= d <= L.

**p odd, r_0 = 2.** For n <= u <= 2n-2, a pair (u-i,u-n+i) has sum 2u-n. The value D_n is 1 exactly at indices <= n-1. So D_n(u) = 2 exactly if u >= n and u = i + x, u-n+i = y with x,y <= n-1 for some i in [1,h]. For u = 3h (note n = 2h+1, and 3h >= n) take i = h: the pair is (2h, h-1+h) = (n-1,n-2). For u = 3h+1 the sum is 6h+2-n = 2n-1 > 2(n-1), so D_n(3h+1) >= 3. Hence tau_p(2,n) = 3h+1 = (3n-1)/2 and t_0 = 3h. Moreover C_n(t_0) = (2,2n-3), since every pair with both indices <= n-1 has second coordinates adding up to 2t_0-n = 2n-3.

Take L = 2. By Lemma 6(a), applied n-1 = 2h times, a_(t_0,0) = c^(2h) a_(h,2h). As h >= 1, Lemma 6(b) applies to a_(h,n-1) with t = h-1 (if n = 3 then t = 0), and it says that a_(h,n-1) is a multiple of A. As W is not full, c = 0 or A = 0 in K. So a_(t_0,0) = 0, and v_0(Z_(t_0)) > (2,2n-3). Words of degree 2 have cost at most (2,2n-2), attained only by eta_(n-1)^2. So in A_2, Z_(t_0) = b eta_(n-1)^2 with b in K. By (1.2), b is the coefficient of X_0^2 and the coefficient of X_0 is 0. In Fact C, a = 0 mod p, so b = binom(a,2) = 0 mod p, as p is odd. So deg Z_(t_0) > 2.

**p = 2, r_0 = 3; the value of tau_2(3,n).** For n = 2, D_3 takes the values 1,1,1,2,3,5 at 0,...,5, so tau_2(3,2) = 4. Let n >= 4, so m = n+1 and 4 divides n. D_m is 1 exactly at indices <= n. If D_m(x) = 2, both indices of a pair for x are <= n, so 2x-m <= 2n and x <= 3n/2 (x is an integer and n is even). For x = 3n/2 the index i = n/2 gives the pair (n,n-1), so D_m(3n/2) = 2. For x = 7n/4 the index i = n/4 gives the pair (3n/2, n-1), so D_m(7n/4) <= 3. For x = 7n/4+1 a pair has sum 2x-m = 5n/2+1. If D_m(x) <= 3, one index is <= n and the other is <= 3n/2, with sum <= 5n/2, a contradiction. So D_m(7n/4+1) >= 4, and tau_2(3,n) = 7n/4. Hence t_0 = 7n/4-1 for n >= 4 and t_0 = 3 for n = 2.

**p = 2, c even.** Take L = 3. Let f = sum_(i>=1) gamma(i) Delta^i be the linear part of (1.3). As gamma(1) = c = 0, f is a multiple of Delta^2 (a polynomial in Delta). Modulo words of length >= 2, Z_(t+1) = f(Z_t), so Z_(n/2) = f^(n/2)(X_0) = 0 modulo such words, since Delta^n = 0. So deg Z_(n/2) >= 2. If deg Z_t >= 2, then products of l >= 2 factors Delta^(a)Z_t vanish in A_3, so Z_(t+1) = f(Z_t) in A_3, and again deg Z_(t+1) >= 2. So Z_n = f^(n/2)(Z_(n/2)) = 0 in A_3, because Delta^n = 0 on A_3. Thus deg Z_n > 3, and it stays so. As n <= t_0 (3n/4 >= 1 for n >= 4, and 2 <= 3 for n = 2), deg Z_(t_0) > 3.

**p = 2, 4 divides s.** (As W is not full and s is even, c is even or 4 divides s, so this is the last case.) Take L = 3 and use Proposition 5(b): v_0(Z_(t_0)) >= C_n(t_0). If n = 2, D_2(2) = 2D_2(1) = 2 and D_2(3) = 2D_2(2) = 4, so deg Z_3 >= 4. Let n >= 4. D_n is 1 exactly at indices <= n-1. If D_n(x) = 2, a pair for x has both indices <= n-1, so 2x-n <= 2n-2, x <= 3n/2-1, and if x = 3n/2-1 both indices are n-1 and C_n(x) = (2,2n-2). A pair for t_0 = 7n/4-1 has sum 2t_0-n = 5n/2-2 > 2n-2, so D_n(t_0) >= 3. If D_n(t_0) = 3, a minimizing pair has one index <= n-1 and the other <= 3n/2-1, of D_n-values 1 and 2; as the sum is 5n/2-2, the indices are n-1 and 3n/2-1, and C_n(t_0) = (1,n-1)+(2,2n-2) = (3,3n-3). If D_n(t_0) >= 4 we are done. Otherwise v_0(Z_(t_0)) >= (3,3n-3). Words of degree 3 have cost at most (3,3n-3), attained only by eta_(n-1)^3. So in A_3, Z_(t_0) = b eta_(n-1)^3 with b in K. By (1.2), b is the coefficient of X_0^3, and the coefficients of X_0 and X_0^2 are 0. In Fact C, a and binom(a,2) are even, so a = 4a' with an integer a', and binom(a,3) = 4a'(4a'-1)(2a'-1)*2/6 = 4a'(4a'-1)(2a'-1)/3 is even. So b = 0 and deg Z_(t_0) > 3.

This completes Part 3. QED

## 7. The gap in the rate (Part 4)

**Full words.** By (i) of Part 3, T = T_W(r,n) = tau_p(r,n). D_m(T+e) > r and (3.2) give lambda^(T+e) > r. Also D_m(e) = 1 <= r, so T >= 1 and D_m(T-1+e) <= r, which gives lambda^(T-n) <= r. So (log r)/log lambda - e < T <= n + (log r)/log lambda, and T/log r tends to 1/log lambda.

**Lemma 11.** Let p divide s, let nu be in (1,2] and theta in [1,2] real, such that

- (L) gamma(i) = 0 in K for every integer i with 1 <= i < theta;
- (Q) for every j in [0,n-1], in the expansion of Delta^j Z_(t+1) from (1.3) and the Leibniz rule (after possibly removing terms whose sum is identically 0), every product Delta^(a_1)(Z_t)...Delta^(a_l)(Z_t) with l >= 2 and all a_i <= n-1 satisfies nu^(a_1)+...+nu^(a_l) >= nu^(theta+j).

Then deg Delta^j Z_t >= nu^(theta t + j - n + 1) for all t >= 0 and 0 <= j <= n-1, and T_W(r,n) <= 1 + (log r + (n-1) log nu)/(theta log nu) for every r >= 1.

*Proof.* Induction on t, in A_L for any L. For t = 0, deg eta_j = 1 >= nu^(j-n+1). In the step, a linear term Delta^(i+j)Z_t with gamma(i) != 0 vanishes or has i+j <= n-1, i >= theta and degree >= nu^(theta t+i+j-n+1) >= nu^(theta(t+1)+j-n+1). A product has degree >= sum nu^(theta t+a_i-n+1) >= nu^(theta(t+1)+j-n+1) by (Q). For the last claim let T = T_W(r,n). T >= 1 since r >= 1, and deg Z_(T-1) <= r by Lemma 1. So nu^(theta(T-1)-n+1) <= r. QED

If (L), (Q) hold and nu^theta > lambda, the lemma gives limsup T_W(r,n)/log r <= 1/log(nu^theta) < 1/log lambda. So we must find such a pair (nu,theta) for every W that is not full (with 9 | s if p = n = 3).

By Section 1, the products in (Q) have sum a_i >= j+1, or are pure with sum a_i >= j and l >= p; if p is odd, then a pure term with l = 3 occurs only for p = 3 with 9 not dividing s, and then n >= 9.

**Lemma 12.** Let lambda = lambda_m, 0 <= j <= n-1, and let a_1,...,a_l be integers in [0,n-1] with sum Sigma. The strict inequality lambda^(a_1)+...+lambda^(a_l) > lambda^(j+1) holds in each of these cases.

- (a) p odd, l = 2, Sigma >= j+1, except if j = n-1 and Sigma = n.
- (b) p odd, l = 3, Sigma >= j+1; or p odd, l = 3, Sigma >= j, n >= 5; or p odd, l >= 4, Sigma >= j.
- (c) p = 2, l = 2, Sigma >= j, j <= n-2; or p = 2, l >= 3, Sigma >= j.

*Proof.* By the inequality of the means the left side is >= l lambda^(Sigma/l).

*Bounds on lambda.* From lambda^(h+1) = lambda+1 < 2 lambda, lambda^h < 2. For p odd (n = 2h+1) this is lambda^((n-1)/2) < 2, and for p = 2 (n = 2h) it is lambda^(n/2) < 2. For p odd we also claim

(7.1) lambda^n < 3^(3/2), and lambda^(2n+1) < 27 if n >= 5.

As x^((n+1)/2)-x-1 is negative for 1 <= x < lambda and positive beyond, it suffices that x^((n+1)/2) > x+1 at the point x > 1 in question. For x = 3^(3/(2n)) <= 3^(1/2) < 1.74, x^((n+1)/2) = 3^(3/4) x^(1/2) with 3^(3/4) > 2.27, and 2.27 y > y^2+1 for y = x^(1/2) in [1,1.32], since y^2-2.27y+1 is convex and negative at both ends (-0.27 and 1.7424-2.9964+1 < 0). For x = 3^(3/(2n+1)), n >= 5, so x <= 3^(3/11) < 1.35: x^((n+1)/2) = x^((2n+1)/4) x^(1/4) = 3^(3/4) x^(1/4) > 2.27 x^(1/4). With y = x^(1/4) in (1,1.08], y^4+1-2.27y is convex and negative at y = 1 (-0.27) and at y = 1.08 (1.3605-2.4516+1 < 0). This proves (7.1).

(a) If j <= n-2, it suffices that lambda^((j+1)/2) < 2, true as (j+1)/2 <= (n-1)/2. If j = n-1 and Sigma >= n+1, it suffices that 2 lambda^((n+1)/2) > lambda^n, that is lambda^((n-1)/2) < 2.

(b) l = 3, Sigma >= j+1: it suffices that lambda^(2(j+1)/3) < 3, and lambda^(2n/3) < 3 by (7.1). l = 3, Sigma >= j, n >= 5: it suffices that lambda^(1+2j/3) < 3, and lambda^((2n+1)/3) < 3 by (7.1). l >= 4, Sigma >= j: it suffices that lambda^(1+j(1-1/l)) < l for j = n-1. For l >= 6 the left side is at most lambda^n < 5.2 < l. For l = 4 the exponent is (3n+1)/4 <= (5/6)n, as n >= 3, so the left side is < 3^(5/4) < 3.95. For l = 5 it is (4n+1)/5 <= (13/15)n, so the left side is < 3^(13/10) < 4.18.

(c) l = 2, Sigma >= j, j <= n-2: it suffices that lambda^(1+j/2) < 2, true as 1+j/2 <= n/2. l >= 4: it suffices that lambda^(1+j(1-1/l)) < l, and the left side is at most lambda^n < 4. l = 3: it suffices that lambda^((2n+1)/3) < 3. For n >= 4, (2n+1)/3 <= 3n/4, and lambda^(3n/4) < 2^(3/2) < 3. For n = 2, lambda_3 is the golden ratio, lambda < 1.62, and lambda^(5/3) < lambda^2 = lambda+1 < 3. QED

*Continuity.* For nu, theta in [1,2], nu^(theta+j) <= 2^(n+1), so the inequality in (Q) holds automatically if l >= 2^(n+1). So (Q) involves only finitely many lists (j;a_1,...,a_l), and for each list where Lemma 12 applies, the inequality in (Q) holds for all (nu,theta) in a neighbourhood of (lambda,1). (Note 1 < lambda < 2, as lambda^2 <= lambda^(h+1) = lambda+1.) So there is one neighbourhood for all of these lists.

*Case 1: c = 0 in K.* Then gamma(1) = 0 and (L) holds for all theta <= 2. Put rho(nu) = nu^(-h)+nu^(1-h). It is continuous and strictly decreasing for nu > 1 (h >= 1), and rho(lambda) = lambda by (3.2). For nu < lambda close to lambda, define theta by nu^theta = rho(nu). Since rho(nu) > lambda > nu, theta > 1, and theta tends to 1 as nu tends to lambda. By Lemma 12 and continuity, (Q) holds for nu close to lambda, except possibly for the lists not covered by Lemma 12: j = n-1, l = 2 and Sigma = n (p odd), or j = n-1, l = 2 and Sigma >= n-1 (p = 2). For p odd, nu^(a_1)+nu^(a_2) with a_1+a_2 = n is least for {a_1,a_2} = {h,h+1}, by convexity, with value nu^h+nu^(h+1) = nu^(2h) rho(nu) = nu^(n-1+theta). For p = 2 we may lower the offsets to Sigma = n-1 = 2h-1; the least value is nu^(h-1)+nu^h = nu^(2h-1) rho(nu) = nu^(n-1+theta). So (Q) holds, and nu^theta = rho(nu) > lambda.

*Case 2: p odd and A = 0 in K.* Take theta = 1; (L) is empty. By (4.1), whose derivation is valid for every t and uses only Delta^n = 0, the products with j = n-1, l = 2, Sigma = n have the sum 0 and can be removed. All other lists are covered by Lemma 12, so by continuity (Q) holds for some nu > lambda.

*Case 3: p = 2 and 4 divides s.* Take theta = 1 and nu = 2^(2/n), which lies in (1,2]. Now pure terms have l >= 4. We check (Q) directly with the inequality of the means. If l = 2, Sigma >= j+1, and 2 nu^((j+1)/2) >= nu^(j+1) because nu^((j+1)/2) <= nu^(n/2) = 2. If l = 3, Sigma >= j+1, and nu^(2(j+1)/3) <= 2^(4/3) < 3. If l >= 4, Sigma >= j, and nu^(1+j(1-1/l)) <= nu^n = 4 <= l. So (Q) holds. Also lambda < 2^(2/n) = nu, since lambda^(n/2) < 2.

A word with p | s that is not full falls under one of the three cases. This proves Part 4. QED

## 8. Part 5

Let p = 2 and 4 | s. Case 3 above and Lemma 11 with theta = 1, nu = 2^(2/n) give T_W(r,n) <= 1 + (n-1) + (log r)/(log nu) = n + (n/2) log_2 r.

Let c also be odd. Let a = floor(log_2 r)+1, so 2^(a-1) <= r. Let E = E_(1,2)+...+E_(r,r+1) and g = 1+E in U_(r+1)(F_2). Then g^(2^(a-1)) = 1+E^(2^(a-1)) != 1, so g has order 2^b with b >= a. Consider configurations x_i = g^(v_i) with v in (Z/2^bZ)^n. On these, F_W acts as v -> phi(S)v, where (Sv)_i = v_(i+1) and phi(x) = sum_h eps_h x^(i_h) in Z[x]. Let t = T_W(r,n). Then phi(S)^t = 0 on (Z/2^bZ)^n; applying this to the vector with one entry 1 and all others 0, we see that phi(x)^t is in 2^b Z[x] + (x^n-1)Z[x]. Let zeta be a primitive n-th root of unity (n = 2^k; zeta = -1 if n = 2) and pi = zeta-1. In Z[zeta], phi(zeta)^t is divisible by 2^b. In this ring pi generates the unique prime ideal over 2, and 2 is a unit times pi^(n/2). (The norm of pi is, up to sign, the value at 1 of the minimal polynomial x^(n/2)+1 of zeta, that is 2, and the conjugates of pi are associates of pi.) Now phi(zeta) = phi(1) + phi'(1) pi + (a multiple of pi^2) = s + c pi + (a multiple of pi^2). As 4 | s, s is divisible by pi^n, hence by pi^2; and c is odd. So phi(zeta) is divisible by pi exactly once. Hence t >= b n/2 >= a n/2 = (n/2)(floor(log_2 r)+1). QED

## 9. Part 6 and the corollary

*First example.* Let p = n = 3 and W = y_0 y_1 y_1. Then s = 3, c = 0+1+1 = 2, A = (1-0)+(1-0)+(1-1) = 2, so W is full. The values D_3(0),...,D_3(6) are 1,1,1,2,3,5,8, so tau_3(5,3) = 6. We computed the elements Z_0,...,Z_5 of A_5 exactly (each has 3+9+27+81+243 = 363 coefficients in F_3) from g_(t+1) = g_t S(g_t) S(g_t). The result is

deg Z_0, ..., deg Z_4 = 1, 1, 1, 2, 3, and Z_5 = 0 in A_5.

By Lemma 1, T_W(5,3) = 5. This is a finite exact computation with integers modulo 3; `verify.py` carries it out. The same degrees and Lemma 1 give T_W(2,3) = 4, and D_3(3) = 2, D_3(4) = 3 give tau_3(2,3) = 4. So for this word, with s = 3 not divisible by 9, statements (ii) and (iii) of Part 3 hold and statement (i) fails. The cause is visible in (3.1): for n = 3 and 9 not dividing s, the pure cubic term reaches the same cost as the commutator, and here it cancels it.

*Second example.* Let p = n = 2 and W = y_0^(-1) y_1. Then s = 0, c = 1. If x = (x_0,x_1) and b = x_0^(-1)x_1, then F_W(x) = (b,b^(-1)), F_W^2(x) = (b^(-2),b^2), F_W^3(x) = (b^4,b^(-4)). In U_3(F_2) there is an element of order 4, namely 1+E_(1,2)+E_(2,3), and every element has order dividing 4. In U_4(F_2) every element also has order dividing 4, since N^4 = 0 for strictly upper triangular 4-by-4 matrices N. Taking x_0 = 1 and x_1 = b of order 4 we see that F_W^2(x) is not the all-identity configuration. So T_W(2,2) = T_W(3,2) = 3. As D_3 takes the values 1,1,1,2,3,5, tau_2(2,2) = 3 and tau_2(3,2) = 4.

*Corollary.* For W = y_0^a y_1^b, s = a+b and c = b, and A = ab, since pairs of letters with the same index contribute 0 and each of the |a||b| pairs (y_0,y_1) contributes the product of the two signs. Let p be odd and p | a+b. Then p divides b if and only if it divides a, so W is full if and only if p does not divide a. The additional assumption in Part 3 is needed only for p = n = 3. Let p = 2 and a+b even. Then b is odd if and only if a is, so W is full if and only if a and b are odd and a+b leaves the remainder 2 on division by 4. Apply Part 3. For x_i x_(i+1) with p = 2, a = b = 1. For x_i^(-1) x_(i+1) with p odd, a = -1, b = 1 and a+b = 0. Both words are full. QED

## 10. On computation

Apart from the first example in Section 9, the proof does not depend on computation. `verify.py` checks the first example. It also samples the other statements and the supporting inequalities over finite ranges that its source specifies, and prints aggregate counts and selected results.
