# Statement

## Setting

Let p be a prime, k >= 1 an integer, and n = p^k. Let F_p be the field with p elements. For an integer r >= 1 let U_(r+1)(F_p) be the group, under matrix multiplication, of the upper triangular (r+1)-by-(r+1) matrices over F_p with all diagonal entries equal to 1.

**Words and rules.** A *word* W is a finite sequence of pairs (i_1,eps_1), ..., (i_q,eps_q), where q >= 0 is an integer, every i_h is an integer >= 0, and every eps_h is 1 or -1. We also write W = y_(i_1)^(eps_1) ... y_(i_q)^(eps_q). The word need not be reduced, and q = 0 (the empty word) is allowed. For a group G and a configuration x = (x_i), i in Z/nZ, with all x_i in G, put

F_W(x)_i = x_(i+i_1)^(eps_1) x_(i+i_2)^(eps_2) ... x_(i+i_q)^(eps_q) for every i in Z/nZ,

the product being taken in this order, with indices modulo n, and equal to the identity of G if q = 0. All sites are updated simultaneously. F_W^t is the t-fold iterate, and F_W^0 is the identity map. The *all-identity configuration* has the identity of G at every site.

For an integer r >= 1 let T_W(r,n) be the least integer t >= 0 such that F_W^t(x) is the all-identity configuration for every configuration x with entries in U_(r+1)(F_p), and T_W(r,n) = infinity if there is no such t.

**Three integers attached to W.** (Empty sums are 0.)

- s(W) = sum over 1 <= h <= q of eps_h;
- c(W) = sum over 1 <= h <= q of eps_h i_h;
- A(W) = sum over 1 <= h < h' <= q of eps_h eps_h' (i_h' - i_h).

**The recurrence.** Put e = 1 if p = 2 and e = 0 if p is odd, and m = n + e. So m is odd and m >= 3. For integers u >= 0 let

- D_m(u) = 1 if u < m;
- D_m(u) = min over integers i with 1 <= i <= (m-1)/2 of ( D_m(u-i) + D_m(u-m+i) ) if u >= m.

For an integer r >= 1 let tau_p(r,n) = min{ integer t >= 0 : D_m(t+e) > r }. Let lambda_m be the unique real number x > 1 with x^((m+1)/2) = x + 1. The function log is the natural logarithm and log_2 is the logarithm to base 2.

**Full words.** Call W *full* (for the prime p) if

- p is odd, p divides s(W), and p does not divide c(W) A(W); or
- p = 2, s(W) leaves the remainder 2 on division by 4, and c(W) is odd.

## Theorem

Let p be a prime, k >= 1 an integer, n = p^k, and let W be a word. The set defining tau_p(r,n) is nonempty for every integer r >= 1, and the following hold.

**1 (Extinction).** If p does not divide s(W), then T_W(r,n) = infinity for every integer r >= 1. If p divides s(W), then T_W(r,n) is finite for every integer r >= 1.

**2 (Universal bound).** If p divides s(W), then T_W(r,n) <= tau_p(r,n) for every integer r >= 1. More generally, let p divide s(W), let G be a finite p-group, let I be the augmentation ideal of the group algebra F_p[G] (the elements whose coefficients have sum 0), and let r >= 1 be an integer such that the identity is the only g in G with g - 1 in I^(r+1). Then F_W^t(x) is the all-identity configuration for every configuration x with entries in G and every integer t >= tau_p(r,n).

**3 (One small matrix group decides).** Let p divide s(W); if p = n = 3, assume in addition that 9 divides s(W). Put r_0 = 2 if p is odd and r_0 = 3 if p = 2. Then the following three statements are equivalent.

- (i) T_W(r,n) = tau_p(r,n) for every integer r >= 1.
- (ii) T_W(r_0,n) = tau_p(r_0,n).
- (iii) W is full.

Here tau_p(2,n) = (3n-1)/2 if p is odd; for p = 2, tau_2(3,n) = 7n/4 if n >= 4, and tau_2(3,2) = 4.

**4 (Gap in the rate).** Make the assumptions of part 3 on p, n and W, and keep p, n, W fixed. If W is full, then T_W(r,n)/log r tends to 1/log lambda_m as r tends to infinity. If W is not full, then the upper limit of T_W(r,n)/log r as r tends to infinity is strictly less than 1/log lambda_m.

**5 (Characteristic two, exponent sum divisible by 4).** Let p = 2 and let 4 divide s(W). Then T_W(r,n) <= n + (n/2) log_2 r for every integer r >= 1. If in addition c(W) is odd, then also T_W(r,n) >= (n/2)(floor(log_2 r) + 1) for every integer r >= 1.

**6 (Two sharpness examples).**

- For p = n = 3 and W = y_0 y_1 y_1 one has s(W) = 3, c(W) = 2, A(W) = 2, so W is full, but T_W(5,3) = 5 while tau_3(5,3) = 6. So the additional assumption in part 3 cannot be omitted.
- For p = n = 2 and W = y_0^(-1) y_1 one has T_W(2,2) = tau_2(2,2) = 3, but T_W(3,2) = 3 < 4 = tau_2(3,2). So for p = 2 the value r_0 = 3 in part 3 cannot be replaced by 2.

## Corollary (two-site power rules)

Let a and b be nonzero integers and let W be the word y_0^a y_1^b, that is, |a| letters y_0^(+1) or y_0^(-1) according to the sign of a, followed by |b| letters y_1^(+1) or y_1^(-1) according to the sign of b. So F_W(x)_i = x_i^a x_(i+1)^b.

- Let p be odd and let p divide a+b; if n = 3, let 9 divide a+b. Then T_W(r,n) = tau_p(r,n) for every integer r >= 1 if and only if p does not divide a.
- Let p = 2 and let a+b be even. Then T_W(r,n) = tau_2(r,n) for every integer r >= 1 if and only if a and b are odd and a+b leaves the remainder 2 on division by 4.

In particular, for every r >= 1, the rule x_i x_(i+1) for p = 2 and the rule x_i^(-1) x_(i+1) for odd p have extinction time exactly min{ integer t >= 0 : D_m(t+e) > r }.
