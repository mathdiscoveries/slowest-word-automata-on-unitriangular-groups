# Slowest word automata on unitriangular groups (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Let `p` be a prime, `n = p^k` with `k ≥ 1`, and let `W` be a word: a finite product of letters
`y_i` and their inverses. The rule of `W` acts on configurations on a ring of `n` sites with entries
in `U_(r+1)(F_p)`, the group of upper triangular `(r+1)`-by-`(r+1)` matrices over `F_p` with ones on
the diagonal: the new entry at the site `i` is the product of the entries at the sites `i + i_h`, or
their inverses, in the order of the word. The extinction time is the least number of steps after
which every start has become the all-identity configuration.

This package proves which rules have a finite extinction time, one bound `tau` for all of them, and
a criterion for equality. The bound comes from the recurrence `D_m`: `D_m(u) = 1` for `u < m`, and for
`u ≥ m` the minimum of `D_m(u - i) + D_m(u - m + i)` over `1 ≤ i ≤ (m - 1)/2`, with `m = n + 1` for
`p = 2` and `m = n` for odd `p`.

## What is proved

The library that `Solution.lean` imports proves all **13 of 13** theorems listed in
`comparator.json`, with no `sorry`, no `native_decide`, no external hypothesis, and only the axioms
`propext`, `Classical.choice` and `Quot.sound`. The placeholders in `Challenge.lean` are the
specification for the Palomar Comparator. All names stand in the namespace
`OneSmallMatrixGroupDecidesWordCellularAutomata`.

1. `recurrence_well_defined`: For p prime and n = p^k with k >= 1: the span m is odd and at least 3, D_m(u) = 1 for u < m, for u >= m the minimum in the recurrence is attained, tau_p(r,n) is the least element of its set for every r >= 0, and lambda_m is the one real x > 1 with x^((m+1)/2) = x + 1.
2. `part1_extinction`: For every word W and r >= 1: T_W(r,n) is infinite if p does not divide s(W), and finite if p divides s(W).
3. `part2_universal_bound`: If p divides s(W), then T_W(r,n) <= tau_p(r,n) for every r >= 1.
4. `part2_finite_p_groups`: If p divides s(W), G is a finite p-group and r >= 1 is such that only the identity g of G has g - 1 in I^(r+1), with I the augmentation ideal of F_p[G], then every configuration in G is erased after any t >= tau_p(r,n) steps.
5. `part3_one_group_decides`: If p divides s(W), and 9 divides s(W) when p = n = 3: equality T_W = tau_p for every r >= 1, equality for r_0 (3 for p = 2, 2 for odd p), and fullness of W are equivalent.
6. `part3_tau_values`: 2 tau_p(2,n) + 1 = 3n for odd p, 4 tau_2(3,n) = 7n for p = 2 and n >= 4, and tau_2(3,2) = 4.
7. `part4_rate_gap`: Under the assumptions of Part 3: T_W(r,n)/log r tends to 1/log lambda_m if W is full, and its upper limit is strictly less than 1/log lambda_m if W is not full.
8. `part5_four_divides`: For p = 2, n = 2^k with k >= 1, 4 dividing s(W) and r >= 1: T_W(r,n) is a natural number t with t <= n + (n/2) log_2 r, and t >= (n/2)(floor(log_2 r) + 1) if c(W) is odd.
9. `part6_example_three`: For p = n = 3 and y_0 y_1 y_1: s = 3, c = 2, A = 2, the word is full, T_W(5,3) = 5 and tau_3(5,3) = 6, so equality fails for some r >= 1.
10. `part6_example_two`: For p = n = 2 and y_0^(-1) y_1: 2 divides s, T_W(2,2) = tau_2(2,2) = 3, T_W(3,2) = 3 and tau_2(3,2) = 4, so equality fails for some r >= 1.
11. `corollary_two_site_power_rules`: For nonzero integers a, b the word y_0^a y_1^b gives the rule x_i^a x_(i+1)^b. For odd p dividing a + b, with 9 dividing a + b if n = 3, T_W = tau_p for every r >= 1 if and only if p does not divide a. For p = 2 and a + b even, this holds if and only if a and b are odd and a + b leaves remainder 2 mod 4.
12. `corollary_basic_rules`: For every r >= 1 the rule x_i x_(i+1) for p = 2 and the rule x_i^(-1) x_(i+1) for odd p have extinction time tau_p(r,n).
13. `word_automata_extinction_law`: Parts 1 to 5 in one statement, without the values of tau in Part 3, for every prime p, every k >= 1 and every word W.

Here `s(W)` is the sum of the exponents of `W`, `c(W)` the sum of the exponents times the indices,
and `A(W)` the sum of `eps_h eps_h' (i_h' - i_h)` over the pairs of positions `h < h'`. The word is
full if `p` is odd, `p` divides `s(W)` and does not divide `c(W) A(W)`, or if `p = 2`, `s(W)` leaves
the remainder 2 on division by 4 and `c(W)` is odd.

Fix `p`, `n = p^k` with `k ≥ 1`, and `W` with `p` dividing `s(W)`. Assume also that `9` divides
`s(W)` if `p = n = 3`. If `T_W(r,n) < tau_p(r,n)` for even one `r ≥ 1`, Parts 3 and 4 give
`limsup T_W(r,n)/log r < 1/log lambda_m` as `r` tends to infinity. In the case `p = 2`,
`4` dividing `s(W)` and `c(W)` odd, the two bounds in Part 5 imply that
`T_W(r,n)/log_2 r` tends to `n/2`.

When `p = n = 3` and `3` divides `s(W)` but `9` does not, the universal bound still holds.
Part 4 gives no rate in this case. For example, `y_0 y_1 y_1` is full but misses the bound
at `r = 5` (`part6_example_three`).

## Layout

- `Defs`: the definitions, the same text as in `Challenge.lean`.
- `MinPlus`: the lemmas on the min-plus recurrence and its refinement `cost`.
- `Shift`, `Expand`, `Engine`: differences of configurations, the expansion of one step of a rule, and `engine`, which carries bounds from one time to the next.
- `Paths`, `Upper`: path matrices and the bound for all words.
- `Elimination`, `Nonvanishing`, `Lower`: elimination in the free algebra, the lowest terms, and the lower bound for full words.
- `Growth`: the growth constant, the growth rate of `tau`, and the values of `tau`.
- `Powers`, `NotFull`: configurations of powers of one element, and words that are not full.
- `Rate`: the rate gap and Part 5.
- `Trees`, `TreeValues`, `Examples`: the computation for the first example, and both examples.
- `PowerWords`: the words of the corollary.
- `Main`: the 13 compared theorems.
- `CyclicTwo`, `Sanity`: tests of the definitions and witnesses for the hypotheses.
- `Verify`: the axioms of each declaration listed there.

These modules are in `OneSmallMatrixGroupDecidesWordCellularAutomata/`. [`lean-proof.md`](lean-proof.md) goes
through the written proof [`sources/proof.md`](sources/proof.md) and names the Lean theorem for each
step.

## Verification

```sh
lake build OneSmallMatrixGroupDecidesWordCellularAutomata Solution
lake env lean OneSmallMatrixGroupDecidesWordCellularAutomata/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/slowest-word-automata-on-unitriangular-groups

## Prior work

- Jean-Éric Pin, [Topologie p-adique sur les mots](https://doi.org/10.5802/jtnb.93), Journal de Théorie des Nombres de Bordeaux 5 (1993), 263-281, Théorème 6.1, p. 279. Théorème 6.1, which Pin credits to Berstel, Crochemore and Pin, has the Fibonacci bound for subword counts of Thue-Morse prefixes modulo 2. For p = 2, n = 2 and the word y_0 y_1 it gives the upper bound in part2_universal_bound and part2_finite_p_groups, and with it the finiteness in part1_extinction and one direction of corollary_basic_rules. The Lean proof is independent and covers all words and all n = p^k.
- Jean Berstel, Maxime Crochemore, Jean-Éric Pin, [Thue-Morse sequence and p-adic topology for the free monoid](https://doi.org/10.1016/0012-365X%2889%2990302-6), Discrete Mathematics 76 (1989), 89-94, doi:10.1016/0012-365X(89)90302-6. The origin of the bound for p = 2, n = 2 and the word y_0 y_1 in part2_universal_bound and part2_finite_p_groups, as quoted in Jean-Éric Pin, Topologie p-adique sur les mots, Théorème 6.1, p. 279. The original article was not read. Whether it also shows that the bound is sharp is not known to us.
- Jean-Éric Pin, [Profinite Methods in Automata Theory](https://doi.org/10.4230/LIPIcs.STACS.2009.1856), STACS 2009, Theorem 6.8. Theorem 6.8 states the p-adic convergence of a sequence of Thue-Morse prefixes, and the text after it gives explicit lengths, for p = 2 in terms of Fibonacci numbers. For p = 2 these lengths are powers of 2, so the convergence gives the finiteness in part1_extinction for p = 2, n = 2 and the word y_0 y_1. The theorem itself states no bound on the time. The Lean proof is independent.
- Valeriy Bulitko, [Reduction of behavior of additive cellular automata on groups](https://arxiv.org/abs/1004.4361), arXiv:1004.4361v1, Theorem 1 and Corollary 2. Theorem 1 computes the p-th power of an additive rule with values in F_p on an abelian p-normal group of sites (which includes every finite group Z/p^k Z), and Corollary 2 gives extinction in at most n = p^k steps on a finite commutative group of order p^k when the rule coefficients sum to zero in F_p. For a word W this condition means that p divides s(W). On the sites Z/p^k Z with k >= 1 this is the abelian case r = 1 of part2_universal_bound, where tau_p(1,n) = n. The Lean proof is independent.
- Kazushige Endo, [Extinction dynamics in cellular automata: extensions of additive systems and nonlinear constructions](https://doi.org/10.14495/jsiaml.18.29), JSIAM Letters 18 (2026), 29-32, Section 2.1. Section 2.1 shows that the sum of p consecutive entries modulo p on p^i sites reaches zero in at most p^i steps. For i >= 1 this is the abelian case r = 1 of part2_universal_bound, where tau_p(1, p^i) = p^i, for one rule: up to reversing the ring, that of the word y_0 y_1 ... y_(p-1). It also gives the finiteness in part1_extinction for this rule and r = 1. The Lean proof is independent. The article also treats further additive rules, and nonlinear ones conjugate to additive ones.
- Tasha Fellman, Dominic Klyve, [Existence of Cycles in Ducci's Four-Number Games with Modular Multiplication](https://doi.org/10.5281/zenodo.10160456), Integers 23 (2023), A86, Corollary 2 and Section 6. Cycles of the map (a, b, c, d) to (ab, bc, cd, da) modulo n. For p = 2, n = 4 and r = 1 the rule of the word y_0 y_1 has this form. Corollary 2 and the text after Theorem 12 state for an abelian group of exponent 2^e that every start reaches the identity after at most 1 + 3e steps. For the group of order 2 these are 4 steps, which is part2_universal_bound for p = 2, n = 4, r = 1 and the word y_0 y_1, where tau_2(1,4) = 4. The Lean proof is independent.
- Cristopher Moore, [Predicting Non-linear Cellular Automata Quickly by Decomposing Them into Linear Ones](https://arxiv.org/abs/patt-sol/9701008), arXiv:patt-sol/9701008v1. The arXiv record lists Cristopher Moore alone. The title page of v1 credits Cristopher Moore and Timofey Pnin. The paper studies the circuit complexity of predicting word automata over finite groups on infinite lattices. It gives no extinction times.
- Marcus Pivato, [Multiplicative Cellular Automata on Nilpotent Groups: Structure, Entropy, and Asymptotics](https://arxiv.org/abs/math/0108084), arXiv:math/0108084v3. Entropy and convergence to Haar measure for automata given by words over finite nilpotent groups. It has no finite rings of sites and no extinction times.
- Mark L. Lewis, Shannon M. Tefft, [The period of Ducci cycles on Z_{2^l} for tuples of length 2^k](https://arxiv.org/abs/2401.17502), arXiv:2401.17502v2, Theorem 2. For k, l >= 1, Theorem 2 gives the exact longest time (l + 1) 2^(k - 1) until the rule x_i + x_(i+1) over Z/2^l on 2^k sites reaches zero. This is the rule of y_0 y_1 on configurations of powers of one matrix of order 2^l. For l = 1 the time is 2^k = tau_2(1, 2^k), which is the case p = 2, r = 1 of corollary_basic_rules, and with it part2_universal_bound and the finiteness in part1_extinction for this rule and r = 1. For every l >= 1 it gives the case of part2_finite_p_groups in which p = 2, G is cyclic of order 2^l and the word is y_0 y_1. The Lean proof is independent.
- Nathan Dion Larivière, François Huard, [Functorial analysis of group-alphabet cellular automata](https://arxiv.org/abs/2610.41013), arXiv:2610.41013v1, Definition 1. Definition 1 has the same word rules on a ring over any group. The paper studies their state transition graphs and has no extinction times.
- Olivier Martin, Andrew M. Odlyzko, Stephen Wolfram, [Algebraic properties of cellular automata](https://doi.org/10.1007/BF01223745), Communications in Mathematical Physics 93 (1984), 219-258, Lemma 3.5. Additive cellular automata on finite rings of sites. Lemma 3.5 shows that on 2^j sites every start reaches zero under the rule that adds the two nearest neighbours modulo 2. For j >= 1 and n = 2^j this is the finiteness in part1_extinction for p = 2, r = 1 and the word y_1 y_(n-1). The Lean proof is independent.
- Florian Breuer, [Ducci sequences over abelian groups](https://doi.org/10.1080/00927879908826804), Communications in Algebra 27 (1999), 5999-6013. Ducci sequences over abelian groups. Only the bibliographic record was read.
- Florian Breuer, [Ducci sequences and cyclotomic fields](https://doi.org/10.1080/10236190802566509), Journal of Difference Equations and Applications 16 (2010), 847-862. Ducci sequences over abelian groups, those that vanish and the periods of the others. Read only in the abstract.
- Surya Uthkarsha, [The maximum transient of modular Ducci sum sequences](https://doi.org/10.5281/zenodo.25055054), Zenodo (2026), Theorem 1. Theorem 1 gives the longest time before the periodic part for x_i + x_(i+1) over Z/m at every even length, an abelian case. Over Z/2 on 2^k sites with k >= 1 the periodic part is zero and the time is 2^k = tau_2(1, 2^k), which is the case p = 2, r = 1 of corollary_basic_rules. The Lean proof is independent.
- Niccolò Castronuovo, Alberto Dennunzio, Jarkko Kari, Luciano Margara, [Topological entropy of group cellular automata is effectively computable](https://arxiv.org/abs/2611.16746), arXiv:2611.16746. Entropy of cellular automata over a finite group whose global map is an endomorphism. Read only in the abstract.

In the works listed we did not find extinction times of word automata over the nonabelian groups
`U_(r+1)(F_p)` for general words or general `n = p^k`, the criterion by full words, or the gap in the
rate.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
