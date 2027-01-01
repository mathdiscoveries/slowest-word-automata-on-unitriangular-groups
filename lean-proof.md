# Guide to the Lean proof

This guide goes through [the written proof](sources/proof.md) in order and names the Lean theorem for
each step. "Replaced" marks a step where Lean takes another route; the entry then says what Lean
proves. All files are in `OneSmallMatrixGroupDecidesWordCellularAutomata/`. The library that `Solution.lean` imports
proves the 13 compared theorems with the axioms `propext`, `Classical.choice` and `Quot.sound` only.

The main difference of the two proofs: the written proof computes in a truncated free algebra on the
sites. Lean computes with the configurations `ZMod n → B` for an algebra `B` over `ZMod p` that has a
filtration (`Fil`). The free algebra occurs in the path test for erasure (`universal_poly` and
`erases_of_paths`), where the lowest terms are written as images of its elements and shown to be
nonzero, and, truncated after degree `5`, in the first example.
The pairs (degree, weight) in lexicographic order are replaced by natural numbers: a letter `u < M`
costs `B + u`, with a large base `B`.

## Where the compared theorems are proved

All 13 statements are in `Main.lean`.

| Compared theorem | Main modules |
|---|---|
| `recurrence_well_defined` | `MinPlus`, `Upper`, `Growth` |
| `part1_extinction` | `Main`, `Powers`, `Rate`, `Upper` |
| `part2_universal_bound` | `Upper` |
| `part2_finite_p_groups` | `Upper` |
| `part3_one_group_decides` | `Lower`, `NotFull` |
| `part3_tau_values` | `Growth` |
| `part4_rate_gap` | `Growth`, `Lower`, `Rate` |
| `part5_four_divides` | `Rate`, `Powers` |
| `part6_example_three` | `Trees`, `TreeValues`, `Examples` |
| `part6_example_two` | `Examples`, `Rate`, `Growth` |
| `corollary_two_site_power_rules` | `PowerWords`, `Lower`, `NotFull` |
| `corollary_basic_rules` | `Lower` |
| `word_automata_extinction_law` | `Main` |

## Section 1: reduction

| Written proof | Lean |
|---|---|
| Lemma 1 | Replaced: `erases_of_paths` in `Paths.lean`. If for every list `L` of length `1` to `r` with letters below `n` the configurations with differences `pm p r L` have the entry `0` at `(0, length of L)` after `t` steps, then every configuration in `U_(r+1)(F_p)` is erased after `t` steps. It uses `universal_poly` (one noncommutative polynomial gives the value of the iterate for all configurations) and `lift_pm` (coefficients are entries at path matrices). The converse is not stated; the lower bounds use explicit configurations. |
| Difference letters, `Delta^n = 0` | `dl` and `dl_pow_card` in `Shift.lean`. Replaced for the change of letters: `exists_cfg`, `dl_pow_newton` and `newton_zero` in `Paths.lean` give, for strictly upper triangular matrices `N j` with `N j = 0` for `j ≥ n`, a configuration `x` in `U_(r+1)(F_p)` such that `x - 1` has the difference `N j` of order `j` at the site `0`, for every `j`. |
| Formula (1.2) | `choose_card_sub_one` in `Engine.lean`. |
| Expansion (1.3) with (1.4) to (1.6) | Replaced: Lean expands to second order only, up to spans `T z l a` of products of at least `l` differences of total order at least `a`. `word_expand` and `lin_mem` in `Expand.lean` have the linear part `c(W)` and the mixed products, whose two coefficients differ by `A(W)`. `pure_mem` and `pure_two` in `Engine.lean` treat the pure terms. `step_general` collects this. Inverses are powers by `exists_inv_eq_pow`, since the groups are finite. |
| Leibniz rule | `dl_mul`, `dl_mem`, `dl_pow_mem` and, for two factors, `dl_pow_two` in `Shift.lean`. |
| Part 1, first half | `not_erases_of_not_dvd` in `Main.lean`. The constant configuration has value `g` of order divisible by `p`, supplied by `exists_order` in `Powers.lean`. |

## Section 2: min-plus lemmas

| Written proof | Lean |
|---|---|
| The pairs `C_M(u)` and inequality (2.1) | Replaced by the natural numbers `cost B M u`; `cost_le` in `MinPlus.lean` is (2.1). `cost_minPlus` says `B * D ≤ cost ≤ (B + 2h) * D` for `M = 2h + 1` and `D = D_M(u)`. |
| Lemma 2 | `cost_strictMono`, for `2 ≤ M ≤ B`. |
| Lemma 3 | (a) is contained in `sub_cost`, which shows that `a ↦ cost B M (s + a)` has the properties of the structure `Sub`; strictness is stated for `a + b < M - 2`, not for the case that `s + a + b + 1` is below `M`. (b) is `Sub.add_lt`. |
| Lemma 4 | (a) is `Sub.sum_le` and `Sub.sum_lt`; (b) is `Sub.sum_pure`, strict if `N < M`, or there are at least four offsets, or `M ≥ 5`. The proofs are for every function with the properties `Sub`. |

## Section 3: the bound for all words

| Written proof | Lean |
|---|---|
| Proposition 5(a) | `engine` in `Engine.lean` with `list_adm` in `Upper.lean`. The result for `j = 0`, with the number `D_m(t + e)`, is `universal_mem`; the bounds for the other differences occur inside its proof. |
| Proposition 5(b) | `cost_four` in `NotFull.lean`, stated for `j = 0`. |
| Equality cases (3.1) | Replaced: `list_adm_lt` in `Upper.lean` and `step_top` in `Lower.lean` say that all terms other than the critical pairs have larger cost. |
| Existence and uniqueness of `lambda_m`, and (3.2) | `exists_root`, `root_unique`, `growthRoot_spec`, `minPlus_le_pow` and `pow_le_minPlus` in `Growth.lean`. |
| Proof of Parts 1 and 2 | `tau_isLeast`, `erases_unitriangular` and `erases_of_tau` in `Upper.lean`; finiteness is `exists_time` in `Rate.lean`. Replaced: `minPlus_unbounded` shows directly that the recurrence is unbounded, and `erases_of_tau` works in `F_p[G]` with the powers of `I`. It does not use that `I` is nilpotent, nor that `G` is a `p`-group. |

## Section 4: the lowest components

| Written proof | Lean |
|---|---|
| Lemma 6 and (4.1) | `top_mixed`, `step_top_odd` and `step_top_two` in `Engine.lean`, joined in `step_top` in `Lower.lean`. |
| Proposition 7 | `lowest_terms` in `Lower.lean`, as a congruence modulo cost one larger. The elements `l_u` are `ell`, defined with products over `1 ≤ i ≤ 2h`; `ell_commutators` in `Nonvanishing.lean` gives the form with commutators. |

## Section 5: the components do not vanish

For the implication (iii) => (i) and the conclusions of Sections 6 and 7, take `n = p^k` with
`p` prime and `k ≥ 1`. Assume that `p` divides `s(W)` and, if `p = n = 3`, that `9` divides `s(W)`.

| Written proof | Lean |
|---|---|
| Lemma 9 | `second_children` in `MinPlus.lean`. |
| Lemma 10 | Replaced: `elimination` in `Elimination.lean`. For a nonzero homogeneous element `a` of a free homogeneous subspace `V` it gives subspaces `V' ⊆ V''` such that `V''` is free and homogeneous, `V'` contains every homogeneous element of `V` of a cost other than that of `a`, `ad(a)` maps `V''` into itself, and an element `f` of `V''` with `ad(a) f` in `V'` is `0`. In its proof `V'` is spanned by the members other than `a` of a homogeneous basis of `V` that contains `a`, and `V''` is the span of all `ad(a)^k V'` with `k ≥ 0`. The theorem does not state these two descriptions, nor that `V'` is homogeneous or a complement of `a`, and it does not treat an arbitrary homogeneous complement. Also replaced is the Ore extension: in `FreeFam.commutators` the element `a` acts by a derivation of a free algebra, which `exists_der` reads off from two-by-two matrices. |
| Facts A and B, and the Claim | `elimination` contains Fact A for one step. `ell_claim` in `Nonvanishing.lean` proves the analogues of (i) and (ii) of the Claim for the subspaces `Vs d`, which start at `d = 0` with the span of all letters `0, 1, 2, ...`. Replaced for (iii), which is not stated: `Vs (d + 1)` and `Vc d` are subspaces `V''` and `V'` that `elimination` provides for `Vs d` and `l_d`, and the induction uses only the properties of them listed for Lemma 10. |
| Proposition 8 | `ell_ne_zero` in `Nonvanishing.lean`, for arbitrary nonzero constants `omega_u`. |
| Proof of (iii) => (i) | `not_erases_of_full` and `extinctionTime_of_full` in `Lower.lean`. Replaced for (5.1), which is not stated: a word with nonzero coefficient in `ell` gives a path configuration that is not erased. |

## Section 6: words that are not full

| Written proof | Lean |
|---|---|
| Fact C | Replaced: `iterate_powers` in `Powers.lean`. On configurations of powers of one element `g` the rule acts on the exponents by the polynomial `wordPoly W` in the shift. For odd `p` with `p` dividing `s(W)` and `g^p = 1`, `powers_erased` and `ideal_odd` give erasure at every `t ≥ n`. For `p = 2` with `4` dividing `s(W)` and `g^4 = 1`, `powers_erased` and `ideal_four` give erasure at every `t ≥ 3n/2`. |
| The values of `tau` | `tau_odd`, `tau_even` and `tau_two` in `Growth.lean`. |
| `p` odd, `r_0 = 2` | `cost_improved` and `cost_odd` in `NotFull.lean`. Replaced: the improved bound comes from `engine`, treating the cases `c = 0` and `A = 0` in `F_p` separately. Then `erases_of_cost` leaves only the path `(n-1, n-1)`, whose configuration consists of powers of one element. The result is `erases_odd`. |
| `p = 2`, `c` even | `erases_even` in `NotFull.lean`. Replaced: `engine` for the degree, with a bound that is `1`, `2` or `4`, shows degree at least `4` after `n` steps. |
| `p = 2`, `4` divides `s` | `cost_even`, `cost_four` and `erases_four` in `NotFull.lean`, again with `erases_of_cost`. |
| Conclusion | `early_of_not_full` in `NotFull.lean`. |

## Section 7: the gap in the rate

| Written proof | Lean |
|---|---|
| Full words | `tau_tendsto` in `Growth.lean`. |
| Lemma 11 | `erases_of_growth` in `Rate.lean`, with a factor `μ` per time step in place of `nu^theta`. |
| Lemma 12 | Replaced: `sub_root` in `Growth.lean` shows that the powers of `lambda_m` have the properties `Sub`, and `list_adm_lt` in `Upper.lean` then gives the strict inequalities. The numerical estimates (7.1) are not needed. |
| Continuity | `eventually_adm` in `Rate.lean`, with `finite_lists`. |
| Cases 1 and 2 | `exists_faster` in `Rate.lean`, with `factor_gt` there and `pow_pair` in `Growth.lean`. |
| Case 3 | `erases_four_growth` in `Rate.lean`. |
| Strict inequality for the upper limit | `limsup_lt` in `Rate.lean`. |

## Section 8: Part 5

Here `p = 2`, `n = 2^k` with `k ≥ 1`, `4` divides `s(W)` and `r ≥ 1`. The lower bound
also assumes that `c(W)` is odd.

| Written proof | Lean |
|---|---|
| Upper bound | `four_divides` in `Rate.lean`, from `erases_four_growth`. |
| Lower bound | `four_divides`, with `exists_order`, `ideal_of_erased` and `le_of_ideal` in `Powers.lean`. Replaced for the ring of cyclotomic integers: `le_of_ideal` works in `ℤ[X]` with the factor `X^(n/2) + 1` of `X^n - 1` and evaluates at `1`. |

## Section 9: the examples and the corollary

| Written proof | Lean |
|---|---|
| First example | `tree_five` in `Trees.lean` is the kernel computation: with noncommutative polynomials truncated after degree `5`, all three sites are `1` after five steps. `erases_example_three` in `Examples.lean` transfers it to `U_6(F_3)`. Replaced for the degrees of `Z_0` to `Z_4`, which are not stated: `not_erases_example_three` uses a configuration of powers of an element whose order is divisible by `9`. The value of `tau` is `tau_example_three`. `T_W(2,3) = 4` and `tau_3(2,3) = 4` are `time_example_three_small`. Replaced for the first of the two, which the written proof reads off from the degrees: the upper bound is `erases_unitriangular`, and `not_erases_example_three_small` gives a start with entries in `U_3(F_3)`, two of which do not commute, that is not erased after `3` steps. That (iii) holds and (i) fails is in `part6_example_three`. |
| Second example | `time_example_two` in `Examples.lean`. Replaced: the upper bound comes from Part 5, the lower one from `not_erases_example_two`. The values of `tau` are `tau_example_two` and `tau_two`. |
| Corollary | `powerWord_sums`, `wordMap_powerWord`, `isFull_powerWord_odd` and `isFull_powerWord_two` in `PowerWords.lean`; `corollary_two_site_power_rules` and `corollary_basic_rules` in `Main.lean`. |

## Section 10: computation

No Lean theorem depends on `sources/verify.py`.
