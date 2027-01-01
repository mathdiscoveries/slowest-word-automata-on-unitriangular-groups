# Status of the formalization (`OneSmallMatrixGroupDecidesWordCellularAutomata`)

**Remaining barriers: 0 of 13 compared theorems. External hypotheses: 0.**

The library that `Solution.lean` imports proves all 13 theorems of `comparator.json`. It has no
`sorry` and no `native_decide`, and these theorems depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. The placeholders in `Challenge.lean` are the specification.

| # | Compared theorem | Status | Main modules |
|---|---|---|---|
| 1 | `recurrence_well_defined` | proved | `MinPlus`, `Upper`, `Growth` |
| 2 | `part1_extinction` | proved | `Main`, `Powers`, `Rate`, `Upper` |
| 3 | `part2_universal_bound` | proved | `Upper` |
| 4 | `part2_finite_p_groups` | proved | `Upper` |
| 5 | `part3_one_group_decides` | proved | `Lower`, `NotFull` |
| 6 | `part3_tau_values` | proved | `Growth` |
| 7 | `part4_rate_gap` | proved | `Growth`, `Lower`, `Rate` |
| 8 | `part5_four_divides` | proved | `Rate`, `Powers` |
| 9 | `part6_example_three` | proved | `Trees`, `TreeValues`, `Examples` |
| 10 | `part6_example_two` | proved | `Examples`, `Rate`, `Growth` |
| 11 | `corollary_two_site_power_rules` | proved | `PowerWords`, `Lower`, `NotFull` |
| 12 | `corollary_basic_rules` | proved | `Lower` |
| 13 | `word_automata_extinction_law` | proved | `Main` |

No cited theorem is assumed. The computation for the first example of Part 6 (`tree_five`) is
evaluated by the kernel with `decide +kernel`.
