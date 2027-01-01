/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Examples
public import OneSmallMatrixGroupDecidesWordCellularAutomata.NotFull
public import OneSmallMatrixGroupDecidesWordCellularAutomata.PowerWords
public import Mathlib.Tactic.TFAE

/-!
# The main theorems

The statements of `Challenge.lean`, with their proofs. The general facts are in the modules imported
here; this file puts them together.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

/-- The first half of Part 1. On the constant configuration of an element `g` the rule gives the
constant configuration of `g ^ s(W)`. If `p` divides the order of `g` and does not divide `s(W)`, no
iterate is the identity. -/
theorem not_erases_of_not_dvd (k : ℕ) (W : Word) (hs : ¬ (p : ℤ) ∣ exponentSum W) {r : ℕ}
    (hr : 1 ≤ r) (t : ℕ) : ¬ ErasesAt (p ^ k) W (unitriangularGroup p r) t := by
  intro h
  obtain ⟨g, hg⟩ := exists_order (p := p) (r := r) (a := 0) (by simpa using hr)
  have h1 : ∀ (n : ℕ) (z : ℤ), wordMap n W (fun _ => g ^ z) = fun _ => g ^ (z * exponentSum W) := by
    intro n z
    funext i
    simp only [wordMap]
    clear hs h
    induction W with
    | nil => simp [exponentSum]
    | cons l W ih =>
      rw [List.map_cons, List.prod_cons, ih, exponentSum_cons, mul_add, zpow_add,
        zpow_mul g z (l.2 : ℤ)]
  have h2 : ∀ t : ℕ, (wordMap (p ^ k) W)^[t] (fun _ => g) =
      fun _ => g ^ (exponentSum W ^ t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', ih, h1, pow_succ]
  have h3 := congrFun (h fun _ => g) 0
  rw [h2] at h3
  have h4 := hg _ h3
  rw [zero_add, pow_one] at h4
  exact hs ((Nat.prime_iff_prime_int.1 hp.out).dvd_of_dvd_pow h4)

omit hp

/-- **The recurrence, the hitting time and the growth constant are well defined.** The span `m` is
odd and at least `3`. The value `D_m(u)` is `1` for `u < m`, and for `u ≥ m` it is attained as the
minimum in the recurrence. For every `r` the set that defines `tau_p(r,n)` is nonempty and `tau` is
its least element. The number `growthRoot m` is the unique real `x > 1` with
`x ^ ((m + 1) / 2) = x + 1`. -/
theorem recurrence_well_defined (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    Odd (oddSpan p (p ^ k)) ∧ 3 ≤ oddSpan p (p ^ k) ∧
    (∀ u < oddSpan p (p ^ k), minPlus (oddSpan p (p ^ k)) u = 1) ∧
    (∀ u ≥ oddSpan p (p ^ k),
      IsLeast {v : ℕ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ (oddSpan p (p ^ k) - 1) / 2 ∧
        v = minPlus (oddSpan p (p ^ k)) (u - i) +
          minPlus (oddSpan p (p ^ k)) (u - oddSpan p (p ^ k) + i)}
        (minPlus (oddSpan p (p ^ k)) u)) ∧
    (∀ r : ℕ, IsLeast {t : ℕ | r < minPlus (oddSpan p (p ^ k)) (t + shift p)}
      (tau p (p ^ k) r)) ∧
    1 < growthRoot (oddSpan p (p ^ k)) ∧
    growthRoot (oddSpan p (p ^ k)) ^ ((oddSpan p (p ^ k) + 1) / 2) =
      growthRoot (oddSpan p (p ^ k)) + 1 ∧
    ∀ x : ℝ, 1 < x → x ^ ((oddSpan p (p ^ k) + 1) / 2) = x + 1 →
      x = growthRoot (oddSpan p (p ^ k)) := by
  obtain ⟨h, hh, hm⟩ := exists_half p hk
  have hm' : oddSpan p (p ^ k) = 2 * h + 1 := hm
  have ht := fun r => tau_isLeast (p := p) hk r
  rw [hm'] at ht ⊢
  obtain ⟨h1, -, h2⟩ := growthRoot_spec hh
  rw [show (2 * h + 1 + 1) / 2 = h + 1 by omega]
  exact ⟨⟨h, rfl⟩, by omega, fun u hu => minPlus_of_lt hu,
    fun u hu => minPlus_isLeast (by omega) hu, ht, h1, h2,
    fun x hx hx' => root_unique hh hx h1 hx' h2⟩

/-- **Part 1 (extinction).** If `p` does not divide `s(W)`, the extinction time is infinite for
every `r ≥ 1`. If `p` divides `s(W)`, it is finite for every `r ≥ 1`. -/
theorem part1_extinction (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (W : Word) :
    (¬ (p : ℤ) ∣ exponentSum W → ∀ r ≥ 1, extinctionTime p (p ^ k) W r = ⊤) ∧
    ((p : ℤ) ∣ exponentSum W → ∀ r ≥ 1, extinctionTime p (p ^ k) W r < ⊤) := by
  refine ⟨fun hs r hr => ?_, fun hs r _ => ?_⟩
  · refine iInf₂_eq_top.2 fun t ht => absurd ht (not_erases_of_not_dvd k W hs hr t)
  · obtain ⟨t, ht⟩ := exists_time hk W hs r
    rw [ht]
    exact ENat.coe_lt_top t

/-- **Part 2 (universal bound).** If `p` divides `s(W)`, then `T_W(r,n) ≤ tau_p(r,n)` for every
`r ≥ 1`. -/
theorem part2_universal_bound (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (W : Word)
    (hs : (p : ℤ) ∣ exponentSum W) (r : ℕ) (hr : 1 ≤ r) :
    extinctionTime p (p ^ k) W r ≤ (tau p (p ^ k) r : ℕ∞) := by
  exact extinctionTime_le (erases_unitriangular hk W hs r)

/-- **Part 2, general form.** Let `p` divide `s(W)`, let `G` be a finite `p`-group and let `r ≥ 1`
be such that the identity is the only `g` in `G` with `g - 1 ∈ I ^ (r + 1)`, where `I` is the
augmentation ideal of `F_p[G]`. Then after any number `t ≥ tau_p(r,n)` of steps every configuration
with entries in `G` is the all-identity configuration. -/
theorem part2_finite_p_groups.{u} (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (W : Word)
    (hs : (p : ℤ) ∣ exponentSum W) (G : Type u) [Group G] [Finite G] (hG : IsPGroup p G)
    (r : ℕ) (hr : 1 ≤ r)
    (hI : ∀ g : G, MonoidAlgebra.of (ZMod p) G g - 1 ∈ augmentationIdeal p G ^ (r + 1) → g = 1)
    (t : ℕ) (ht : tau p (p ^ k) r ≤ t) :
    ErasesAt (p ^ k) W G t := by
  exact erases_of_tau hk W hs G r hI t ht

/-- **Part 3 (one small matrix group decides).** Let `p` divide `s(W)`, and if `p = n = 3` let `9`
divide `s(W)`. Put `r_0 = 3` if `p = 2` and `r_0 = 2` if `p` is odd. The extinction time equals
`tau_p(r,n)` for every `r ≥ 1` if and only if it does so for `r = r_0`, and if and only if `W` is
full. -/
theorem part3_one_group_decides (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (W : Word)
    (hs : (p : ℤ) ∣ exponentSum W) (h9 : p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W) :
    List.TFAE [
      ∀ r ≥ 1, extinctionTime p (p ^ k) W r = (tau p (p ^ k) r : ℕ∞),
      extinctionTime p (p ^ k) W (if p = 2 then 3 else 2) =
        (tau p (p ^ k) (if p = 2 then 3 else 2) : ℕ∞),
      IsFull p W] := by
  tfae_have 1 → 2 := fun h => h _ (by split_ifs <;> norm_num)
  tfae_have 2 → 3 := by
    intro h
    by_contra hf
    obtain ⟨t, ht, he⟩ := early_of_not_full hk W hs h9 hf
    have h1 := extinctionTime_le he
    rw [h] at h1
    exact absurd ht (not_lt.2 (by exact_mod_cast h1))
  tfae_have 3 → 1 := fun hf r _ => extinctionTime_of_full hk W hf h9 r
  tfae_finish

/-- **The values of `tau` in Part 3.** With `n = p ^ k`: `tau_p(2,n) = (3n - 1) / 2` for odd `p`,
`tau_2(3,n) = 7n / 4` for `n ≥ 4`, and `tau_2(3,2) = 4`. The two quotients are stated with the
denominators cleared, so nothing is rounded. -/
theorem part3_tau_values (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    (Odd p → 2 * tau p (p ^ k) 2 + 1 = 3 * p ^ k) ∧
    (p = 2 → 4 ≤ p ^ k → 4 * tau p (p ^ k) 3 = 7 * p ^ k) ∧
    (p = 2 → p ^ k = 2 → tau p (p ^ k) 3 = 4) := by
  have hn := two_le_pow p hk
  have hp2 := (Fact.out : p.Prime).two_le
  refine ⟨fun ho => ?_, fun h2 h4 => ?_, fun h2 hn2 => tau_two hk h2 hn2⟩
  · obtain ⟨h, hh⟩ := ho.pow (n := k)
    have h3 : p ≠ 2 := by
      rintro rfl
      exact absurd ho (by decide)
    rw [tau_odd hk ho (show 1 ≤ h by omega) hh]
    omega
  · have hk2 : 2 ≤ k := by
      by_contra h3
      obtain rfl : k = 1 := by omega
      rw [pow_one] at h4
      omega
    have hg : p ^ k = 4 * p ^ (k - 2) := by
      have h5 : p ^ k = p ^ 2 * p ^ (k - 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h5, h2]
      norm_num
    rw [tau_even hk h2 (show 1 ≤ p ^ (k - 2) by omega) hg]
    omega

/-- **Part 4 (gap in the rate).** Under the assumptions of Part 3, and with `p`, `n` and `W` fixed:
if `W` is full, then `T_W(r,n) / log r` tends to `1 / log lambda_m` as `r` tends to infinity. If `W`
is not full, then the upper limit of `T_W(r,n) / log r`, taken in the extended reals, is strictly
less than `1 / log lambda_m`. The extinction times are finite here by Part 1, so `toNat` loses
nothing. -/
theorem part4_rate_gap (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (W : Word)
    (hs : (p : ℤ) ∣ exponentSum W) (h9 : p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W) :
    (IsFull p W →
      Tendsto (fun r : ℕ => ((extinctionTime p (p ^ k) W r).toNat : ℝ) / Real.log r) atTop
        (𝓝 (1 / Real.log (growthRoot (oddSpan p (p ^ k)))))) ∧
    (¬ IsFull p W →
      limsup (fun r : ℕ =>
          ((((extinctionTime p (p ^ k) W r).toNat : ℝ) / Real.log r : ℝ) : EReal)) atTop <
        ((1 / Real.log (growthRoot (oddSpan p (p ^ k))) : ℝ) : EReal)) := by
  refine ⟨fun hf => ?_, fun hf => limsup_lt hk W hs h9 hf⟩
  refine (tau_tendsto (p := p) hk).congr fun r => ?_
  rw [extinctionTime_of_full hk W hf h9 r, ENat.toNat_coe]

/-- **Part 5 (characteristic two, exponent sum divisible by 4).** Let `p = 2`, `n = 2 ^ k`, let `4`
divide `s(W)` and let `r ≥ 1`. The extinction time is a natural number `t` with
`t ≤ n + (n / 2) log_2 r`, and if `c(W)` is odd, then also
`t ≥ (n / 2) (floor(log_2 r) + 1)`. -/
theorem part5_four_divides (k : ℕ) (hk : 1 ≤ k) (W : Word) (hs : (4 : ℤ) ∣ exponentSum W)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ t : ℕ, extinctionTime 2 (2 ^ k) W r = (t : ℕ∞) ∧
      (t : ℝ) ≤ (2 : ℝ) ^ k + (2 : ℝ) ^ k / 2 * Real.logb 2 r ∧
      (Odd (indexSum W) → (2 : ℝ) ^ k / 2 * ((⌊Real.logb 2 r⌋ : ℝ) + 1) ≤ (t : ℝ)) := by
  obtain ⟨t, ht⟩ := exists_time (p := 2) hk W
    (by exact_mod_cast dvd_trans (by norm_num : (2 : ℤ) ∣ 4) hs) r
  have h := four_divides (p := 2) hk rfl W hs hr ht
  rw [Nat.cast_ofNat] at h
  exact ⟨t, ht, h⟩

/-- **Part 6, first example.** For `p = n = 3` and `W = y_0 y_1 y_1` one has `s(W) = 3`, `c(W) = 2`
and `A(W) = 2`, so `W` is full, but `T_W(5,3) = 5` while `tau_3(5,3) = 6`. So the assumption
`9 ∣ s(W)` cannot be omitted in Part 3 when `p = n = 3`. -/
theorem part6_example_three :
    exponentSum [(0, 1), (1, 1), (1, 1)] = 3 ∧ indexSum [(0, 1), (1, 1), (1, 1)] = 2 ∧
    pairSum [(0, 1), (1, 1), (1, 1)] = 2 ∧ IsFull 3 [(0, 1), (1, 1), (1, 1)] ∧
    extinctionTime 3 3 [(0, 1), (1, 1), (1, 1)] 5 = 5 ∧ tau 3 3 5 = 6 ∧
    ¬ ∀ r ≥ 1, extinctionTime 3 3 [(0, 1), (1, 1), (1, 1)] r = (tau 3 3 r : ℕ∞) := by
  have h1 : exponentSum [(0, 1), (1, 1), (1, 1)] = 3 := by simp [exponentSum]
  have h2 : indexSum [(0, 1), (1, 1), (1, 1)] = 2 := by simp [indexSum]
  have h3 : pairSum [(0, 1), (1, 1), (1, 1)] = 2 := by decide
  have h4 : extinctionTime 3 3 [(0, 1), (1, 1), (1, 1)] 5 = 5 := by
    refine le_antisymm (extinctionTime_le (p := 3) erases_example_three)
      (le_extinctionTime (p := 3) (t := 5) fun s hs hE => ?_)
    exact not_erases_example_three (erasesAt_mono hE (by omega))
  refine ⟨h1, h2, h3, Or.inl ⟨by decide, by rw [h1]; norm_num, by rw [h2, h3]; norm_num⟩, h4,
    tau_example_three, fun h => ?_⟩
  have h5 := h 5 (by norm_num)
  rw [h4, tau_example_three] at h5
  exact absurd h5 (by decide)

/-- **Part 6, second example.** For `p = n = 2` and `W = y_0^(-1) y_1` one has
`T_W(2,2) = tau_2(2,2) = 3`, but `T_W(3,2) = 3` while `tau_2(3,2) = 4`. So for `p = 2` the value
`r_0 = 3` in Part 3 cannot be replaced by `2`. -/
theorem part6_example_two :
    (2 : ℤ) ∣ exponentSum [(0, -1), (1, 1)] ∧
    extinctionTime 2 2 [(0, -1), (1, 1)] 2 = 3 ∧ tau 2 2 2 = 3 ∧
    extinctionTime 2 2 [(0, -1), (1, 1)] 3 = 3 ∧ tau 2 2 3 = 4 ∧
    ¬ ∀ r ≥ 1, extinctionTime 2 2 [(0, -1), (1, 1)] r = (tau 2 2 r : ℕ∞) := by
  have h1 := time_example_two (r := 3) (by norm_num) le_rfl
  have h2 : tau 2 2 3 = 4 := tau_two (p := 2) (k := 1) le_rfl rfl rfl
  refine ⟨by simp [exponentSum], time_example_two le_rfl (by norm_num), tau_example_two, h1, h2,
    fun h => ?_⟩
  have h3 := h 3 (by norm_num)
  rw [h1, h2] at h3
  exact absurd h3 (by decide)

/-- **Corollary (two-site power rules).** Let `a` and `b` be nonzero integers and let `W` be the
word `y_0^a y_1^b`, so that `F_W(x)_i = x_i^a x_(i+1)^b`. Let `p` be odd and divide `a + b`, and if
`n = 3` let `9` divide `a + b`: then `T_W(r,n) = tau_p(r,n)` for every `r ≥ 1` if and only if `p`
does not divide `a`. Let `p = 2` and let `a + b` be even: then `T_W(r,n) = tau_2(r,n)` for every
`r ≥ 1` if and only if `a` and `b` are odd and `a + b` leaves the remainder `2` on division
by `4`. -/
theorem corollary_two_site_power_rules.{u} (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (a b : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ (G : Type u) [Group G] (x : ZMod (p ^ k) → G) (i : ZMod (p ^ k)),
      wordMap (p ^ k) (powerWord a b) x i = x i ^ a * x (i + 1) ^ b) ∧
    (Odd p → (p : ℤ) ∣ a + b → (p ^ k = 3 → (9 : ℤ) ∣ a + b) →
      ((∀ r ≥ 1, extinctionTime p (p ^ k) (powerWord a b) r = (tau p (p ^ k) r : ℕ∞)) ↔
        ¬ (p : ℤ) ∣ a)) ∧
    (p = 2 → Even (a + b) →
      ((∀ r ≥ 1, extinctionTime p (p ^ k) (powerWord a b) r = (tau p (p ^ k) r : ℕ∞)) ↔
        Odd a ∧ Odd b ∧ (a + b) % 4 = 2)) := by
  have h1 := (powerWord_sums a b).1
  refine ⟨fun G _ x i => wordMap_powerWord _ a b x i, fun ho hs h9 => ?_, fun h2 hs => ?_⟩
  · rw [← isFull_powerWord_odd ho hs]
    exact (part3_one_group_decides p k hk (powerWord a b) (by rw [h1]; exact hs)
      (fun h => by rw [h1]; exact h9 h.2)).out 1 3
  · subst h2
    rw [← isFull_powerWord_two]
    exact (part3_one_group_decides 2 k hk (powerWord a b)
      (by rw [h1]; exact_mod_cast hs.two_dvd) (fun h => absurd h.1 (by norm_num))).out 1 3

/-- **Corollary, the two basic rules.** For every `r ≥ 1`, the rule `x_i x_(i+1)` for `p = 2` and
the rule `x_i^(-1) x_(i+1)` for odd `p` have extinction time exactly `tau_p(r,n)`, the least `t`
with `D_m(t + e) > r`. -/
theorem corollary_basic_rules (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : 1 ≤ r) :
    (p = 2 → extinctionTime p (p ^ k) [(0, 1), (1, 1)] r = (tau p (p ^ k) r : ℕ∞)) ∧
    (Odd p → extinctionTime p (p ^ k) [(0, -1), (1, 1)] r = (tau p (p ^ k) r : ℕ∞)) := by
  refine ⟨fun h2 => ?_, fun ho => ?_⟩
  · refine extinctionTime_of_full hk _ (Or.inr ⟨h2, ?_, ?_⟩) (fun h => ?_) r
    · simp [exponentSum]
    · simp [indexSum]
    · exact absurd (h2.symm.trans h.1) (by norm_num)
  · refine extinctionTime_of_full hk _ (Or.inl ⟨ho, ?_, ?_⟩) (fun _ => ?_) r
    · simp [exponentSum]
    · have h1 : indexSum [(0, -1), (1, 1)] * pairSum [(0, -1), (1, 1)] = -1 := by decide
      rw [h1, dvd_neg, Int.natCast_dvd_ofNat]
      exact (Fact.out : p.Prime).one_lt.ne' ∘ Nat.dvd_one.1
    · simp [exponentSum]

/-- **The main theorem: Parts 1 to 5 together, without the values of `tau` in Part 3.** Let `p` be
a prime, `k ≥ 1`, `n = p ^ k`, and let `W` be any word. The set defining `tau_p(r,n)` is nonempty
for every `r ≥ 1`. If `p` does not divide `s(W)`, then `T_W(r,n)` is infinite for every `r ≥ 1`. If
`p` divides `s(W)`, then:

* `T_W(r,n)` is finite and at most `tau_p(r,n)` for every `r ≥ 1`;
* for every finite `p`-group `G` and every `r ≥ 1` such that the identity is the only `g` in `G` with
  `g - 1 ∈ I ^ (r + 1)`, the rule erases every configuration with entries in `G` after any number
  `t ≥ tau_p(r,n)` of steps;
* if moreover `9` divides `s(W)` in the case `p = n = 3`, then equality `T_W(r,n) = tau_p(r,n)`
  for every `r ≥ 1`, equality for the one value `r = r_0` (`3` if `p = 2`, and `2` if `p` is odd),
  and fullness of `W` are equivalent; if `W` is full, `T_W(r,n) / log r` tends to
  `1 / log lambda_m`, and if `W` is not full, the upper limit of `T_W(r,n) / log r` is strictly
  less than `1 / log lambda_m`;
* if `p = 2` and `4` divides `s(W)`, then `T_W(r,n) ≤ n + (n / 2) log_2 r` for every `r ≥ 1`, and if
  also `c(W)` is odd, then `T_W(r,n) ≥ (n / 2) (floor(log_2 r) + 1)` for every `r ≥ 1`. -/
theorem word_automata_extinction_law.{u} (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (W : Word) :
    (∀ r ≥ 1, {t : ℕ | r < minPlus (oddSpan p (p ^ k)) (t + shift p)}.Nonempty) ∧
    (¬ (p : ℤ) ∣ exponentSum W → ∀ r ≥ 1, extinctionTime p (p ^ k) W r = ⊤) ∧
    ((p : ℤ) ∣ exponentSum W →
      (∀ r ≥ 1, extinctionTime p (p ^ k) W r < ⊤ ∧
        extinctionTime p (p ^ k) W r ≤ (tau p (p ^ k) r : ℕ∞)) ∧
      (∀ (G : Type u) [Group G] [Finite G], IsPGroup p G → ∀ r ≥ 1,
        (∀ g : G, MonoidAlgebra.of (ZMod p) G g - 1 ∈ augmentationIdeal p G ^ (r + 1) → g = 1) →
        ∀ t ≥ tau p (p ^ k) r, ErasesAt (p ^ k) W G t) ∧
      ((p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W) →
        List.TFAE [
          ∀ r ≥ 1, extinctionTime p (p ^ k) W r = (tau p (p ^ k) r : ℕ∞),
          extinctionTime p (p ^ k) W (if p = 2 then 3 else 2) =
            (tau p (p ^ k) (if p = 2 then 3 else 2) : ℕ∞),
          IsFull p W] ∧
        (IsFull p W →
          Tendsto (fun r : ℕ => ((extinctionTime p (p ^ k) W r).toNat : ℝ) / Real.log r) atTop
            (𝓝 (1 / Real.log (growthRoot (oddSpan p (p ^ k)))))) ∧
        (¬ IsFull p W →
          limsup (fun r : ℕ =>
              ((((extinctionTime p (p ^ k) W r).toNat : ℝ) / Real.log r : ℝ) : EReal)) atTop <
            ((1 / Real.log (growthRoot (oddSpan p (p ^ k))) : ℝ) : EReal))) ∧
      (p = 2 → (4 : ℤ) ∣ exponentSum W → ∀ r ≥ 1,
        ((extinctionTime p (p ^ k) W r).toNat : ℝ) ≤
          (p : ℝ) ^ k + (p : ℝ) ^ k / 2 * Real.logb 2 r ∧
        (Odd (indexSum W) →
          (p : ℝ) ^ k / 2 * ((⌊Real.logb 2 r⌋ : ℝ) + 1) ≤
            ((extinctionTime p (p ^ k) W r).toNat : ℝ)))) := by
  refine ⟨fun r _ => ⟨_, (tau_isLeast (p := p) hk r).1⟩, (part1_extinction p k hk W).1,
    fun hs => ⟨fun r hr => ⟨(part1_extinction p k hk W).2 hs r hr,
      part2_universal_bound p k hk W hs r hr⟩,
      fun G _ _ hG r hr hI t ht => part2_finite_p_groups p k hk W hs G hG r hr hI t ht,
      fun h9 => ⟨part3_one_group_decides p k hk W hs h9, part4_rate_gap p k hk W hs h9⟩,
      fun h2 h4 r hr => ?_⟩⟩
  obtain ⟨t, ht⟩ := exists_time hk W hs r
  rw [ht, ENat.toNat_coe]
  exact four_divides hk h2 W h4 hr ht

end OneSmallMatrixGroupDecidesWordCellularAutomata
