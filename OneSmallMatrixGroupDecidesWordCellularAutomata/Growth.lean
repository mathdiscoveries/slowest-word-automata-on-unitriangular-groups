/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Upper
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The growth constant and the values of `tau`

The growth constant exists and is unique, and it bounds the recurrence from both sides, which gives
the growth rate of `tau`. The values of `tau` in Part 3 are computed from the recurrence.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset Filter Topology

/-! ## 1. The growth constant -/

theorem root_strict {h : ℕ} (hh : 1 ≤ h) {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    x ^ (h + 1) - x < y ^ (h + 1) - y := by
  have h1 : x ^ h < y ^ h := pow_lt_pow_left₀ hxy (by linarith) (by omega)
  have h2 : 1 ≤ x ^ h := one_le_pow₀ hx
  rw [pow_succ, pow_succ]
  nlinarith

theorem exists_root {h : ℕ} (hh : 1 ≤ h) : ∃ x : ℝ, 1 < x ∧ x < 2 ∧ x ^ (h + 1) = x + 1 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ (h + 1) - x) (Set.Icc 1 2) := by fun_prop
  have h4 : (4 : ℝ) ≤ 2 ^ (h + 1) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (h + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨x, hx, hx2⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc
    (show (1 : ℝ) ∈ Set.Ioo _ _ by
      constructor
      · simp
      · linarith)
  exact ⟨x, hx.1, hx.2, by linarith⟩

theorem root_unique {h : ℕ} (hh : 1 ≤ h) {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (hx' : x ^ (h + 1) = x + 1) (hy' : y ^ (h + 1) = y + 1) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · have := root_strict hh hx.le h1
    linarith
  · exact h1
  · have := root_strict hh hy.le h1
    linarith

theorem growthRoot_spec {h : ℕ} (hh : 1 ≤ h) :
    1 < growthRoot (2 * h + 1) ∧ growthRoot (2 * h + 1) < 2 ∧
      growthRoot (2 * h + 1) ^ (h + 1) = growthRoot (2 * h + 1) + 1 := by
  obtain ⟨x, h1, h2, h3⟩ := exists_root hh
  have : growthRoot (2 * h + 1) = x := by
    rw [growthRoot, show (2 * h + 1 + 1) / 2 = h + 1 by omega]
    have : {x : ℝ | 1 < x ∧ x ^ (h + 1) = x + 1} = {x} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hy1, hy2⟩
        exact root_unique hh hy1 h1 hy2 h3
      · rintro rfl
        exact ⟨h1, h3⟩
    rw [this, csInf_singleton]
  rw [this]
  exact ⟨h1, h2, h3⟩

/-- Among the pairs of exponents with odd sum `2h + 1` the two middle ones give the least sum of
powers. -/
theorem pow_pair {h : ℕ} {ν : ℝ} (hν : 1 ≤ ν) {i j : ℕ} (hij : i + j = 2 * h + 1) :
    ν ^ h + ν ^ (h + 1) ≤ ν ^ i + ν ^ j := by
  wlog hle : i ≤ h generalizing i j with H
  · have := H (i := j) (j := i) (by omega) (by omega)
    linarith
  · have h1 : ν ^ h = ν ^ i * ν ^ (h - i) := by rw [← pow_add]; congr 1; omega
    have h2 : ν ^ j = ν ^ (h + 1) * ν ^ (h - i) := by rw [← pow_add]; congr 1; omega
    have h3 : ν ^ i ≤ ν ^ (h + 1) := pow_le_pow_right₀ hν (by omega)
    have h4 : 1 ≤ ν ^ (h - i) := one_le_pow₀ hν
    rw [h1, h2]
    nlinarith

theorem root_top {h : ℕ} {l : ℝ} (hl : l ^ (h + 1) = l + 1) :
    l ^ (2 * h + 1) = l ^ h + l ^ (h + 1) := by
  rw [show 2 * h + 1 = h + (h + 1) by omega, pow_add, hl]
  ring_nf
  rw [show h + 1 = 1 + h by omega] at hl
  nlinarith [hl, pow_add l 1 h]

/-- The powers of the growth constant satisfy the inequalities of `Sub`. -/
theorem sub_root {h : ℕ} {l : ℝ} (h1 : 1 < l) (hl : l ^ (h + 1) = l + 1) :
    Sub (2 * h + 1) (fun a : ℕ => l ^ a) :=
  sub_pow h1 fun i j hij _ _ => by
    rw [root_top hl]
    exact pow_pair h1.le hij

theorem minPlus_le_pow {h : ℕ} (hh : 1 ≤ h) {l : ℝ} (h1 : 1 < l) (hl : l ^ (h + 1) = l + 1)
    (u : ℕ) : (minPlus (2 * h + 1) u : ℝ) ≤ l ^ u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases lt_or_ge u (2 * h + 1) with hu | hu
    · rw [minPlus_of_lt hu, Nat.cast_one]
      exact one_le_pow₀ h1.le
    · have h2 : (minPlus (2 * h + 1) u : ℝ) ≤ minPlus (2 * h + 1) (u - h) +
          minPlus (2 * h + 1) (u - (2 * h + 1) + h) := by
        exact_mod_cast minPlus_le hu hh (by omega)
      have h3 := ih (u - h) (by omega)
      have h4 := ih (u - (2 * h + 1) + h) (by omega)
      have h5 : l ^ u = l ^ (u - h) + l ^ (u - (2 * h + 1) + h) := by
        have h6 : l ^ u = l ^ (u - (2 * h + 1)) * l ^ (2 * h + 1) := by
          rw [← pow_add]; congr 1; omega
        have h7 : l ^ (u - h) = l ^ (u - (2 * h + 1)) * l ^ (h + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h6, root_top hl, h7, pow_add l _ h]
        ring
      linarith

theorem pow_le_minPlus {h : ℕ} (hh : 1 ≤ h) {l : ℝ} (h1 : 1 < l) (hl : l ^ (h + 1) = l + 1)
    (u : ℕ) : l ^ u ≤ l ^ (2 * h) * minPlus (2 * h + 1) u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases lt_or_ge u (2 * h + 1) with hu | hu
    · rw [minPlus_of_lt hu, Nat.cast_one, mul_one]
      exact pow_le_pow_right₀ h1.le (by omega)
    · obtain ⟨i, hi1, hi2, hi3⟩ := minPlus_eq hh hu
      have h3 := ih (u - i) (by omega)
      have h4 := ih (u - (2 * h + 1) + i) (by omega)
      rw [hi3]
      push_cast
      have h5 : l ^ u ≤ l ^ (u - i) + l ^ (u - (2 * h + 1) + i) := by
        have h6 : l ^ u = l ^ (u - (2 * h + 1)) * l ^ (2 * h + 1) := by
          rw [← pow_add]; congr 1; omega
        have h7 : l ^ (u - i) = l ^ (u - (2 * h + 1)) * l ^ (2 * h + 1 - i) := by
          rw [← pow_add]; congr 1; omega
        have h8 := pow_pair h1.le (h := h) (show (2 * h + 1 - i) + i = 2 * h + 1 by omega)
        rw [h6, root_top hl, h7, pow_add l _ i, ← mul_add]
        exact mul_le_mul_of_nonneg_left h8 (by positivity)
      linarith

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

/-- The growth rate of `tau`. -/
theorem tau_tendsto (hk : 1 ≤ k) :
    Tendsto (fun r : ℕ => (tau p (p ^ k) r : ℝ) / Real.log r) atTop
      (𝓝 (1 / Real.log (growthRoot (oddSpan p (p ^ k))))) := by
  obtain ⟨h, hh, hm⟩ := exists_half p hk
  have hm' : oddSpan p (p ^ k) = 2 * h + 1 := hm
  rw [hm']
  obtain ⟨h1, -, hl⟩ := growthRoot_spec hh
  set l := growthRoot (2 * h + 1) with hldef
  have hlog : 0 < Real.log l := Real.log_pos h1
  have hr : Tendsto (fun r : ℕ => Real.log r) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC : ∀ C : ℝ, Tendsto (fun r : ℕ => 1 / Real.log l + C / Real.log r) atTop
      (𝓝 (1 / Real.log l)) := by
    intro C
    have := (tendsto_const_nhds (x := 1 / Real.log l)).add
      ((tendsto_const_nhds (x := C)).div_atTop hr)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hC (-1)) (hC (2 * h + 1)) ?_ ?_
  · filter_upwards [hr.eventually_gt_atTop 0, eventually_ge_atTop 1] with r hr0 hr1
    have h2 := (tau_isLeast (p := p) hk r).1
    rw [Set.mem_setOf_eq, hm'] at h2
    have h3 := minPlus_le_pow hh h1 hl (tau p (p ^ k) r + shift p)
    have h4 : (r : ℝ) ≤ l ^ (tau p (p ^ k) r + 1) := by
      refine le_trans ?_ (h3.trans (pow_le_pow_right₀ h1.le ?_))
      · exact_mod_cast h2.le
      · have := shift_le p
        omega
    have h5 := Real.log_le_log (by exact_mod_cast hr1) h4
    rw [Real.log_pow] at h5
    push_cast at h5
    rw [neg_div, ← sub_eq_add_neg, div_sub_div _ _ hlog.ne' hr0.ne', div_le_div_iff₀ (by positivity) hr0]
    nlinarith
  · filter_upwards [hr.eventually_gt_atTop 0, eventually_ge_atTop 1] with r hr0 hr1
    have h2 : l ^ (tau p (p ^ k) r) ≤ l ^ (2 * h + 1) * r := by
      rcases Nat.eq_zero_or_pos (tau p (p ^ k) r) with h0 | h0
      · rw [h0, pow_zero]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1.le) (by exact_mod_cast hr1)
      · have h3 := le_of_lt_tau (p := p) hk (show tau p (p ^ k) r - 1 < tau p (p ^ k) r by omega)
        rw [hm'] at h3
        have h4 := pow_le_minPlus hh h1 hl (tau p (p ^ k) r - 1 + shift p)
        have h5 : l ^ (tau p (p ^ k) r - 1) ≤ l ^ (2 * h) * r := by
          refine (pow_le_pow_right₀ h1.le (Nat.le_add_right _ (shift p))).trans (h4.trans ?_)
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h3) (by positivity)
        obtain ⟨s, hs⟩ : ∃ s, tau p (p ^ k) r = s + 1 := ⟨tau p (p ^ k) r - 1, by omega⟩
        rw [hs, Nat.add_sub_cancel] at h5
        rw [hs, pow_succ, pow_succ]
        nlinarith
    have hr2 : (0 : ℝ) < r := by exact_mod_cast hr1
    have h5 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h5
    push_cast at h5
    rw [div_add_div _ _ hlog.ne' hr0.ne', div_le_div_iff₀ hr0 (by positivity)]
    nlinarith

/-! ## 2. The values of `tau` -/

theorem tau_eq (hk : 1 ≤ k) {r t : ℕ} (h1 : r < minPlus (oddSpan p (p ^ k)) (t + 1 + shift p))
    (h2 : minPlus (oddSpan p (p ^ k)) (t + shift p) ≤ r) : tau p (p ^ k) r = t + 1 := by
  refine le_antisymm ((tau_isLeast (p := p) hk r).2 h1) ?_
  by_contra h3
  exact absurd (lt_of_tau_le (p := p) hk (show tau p (p ^ k) r ≤ t by omega)) (not_lt.2 h2)

theorem one_le_minPlus {h : ℕ} (hh : 1 ≤ h) (u : ℕ) :
    1 ≤ minPlus (2 * h + 1) u ∧ (2 * h + 1 ≤ u → 2 ≤ minPlus (2 * h + 1) u) := by
  have h1 : ∀ u, 1 ≤ minPlus (2 * h + 1) u := by
    intro u
    have := minPlus_monotone hh (Nat.zero_le u)
    rwa [minPlus_of_lt (show 0 < 2 * h + 1 by omega)] at this
  refine ⟨h1 u, fun hu => ?_⟩
  obtain ⟨i, -, -, hi⟩ := minPlus_eq hh hu
  have := h1 (u - i)
  have := h1 (u - (2 * h + 1) + i)
  omega

theorem minPlus_three_h {h : ℕ} (hh : 1 ≤ h) : minPlus (2 * h + 1) (3 * h) ≤ 2 := by
  have h1 := minPlus_le (h := h) (u := 3 * h) (i := h) (by omega) hh (by omega)
  rw [minPlus_of_lt (show 3 * h - h < 2 * h + 1 by omega),
    minPlus_of_lt (show 3 * h - (2 * h + 1) + h < 2 * h + 1 by omega)] at h1
  exact h1

theorem three_le_minPlus {h u : ℕ} (hh : 1 ≤ h) (hu : 3 * h + 1 ≤ u) :
    3 ≤ minPlus (2 * h + 1) u := by
  obtain ⟨i, hi1, hi2, hi⟩ := minPlus_eq hh (show 2 * h + 1 ≤ u by omega)
  have h1 := (one_le_minPlus hh (u - i)).2 (by omega)
  have h2 := (one_le_minPlus hh (u - (2 * h + 1) + i)).1
  omega

/-- The value of `tau` for `r = 2` and odd `p`. -/
theorem tau_odd (hk : 1 ≤ k) (ho : Odd p) {h : ℕ} (hh : 1 ≤ h) (hm : p ^ k = 2 * h + 1) :
    tau p (p ^ k) 2 = 3 * h + 1 := by
  refine tau_eq hk ?_ ?_
  · rw [oddSpan, shift_odd ho, add_zero, add_zero, hm]
    exact three_le_minPlus hh le_rfl
  · rw [oddSpan, shift_odd ho, add_zero, add_zero, hm]
    exact minPlus_three_h hh

/-- The value of `tau` for `r = 3` and `p = 2`, with `n = 4 g`. -/
theorem tau_even (hk : 1 ≤ k) (hp2 : p = 2) {g : ℕ} (hg : 1 ≤ g) (hm : p ^ k = 4 * g) :
    tau p (p ^ k) 3 = 7 * g := by
  have hs : shift p = 1 := by rw [hp2]; rfl
  have h1 : oddSpan p (p ^ k) = 2 * (2 * g) + 1 := by rw [oddSpan, hs, hm]; ring
  have h2 : tau p (p ^ k) 3 = 7 * g - 1 + 1 := by
    refine tau_eq hk ?_ ?_
    · rw [h1, hs]
      obtain ⟨i, hi1, hi2, hi⟩ := minPlus_eq (h := 2 * g) (u := 7 * g - 1 + 1 + 1) (by omega)
        (by omega)
      rw [hi]
      have h3 := (one_le_minPlus (h := 2 * g) (by omega) (7 * g - 1 + 1 + 1 - i)).2 (by omega)
      have h4 := one_le_minPlus (h := 2 * g) (by omega)
        (7 * g - 1 + 1 + 1 - (2 * (2 * g) + 1) + i)
      by_cases h5 : i ≤ g
      · have := three_le_minPlus (h := 2 * g) (u := 7 * g - 1 + 1 + 1 - i) (by omega) (by omega)
        omega
      · have := h4.2 (by omega)
        omega
    · rw [h1, hs]
      have h3 := minPlus_le (h := 2 * g) (u := 7 * g - 1 + 1) (i := g) (by omega) hg (by omega)
      rw [show 7 * g - 1 + 1 - g = 3 * (2 * g) by omega,
        minPlus_of_lt (show 7 * g - 1 + 1 - (2 * (2 * g) + 1) + g < 2 * (2 * g) + 1 by omega)] at h3
      have := minPlus_three_h (h := 2 * g) (by omega)
      omega
  omega

/-- The value of `tau` for `r = 3` and `n = 2`. -/
theorem tau_two (hk : 1 ≤ k) (hp2 : p = 2) (hm : p ^ k = 2) : tau p (p ^ k) 3 = 4 := by
  have hs : shift p = 1 := by rw [hp2]; rfl
  have h1 : oddSpan p (p ^ k) = 2 * 1 + 1 := by rw [oddSpan, hs, hm]
  have h0 : ∀ u < 3, minPlus (2 * 1 + 1) u = 1 := fun u hu => minPlus_of_lt (by omega)
  have key : ∀ u, 3 ≤ u → minPlus (2 * 1 + 1) u =
      minPlus (2 * 1 + 1) (u - 1) + minPlus (2 * 1 + 1) (u - 3 + 1) := by
    intro u hu
    obtain ⟨i, hi1, hi2, hi⟩ := minPlus_eq (h := 1) le_rfl (show 2 * 1 + 1 ≤ u by omega)
    obtain rfl : i = 1 := by omega
    exact hi
  have h3 : minPlus (2 * 1 + 1) 3 = 2 := by rw [key 3 le_rfl, h0 _ (by omega), h0 _ (by omega)]
  have h4 : minPlus (2 * 1 + 1) 4 = 3 := by rw [key 4 (by omega), h3, h0 _ (by omega)]
  have h5 : minPlus (2 * 1 + 1) 5 = 5 := by rw [key 5 (by omega), h4, h3]
  refine tau_eq (t := 3) hk ?_ ?_
  · rw [h1, hs, h5]
    norm_num
  · rw [h1, hs, h4]

end OneSmallMatrixGroupDecidesWordCellularAutomata
