/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Lower
public import OneSmallMatrixGroupDecidesWordCellularAutomata.Growth
public import OneSmallMatrixGroupDecidesWordCellularAutomata.Powers
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Set.Finite.List

/-!
# The rate gap and the bounds in characteristic two

Section 7 of the written proof and Part 5. Let `p` be prime, `n = p ^ k` with `k ≥ 1`, and let `p`
divide `s(W)`, with `9` dividing `s(W)` if `p = n = 3`. If `W` is not full, the bounds for the
degrees grow like the powers of a number larger than the growth constant. The inequalities needed
hold for all numbers near the growth constant, because apart from the critical pairs they are strict
there; the critical pairs are treated directly.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

/-! ## 1. Exponential bounds for the degrees -/

/-- Exponential growth of the bounds: `μ` is the factor per time step and `ν` the factor per order
of the difference. -/
theorem erases_of_growth (hk : 1 ≤ k) (W : Word) {a : ℕ} (hs : ((p ^ a : ℕ) : ℤ) ∣ exponentSum W)
    {exc : Prop} (hexc : exc → (pairSum W : ZMod p) = 0) {μ ν : ℝ} (hμ : 0 < μ) (hν : 1 < ν)
    (h1 : (indexSum W : ZMod p) ≠ 0 → μ ≤ ν)
    (h2 : ∀ j < p ^ k, ∀ L : List ℕ, (∀ b ∈ L, b < p ^ k) → Adm (p ^ k) (p ^ a) exc j L →
      μ * ν ^ j ≤ (L.map fun b => ν ^ b).sum) {r t : ℕ}
    (hr : (r : ℝ) * ν ^ (p ^ k - 1) < μ ^ t) :
    ErasesAt (p ^ k) W (unitriangularGroup p r) t := by
  have hn := two_le_pow p hk
  have hpos : 0 < p ^ k := pow_pos hp.out.pos k
  have hν0 : 0 < ν := by linarith
  set c : ℝ := (ν ^ (p ^ k - 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  intro x
  funext i
  have key := engine (p := p) (k := k) hk (degFil p r) (inc p r) x W hs hexc
    (fun t j => ⌈c * μ ^ t * ν ^ j⌉₊)
    (by
      intro j hj i
      refine (degFil p r).anti ?_ (dl_pow_pt _ (fun i => inc_mem_deg (x i)) j i)
      rw [Nat.ceil_le, pow_zero, mul_one, Nat.cast_one, hc, inv_mul_le_one₀ (by positivity)]
      exact pow_le_pow_right₀ hν.le (by omega))
    (by
      intro h t j _
      refine Nat.ceil_mono ?_
      have h3 := h1 h
      have h4 : c * μ ^ (t + 1) * ν ^ j = c * μ ^ t * ν ^ j * μ := by ring
      have h5 : c * μ ^ t * ν ^ (j + 1) = c * μ ^ t * ν ^ j * ν := by ring
      rw [h4, h5]
      exact mul_le_mul_of_nonneg_left h3 (by positivity))
    (by
      intro t j L hj hL hadm
      have h3 := h2 j hj L hL hadm
      have h4 : ∀ L : List ℕ, c * μ ^ t * (L.map fun b => ν ^ b).sum ≤
          ((L.map fun j => ⌈c * μ ^ t * ν ^ j⌉₊).sum : ℕ) := by
        intro L
        induction L with
        | nil => simp
        | cons a L ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
          exact add_le_add (Nat.le_ceil _) ih
      rw [Nat.ceil_le]
      refine le_trans ?_ (h4 L)
      have h5 : c * μ ^ (t + 1) * ν ^ j = c * μ ^ t * (μ * ν ^ j) := by ring
      rw [h5]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)) t 0 hpos i
  refine eq_one_of_mem_deg ?_ key
  rw [Nat.lt_ceil, pow_zero, mul_one, hc, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  exact hr

/-! ## 2. Perturbation of the strict inequalities -/

theorem finite_lists (n N : ℕ) : {L : List ℕ | (∀ b ∈ L, b < n) ∧ L.length ≤ N}.Finite := by
  refine ((List.finite_length_le (Fin n) N).image (List.map Fin.val)).subset ?_
  rintro L ⟨h1, h2⟩
  refine ⟨L.pmap Fin.mk h1, by simpa using h2, ?_⟩
  rw [List.map_pmap]
  simp

/-- Apart from the critical pairs, the inequalities that `erases_of_growth` needs hold near the
growth constant. -/
theorem eventually_adm {n e h q : ℕ} (hm : n + e = 2 * h + 1) (hh : 1 ≤ h) {l : ℝ} (h1 : 1 < l)
    (h2 : l < 2) (hl : l ^ (h + 1) = l + 1)
    (hq : (4 ≤ q ∨ (3 ≤ q ∧ 5 ≤ n)) ∨ (2 ≤ q ∧ e = 1)) (exc : Prop) {μ : ℝ → ℝ}
    (hμ : ContinuousAt μ l) (hμl : μ l = l) :
    ∀ᶠ ν in 𝓝 l, ∀ j < n, ∀ L : List ℕ, (∀ b ∈ L, b < n) → Adm n q exc j L →
      (j + 1 < n ∨ ¬ (L.length = 2 ∧ L.sum + 2 * e = n + e)) →
      μ ν * ν ^ j ≤ (L.map fun b => ν ^ b).sum := by
  have hcont : ∀ L : List ℕ, Continuous fun ν : ℝ => (L.map fun b => ν ^ b).sum := by
    intro L
    induction L with
    | nil => simpa using continuous_const
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (continuous_pow a).add ih
  have hfin : ∀ᶠ ν in 𝓝 l, ∀ j ∈ Set.Iio n, ∀ L ∈ {L : List ℕ | (∀ b ∈ L, b < n) ∧ L.length ≤ 2 ^ n},
      Adm n q exc j L → (j + 1 < n ∨ ¬ (L.length = 2 ∧ L.sum + 2 * e = n + e)) →
      μ ν * ν ^ j ≤ (L.map fun b => ν ^ b).sum := by
    rw [eventually_all_finite (Set.finite_Iio n)]
    intro j hj
    rw [eventually_all_finite (finite_lists n (2 ^ n))]
    rintro L ⟨hL, -⟩
    by_cases ha : Adm n q exc j L ∧ (j + 1 < n ∨ ¬ (L.length = 2 ∧ L.sum + 2 * e = n + e))
    · have h3 := list_adm_lt (φ := fun a : ℕ => l ^ a) (by rw [hm]; exact sub_root h1 hl) hj hL
        (by omega) hq ha.1 ha.2
      have h4 : l ^ (j + 1) < (L.map fun b => l ^ b).sum := by
        have h5 : (L.map fun b => l ^ (e + b)).sum = l ^ e * (L.map fun b => l ^ b).sum := by
          rw [← List.sum_map_mul_left]
          simp only [pow_add]
        rw [h5, pow_add] at h3
        exact lt_of_mul_lt_mul_left h3 (by positivity)
      have h5 : μ l * l ^ j < (L.map fun b => l ^ b).sum := by
        rwa [hμl, ← pow_succ']
      have h6 : ContinuousAt (fun ν => μ ν * ν ^ j) l := hμ.mul (continuous_pow j).continuousAt
      filter_upwards [h6.eventually_lt (hcont L).continuousAt h5] with ν hν _ _
      exact hν.le
    · exact Eventually.of_forall fun ν h3 h4 => absurd ⟨h3, h4⟩ ha
  have hμ2 : ∀ᶠ ν in 𝓝 l, μ ν < 2 := hμ.eventually_lt continuousAt_const (by rwa [hμl])
  filter_upwards [hfin, hμ2, eventually_gt_nhds h1, eventually_lt_nhds h2] with ν h3 h4 h5 h6
  intro j hj L hL ha hc
  by_cases hlen : L.length ≤ 2 ^ n
  · exact h3 j hj L ⟨hL, hlen⟩ ha hc
  · have h7 : (L.length : ℝ) ≤ (L.map fun b => ν ^ b).sum := by
      have := List.card_nsmul_le_sum (L.map fun b => ν ^ b) 1 (by
        intro y hy
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        exact one_le_pow₀ h5.le)
      simpa using this
    have h8 : ν ^ j ≤ 2 ^ j := pow_le_pow_left₀ (by linarith) h6.le j
    have h9 : (2 : ℝ) * 2 ^ j ≤ 2 ^ n := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h10 : (2 : ℝ) ^ n ≤ L.length := by exact_mod_cast (not_le.1 hlen).le
    have h11 : 0 < ν ^ j := by positivity
    nlinarith

/-! ## 3. Faster growth for words that are not full -/

/-- The factor per time step in the case that `p` divides `c(W)`. -/
theorem factor_gt {h : ℕ} (hh : 1 ≤ h) {l ν : ℝ} (h1 : 1 < l) (hl : l ^ (h + 1) = l + 1)
    (hν : 0 < ν) (hlt : ν < l) : l < (1 + ν) / ν ^ h := by
  rw [lt_div_iff₀ (by positivity)]
  obtain ⟨d, rfl⟩ : ∃ d, h = d + 1 := ⟨h - 1, by omega⟩
  have h2 : ν ^ d ≤ l ^ d := pow_le_pow_left₀ hν.le hlt.le d
  have h3 : l ^ (d + 1 + 1) = l ^ d * l * l := by ring
  have h4 : ν ^ (d + 1) = ν ^ d * ν := by ring
  have h5 : 0 < l ^ d := by positivity
  rw [h3] at hl
  rw [h4]
  have h6 : l * (ν ^ d * ν) ≤ l * (l ^ d * ν) := by gcongr
  have h7 : l * (l * (l ^ d * ν)) = (l + 1) * ν := by rw [← hl]; ring
  have h8 : l * (l * (l ^ d * ν)) < l * (1 + ν) := by rw [h7]; nlinarith
  exact h6.trans_lt (lt_of_mul_lt_mul_left h8 (by linarith))

/-- The bound with `ν = 2 ^ (2 / n)` for `p = 2` and exponent sum divisible by `4`. -/
theorem erases_four_growth (hk : 1 ≤ k) (hp2 : p = 2) (W : Word) (hs : (4 : ℤ) ∣ exponentSum W)
    {ν : ℝ} (hν : 1 < ν) {N : ℕ} (hN : p ^ k = 2 * N) (hνN : ν ^ N = 2) {r t : ℕ}
    (hr : (r : ℝ) * ν ^ (p ^ k - 1) < ν ^ t) : ErasesAt (p ^ k) W (unitriangularGroup p r) t := by
  have hn := two_le_pow p hk
  refine erases_of_growth hk W (a := 2) (by rw [hp2]; exact_mod_cast hs) (exc := False)
    (fun h => h.elim) (by linarith) hν (fun _ => le_rfl) (fun j hj L hL hadm => ?_) hr
  have hsub : Sub (p ^ k + 0) (fun a : ℕ => ν ^ a) := by
    rw [add_zero]
    refine sub_pow hν fun i j hij _ _ => ?_
    have h1 : ν ^ i * ν ^ j = 4 := by
      rw [← pow_add, hij, hN, mul_comm, pow_mul, hνN]
      norm_num
    have h2 : ν ^ p ^ k = 4 := by rw [← hij, pow_add, h1]
    have h3 : 0 < ν ^ i := by positivity
    have h4 : 0 < ν ^ j := by positivity
    rw [h2]
    nlinarith [sq_nonneg (ν ^ i - ν ^ j)]
  have h1 := list_adm hsub hj hL (by omega) (q := p ^ 2) (by rw [hp2]; norm_num)
    (by rw [hp2]; norm_num) hadm
  simp only [zero_add] at h1
  rwa [← pow_succ']

theorem exists_root_two {N : ℕ} (hN : 1 ≤ N) : ∃ ν : ℝ, 1 < ν ∧ ν ^ N = 2 := by
  refine ⟨(2 : ℝ) ^ ((N : ℝ)⁻¹), Real.one_lt_rpow (by norm_num) (by positivity), ?_⟩
  exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)

/-- For words that are not full the bounds grow faster than the powers of the growth constant. -/
theorem exists_faster (hk : 1 ≤ k) (W : Word) (hs : (p : ℤ) ∣ exponentSum W)
    (h9 : p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W) (hf : ¬ IsFull p W) :
    ∃ μ C : ℝ, growthRoot (oddSpan p (p ^ k)) < μ ∧ 0 < C ∧ ∀ r t : ℕ, (r : ℝ) * C < μ ^ t →
      ErasesAt (p ^ k) W (unitriangularGroup p r) t := by
  obtain ⟨h, hh, hm⟩ := exists_half p hk
  have hm' : oddSpan p (p ^ k) = 2 * h + 1 := hm
  rw [hm']
  obtain ⟨h1, h2, hl⟩ := growthRoot_spec hh
  set l := growthRoot (2 * h + 1) with hldef
  have hn := two_le_pow p hk
  have hp2 := hp.out.two_le
  have hl0 : 0 < l := by linarith
  by_cases h4 : p = 2 ∧ (4 : ℤ) ∣ exponentSum W
  · obtain ⟨ν, hν1, hν2⟩ := exists_root_two hh
    have hsh : shift p = 1 := by rw [h4.1]; rfl
    refine ⟨ν, ν ^ (p ^ k - 1), ?_, by positivity, fun r t hr =>
      erases_four_growth hk h4.1 W h4.2 hν1 (N := h) (by omega) hν2 hr⟩
    by_contra h5
    have h6 : ν ^ (h + 1) - ν ≤ l ^ (h + 1) - l := by
      rcases eq_or_lt_of_le (not_lt.1 h5) with h7 | h7
      · rw [h7]
      · exact (root_strict hh hν1.le h7).le
    rw [hl, pow_succ, hν2] at h6
    linarith
  · -- the exponent of the pure power
    obtain ⟨a, ha, hs'⟩ : ∃ a : ℕ,
        ((4 ≤ p ^ a ∨ (3 ≤ p ^ a ∧ 5 ≤ p ^ k)) ∨ (2 ≤ p ^ a ∧ shift p = 1)) ∧
        ((p ^ a : ℕ) : ℤ) ∣ exponentSum W := by
      rcases hp.out.eq_two_or_odd' with h5 | ho
      · exact ⟨1, Or.inr ⟨by rw [pow_one]; exact hp2, by rw [h5]; rfl⟩, by simpa using hs⟩
      · by_cases h33 : p = 3 ∧ p ^ k = 3
        · refine ⟨2, Or.inl (Or.inl ?_), ?_⟩
          · rw [h33.1]; norm_num
          · rw [h33.1]
            have := h9 h33
            norm_num
            exact this
        · refine ⟨1, Or.inl ?_, by simpa using hs⟩
          rw [pow_one]
          by_cases h6 : 4 ≤ p
          · exact Or.inl h6
          · right
            have h7 : p ≠ 2 := by
              rintro rfl
              exact absurd ho (by decide)
            have h5 : p = 3 := by omega
            subst h5
            refine ⟨le_rfl, ?_⟩
            obtain ⟨c, hc⟩ := ho.pow (n := k)
            have : 3 ^ k ≠ 3 := fun h6 => h33 ⟨rfl, h6⟩
            omega
    by_cases hc : (indexSum W : ZMod p) = 0
    · -- `p` divides `c(W)`
      have hμl : (1 + l) / l ^ h = l := by
        rw [div_eq_iff (by positivity), ← pow_succ', hl, add_comm]
      have hμ : ContinuousAt (fun ν : ℝ => (1 + ν) / ν ^ h) l :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
      have hev := eventually_adm hm hh h1 h2 hl ha False hμ hμl
      obtain ⟨ν, ⟨hν1, hν2⟩, hν3⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        ((eventually_gt_nhds h1).filter_mono nhdsWithin_le_nhds) |>.and
          (self_mem_nhdsWithin (a := l) (s := Set.Iio l))).exists
      have hν3 : ν < l := hν3
      have hν0 : 0 < ν := by linarith
      refine ⟨(1 + ν) / ν ^ h, ν ^ (p ^ k - 1), factor_gt hh h1 hl hν0 hν3, by positivity,
        fun r t hr => erases_of_growth hk W hs' (exc := False) (fun h => h.elim) (by positivity)
          hν2 (fun h => absurd hc h) (fun j hj L hL hadm => ?_) hr⟩
      by_cases hcr : j + 1 < p ^ k ∨ ¬ (L.length = 2 ∧ L.sum + 2 * shift p = p ^ k + shift p)
      · exact hν1 j hj L hL hadm hcr
      · push Not at hcr
        obtain ⟨hj1, hlen, hsum⟩ := hcr
        obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hlen
        simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil] at hsum ⊢
        have h5 := pow_pair hν2.le (h := h) (i := a + shift p) (j := b + shift p) (by omega)
        have h6 : (1 + ν) / ν ^ h * ν ^ j * ν ^ shift p = ν ^ h + ν ^ (h + 1) := by
          rw [mul_assoc, ← pow_add, show j + shift p = h + h by omega, pow_add]
          field_simp
          ring
        rw [← h6, pow_add ν a, pow_add ν b, ← add_mul] at h5
        exact le_of_mul_le_mul_right h5 (by positivity)
    · -- `p` divides `A(W)`
      have ho : Odd p := by
        rcases hp.out.eq_two_or_odd' with h5 | ho
        · exfalso
          have h6 : ¬ (4 : ℤ) ∣ exponentSum W := fun h7 => h4 ⟨h5, h7⟩
          have h7 : (2 : ℤ) ∣ exponentSum W := by
            rw [h5] at hs
            exact_mod_cast hs
          refine hf (Or.inr ⟨h5, by omega, ?_⟩)
          rw [← Int.not_even_iff_odd, even_iff_two_dvd]
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd, h5] at hc
          exact_mod_cast hc
        · exact ho
      have hA : (pairSum W : ZMod p) = 0 := by
        by_contra h5
        refine hf (Or.inl ⟨ho, hs, ?_⟩)
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul]
        exact mul_ne_zero hc h5
      have hsh := shift_odd ho
      have hev := eventually_adm hm hh h1 h2 hl ha True (μ := fun ν => ν) continuousAt_id rfl
      obtain ⟨ν, hν1, hν3⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := l) (s := Set.Ioi l))).exists
      have hν3 : l < ν := hν3
      refine ⟨ν, ν ^ (p ^ k - 1), hν3, pow_pos (by linarith) _, fun r t hr =>
        erases_of_growth hk W hs' (exc := True) (fun _ => hA) (by linarith) (by linarith)
          (fun _ => le_rfl) (fun j hj L hL hadm => hν1 j hj L hL hadm ?_) hr⟩
      by_cases h5 : j + 1 < p ^ k
      · exact Or.inl h5
      · right
        rintro ⟨h6, h7⟩
        rcases hadm with ⟨h8, h9'⟩ | ⟨h8, h9', h10⟩ | ⟨h8, h9'⟩
        · omega
        · exact h10 ⟨trivial, by omega, h6, by omega⟩
        · omega

/-! ## 4. Finite extinction times and the upper limit -/

theorem exists_time (hk : 1 ≤ k) (W : Word) (hs : (p : ℤ) ∣ exponentSum W) (r : ℕ) :
    ∃ t : ℕ, extinctionTime p (p ^ k) W r = (t : ℕ∞) := by
  have h1 := extinctionTime_le (erases_unitriangular hk W hs r)
  exact ⟨_, (ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top _) h1)).symm⟩

/-- The rate gap for words that are not full. -/
theorem limsup_lt (hk : 1 ≤ k) (W : Word) (hs : (p : ℤ) ∣ exponentSum W)
    (h9 : p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W) (hf : ¬ IsFull p W) :
    limsup (fun r : ℕ =>
        ((((extinctionTime p (p ^ k) W r).toNat : ℝ) / Real.log r : ℝ) : EReal)) atTop <
      ((1 / Real.log (growthRoot (oddSpan p (p ^ k))) : ℝ) : EReal) := by
  obtain ⟨μ, C, h1, hC, h2⟩ := exists_faster hk W hs h9 hf
  obtain ⟨h, hh, hm⟩ := exists_half p hk
  have h3 : 1 < growthRoot (oddSpan p (p ^ k)) := by
    rw [oddSpan, hm]
    exact (growthRoot_spec hh).1
  set l := growthRoot (oddSpan p (p ^ k)) with hl
  have h4 : 0 < Real.log l := Real.log_pos h3
  have h5 : Real.log l < Real.log μ := Real.log_lt_log (by linarith) h1
  have h6 : 0 < Real.log μ := h4.trans h5
  obtain ⟨c, hc1, hc2⟩ := exists_between (one_div_lt_one_div_of_lt h4 h5)
  have hr : Tendsto (fun r : ℕ => Real.log r) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun r : ℕ => 1 / Real.log μ + (Real.log C / Real.log μ + 1) / Real.log r)
      atTop (𝓝 (1 / Real.log μ)) := by
    have := (tendsto_const_nhds (x := 1 / Real.log μ)).add
      ((tendsto_const_nhds (x := Real.log C / Real.log μ + 1)).div_atTop hr)
    simpa using this
  refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) (EReal.coe_lt_coe_iff.2 hc2)
  filter_upwards [hr.eventually_gt_atTop 0, eventually_ge_atTop 1, hlim.eventually_lt_const hc1]
    with r hr0 hr1 hr2
  refine EReal.coe_le_coe_iff.2 (le_trans ?_ hr2.le)
  obtain ⟨t, ht⟩ := exists_time hk W hs r
  rw [ht, ENat.toNat_coe]
  have h7 := (erasesAt_of_eq ht).2
  have hr3 : (0 : ℝ) < r := by exact_mod_cast hr1
  have h8 : (t : ℝ) * Real.log μ ≤ Real.log r + Real.log C + Real.log μ := by
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · by_contra h10
      push Not at h10
      have h11 : (r : ℝ) * C < μ ^ 0 := by
        rw [pow_zero, ← Real.log_neg_iff (by positivity),
          Real.log_mul (by positivity) (by positivity)]
        simp at h10
        linarith
      have h12 := h2 r 0 h11
      -- the identity is not the only configuration
      obtain ⟨g, hg⟩ := exists_order (p := p) (r := r) (a := 0) (by simpa using hr1)
      have h13 : g = 1 := congrFun (h12 fun _ => g) 0
      have h14 := hg 1 (by rw [h13, one_zpow])
      have h15 := Int.le_of_dvd one_pos h14
      have := hp.out.two_le
      simp at h15
      omega
    · have h10 : ¬ (r : ℝ) * C < μ ^ (t - 1) := fun h11 => h7 (t - 1) (by omega) (h2 r _ h11)
      have h11 := Real.log_le_log (pow_pos (by linarith) _) (not_lt.1 h10)
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Nat.cast_sub h0] at h11
      push_cast at h11
      linarith
  rw [div_le_iff₀ hr0]
  have h10 : (1 / Real.log μ + (Real.log C / Real.log μ + 1) / Real.log r) * Real.log r =
      (Real.log r + Real.log C + Real.log μ) / Real.log μ := by
    field_simp
    ring
  rw [h10, le_div_iff₀ h6]
  exact h8

/-! ## 5. Characteristic two -/

/-- Part 5: the upper bound from `erases_four_growth`, the lower one from `le_of_ideal`. -/
theorem four_divides (hk : 1 ≤ k) (hp2 : p = 2) (W : Word) (hs : (4 : ℤ) ∣ exponentSum W) {r t : ℕ}
    (hr : 1 ≤ r) (ht : extinctionTime p (p ^ k) W r = (t : ℕ∞)) :
    (t : ℝ) ≤ (p : ℝ) ^ k + (p : ℝ) ^ k / 2 * Real.logb 2 r ∧
      (Odd (indexSum W) → (p : ℝ) ^ k / 2 * ((⌊Real.logb 2 r⌋ : ℝ) + 1) ≤ (t : ℝ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  subst hp2
  have h1 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  obtain ⟨h3, h4⟩ := erasesAt_of_eq ht
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h5 : ((2 : ℕ) : ℝ) ^ (j + 1) / 2 = 2 ^ j := by
    push_cast
    ring
  rw [h5]
  constructor
  · obtain ⟨ν, hν1, hν2⟩ := exists_root_two h2
    have h6 : 0 < Real.log ν := Real.log_pos hν1
    have h7 : (2 : ℝ) ^ j * Real.log ν = Real.log 2 := by
      have := congrArg Real.log hν2
      rw [Real.log_pow] at this
      push_cast at this
      exact this
    have hlogr : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
    have h8 : (2 : ℝ) ^ j * Real.logb 2 r = Real.log r / Real.log ν := by
      rw [Real.logb, ← h7]
      field_simp
    rw [h8]
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · have : 0 ≤ Real.log r / Real.log ν := by positivity
      push_cast
      positivity
    · have h10 : ¬ (r : ℝ) * ν ^ (2 ^ (j + 1) - 1) < ν ^ (t - 1) := fun h11 =>
        h4 (t - 1) (by omega) (erases_four_growth hk rfl W hs hν1 h1 hν2 h11)
      have h11 := Real.log_le_log (by positivity) (not_lt.1 h10)
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Nat.cast_sub h0, Nat.cast_sub Nat.one_le_two_pow] at h11
      push_cast at h11 ⊢
      rw [← sub_le_iff_le_add', le_div_iff₀ h6]
      linarith
  · intro hc
    have h6 : (⌊Real.logb 2 r⌋ : ℝ) = Nat.log 2 r := by
      have h7 := Real.floor_logb_natCast (b := 2) (r := (r : ℝ)) (by positivity)
      rw [Nat.cast_ofNat] at h7
      rw [h7, Int.log_natCast]
      simp
    rw [h6]
    obtain ⟨g, hg⟩ := exists_order (p := 2) (r := r) (a := Nat.log 2 r)
      (Nat.pow_log_le_self 2 (by omega))
    have h7 := le_of_ideal j W hs hc (ideal_of_erased hg fun a => h3 _)
    have h8 : ((Nat.log 2 r + 1 : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ t := by exact_mod_cast h7
    push_cast at h8
    linarith

end OneSmallMatrixGroupDecidesWordCellularAutomata
