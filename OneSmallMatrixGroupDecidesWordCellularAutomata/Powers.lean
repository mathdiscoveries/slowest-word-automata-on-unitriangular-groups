/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Paths
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Configurations in the powers of one element

If all entries of a configuration are powers of one element `g`, the rule acts on the exponents by a
polynomial in the shift. This settles the one remaining path in the proof that words that are not
full already fail on one small group, and it gives the lower bound of Part 5.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset Polynomial

/-! ## 1. The polynomial of a word -/

/-- The polynomial `Σ eps_h X^(i_h)` of a word. -/
noncomputable def wordPoly (W : Word) : ℤ[X] :=
  (W.map fun l => C (l.2 : ℤ) * X ^ l.1).sum

theorem wordPoly_cons (l : ℕ × ℤˣ) (W : Word) :
    wordPoly (l :: W) = C (l.2 : ℤ) * X ^ l.1 + wordPoly W := by
  simp [wordPoly]

theorem wordPoly_eval (W : Word) : (wordPoly W).eval 1 = exponentSum W := by
  induction W with
  | nil => simp [wordPoly, exponentSum]
  | cons l W ih => rw [wordPoly_cons, eval_add, ih, exponentSum_cons]; simp

theorem wordPoly_derivative (W : Word) : (derivative (wordPoly W)).eval 1 = indexSum W := by
  induction W with
  | nil => simp [wordPoly, indexSum]
  | cons l W ih =>
    rw [wordPoly_cons, derivative_add, eval_add, ih, indexSum_cons]
    simp [derivative_X_pow]

/-- The expansion of the polynomial of a word at `1`. -/
theorem wordPoly_expand (W : Word) : ∃ ψ : ℤ[X], ψ.eval 1 = indexSum W ∧
    wordPoly W = (X - 1) * ψ + C (exponentSum W) := by
  obtain ⟨ψ, hψ⟩ := (dvd_iff_isRoot (p := wordPoly W - C (exponentSum W)) (a := 1)).2 (by
    rw [IsRoot.def, eval_sub, eval_C, wordPoly_eval, sub_self])
  rw [C_1] at hψ
  have h1 : wordPoly W = (X - 1) * ψ + C (exponentSum W) := by rw [← hψ]; ring
  refine ⟨ψ, ?_, h1⟩
  rw [← wordPoly_derivative, h1]
  simp

/-! ## 2. The action on exponents -/

variable {n : ℕ}

/-- The shift of integer configurations. -/
def zshf (n : ℕ) : Module.End ℤ (ZMod n → ℤ) where
  toFun a i := a (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zshf_pow (l : ℕ) (a : ZMod n → ℤ) (i : ZMod n) : (zshf n ^ l) a i = a (i + l) := by
  induction l generalizing i with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (zshf n ^ l) a (i + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

theorem aeval_X_pow_sub (a : ZMod n → ℤ) (β : ℤ[X]) :
    aeval (zshf n) ((X ^ n - 1) * β) a = 0 := by
  have h : aeval (zshf n) (X ^ n - 1 : ℤ[X]) = 0 := by
    refine LinearMap.ext fun a => funext fun i => ?_
    simp only [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Pi.sub_apply, zshf_pow]
    simp
  rw [map_mul, h, zero_mul, LinearMap.zero_apply]

theorem wordMap_powers {G : Type*} [Group G] (W : Word) (g : G) (a : ZMod n → ℤ) :
    wordMap n W (fun i => g ^ a i) = fun i => g ^ (aeval (zshf n) (wordPoly W) a i) := by
  induction W with
  | nil =>
    funext i
    simp [wordMap, wordPoly]
  | cons l W ih =>
    have h1 : wordMap n (l :: W) (fun i => g ^ a i) = fun i =>
        (g ^ a (i + (l.1 : ZMod n))) ^ (l.2 : ℤ) * wordMap n W (fun i => g ^ a i) i := by
      funext i
      simp [wordMap]
    rw [h1, ih]
    funext i
    rw [← zpow_mul, ← zpow_add, wordPoly_cons]
    congr 1
    rw [map_add, map_mul, map_pow, aeval_X, aeval_C, LinearMap.add_apply, Pi.add_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, zshf_pow, smul_eq_mul,
      mul_comm]

theorem iterate_powers {G : Type*} [Group G] (W : Word) (g : G) (a : ZMod n → ℤ) (t : ℕ) :
    (wordMap n W)^[t] (fun i => g ^ a i) =
      fun i => g ^ (aeval (zshf n) (wordPoly W ^ t) a i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, wordMap_powers, pow_succ', map_mul]
    rfl

/-- If the power of the polynomial lies in the ideal of `q` and `X ^ n - 1`, all configurations of
powers of an element of order dividing `q` are erased. -/
theorem powers_erased {G : Type*} [Group G] {W : Word} {g : G} {q : ℕ} (hg : g ^ q = 1) {t : ℕ}
    (h : ∃ α β : ℤ[X], wordPoly W ^ t = C (q : ℤ) * α + (X ^ n - 1) * β) (a : ZMod n → ℤ) :
    (wordMap n W)^[t] (fun i => g ^ a i) = 1 := by
  obtain ⟨α, β, h⟩ := h
  rw [iterate_powers, h]
  funext i
  rw [map_add, LinearMap.add_apply, Pi.add_apply, aeval_X_pow_sub, Pi.zero_apply, add_zero, map_mul,
    aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
    zpow_mul, zpow_natCast, hg, one_zpow, Pi.one_apply]

/-- Conversely, erasure of the powers of an element of order divisible by `q` puts the power of the
polynomial into that ideal. -/
theorem ideal_of_erased [NeZero n] {G : Type*} [Group G] {W : Word} {g : G} {q : ℕ}
    (hg : ∀ z : ℤ, g ^ z = 1 → (q : ℤ) ∣ z) {t : ℕ}
    (h : ∀ a : ZMod n → ℤ, (wordMap n W)^[t] (fun i => g ^ a i) = 1) :
    ∃ α β : ℤ[X], wordPoly W ^ t = C (q : ℤ) * α + (X ^ n - 1) * β := by
  have hn : n ≠ 0 := NeZero.ne n
  have hmon : (X ^ n - 1 : ℤ[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℤ) hn
  set R := wordPoly W ^ t %ₘ (X ^ n - 1) with hR
  have h1 : wordPoly W ^ t = R + (X ^ n - 1) * (wordPoly W ^ t /ₘ (X ^ n - 1)) :=
    (modByMonic_add_div _ _).symm
  have hdeg : R.natDegree < n := by
    have h2 := natDegree_modByMonic_lt (wordPoly W ^ t) hmon (by
      intro h3
      have h4 := congrArg natDegree h3
      rw [natDegree_one] at h4
      have h5 : (X ^ n - 1 : ℤ[X]).natDegree = n := by
        simpa using natDegree_X_pow_sub_C (n := n) (r := (1 : ℤ))
      omega)
    have h5 : (X ^ n - 1 : ℤ[X]).natDegree = n := by
      simpa using natDegree_X_pow_sub_C (n := n) (r := (1 : ℤ))
    rwa [h5] at h2
  have h2 : ∀ j, (q : ℤ) ∣ R.coeff j := by
    intro j
    by_cases hj : j < n
    · have h3 := congrFun (h (Pi.single 0 1)) (-(j : ZMod n))
      rw [iterate_powers, h1, map_add] at h3
      simp only [LinearMap.add_apply, Pi.add_apply, aeval_X_pow_sub, Pi.zero_apply, add_zero,
        Pi.one_apply] at h3
      have h4 := hg _ h3
      have h5 : aeval (zshf n) R (Pi.single 0 1) (-(j : ZMod n)) = R.coeff j := by
        rw [aeval_eq_sum_range' hdeg]
        simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
          zshf_pow, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b hb hbj
          rw [Pi.single_eq_of_ne, mul_zero]
          intro h6
          apply hbj
          have h7 : (b : ZMod n) = j := by
            rw [neg_add_eq_zero] at h6
            exact h6.symm
          have h8 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h7
          rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 hb), Nat.mod_eq_of_lt hj] at h8
        · intro h6
          exact absurd (Finset.mem_range.2 hj) h6
      rwa [h5] at h4
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _
  obtain ⟨α, hα⟩ := C_dvd_iff_dvd_coeff _ _ |>.2 h2
  exact ⟨α, _, by rw [← hα]; exact h1⟩

/-! ## 3. Powers of the polynomial -/

theorem base_pow (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (hp2 : p ≠ 2) :
    ∃ ρ : ℤ[X], (X - 1 : ℤ[X]) ^ p ^ k = X ^ p ^ k - 1 + C (p : ℤ) * ρ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (X : ℤ[X]) (-1) k
  refine ⟨X * -1 * r, ?_⟩
  have ho : Odd (p ^ k) := (hp.out.eq_two_or_odd'.resolve_left hp2).pow
  rw [sub_eq_add_neg, hr, ho.neg_one_pow]
  simp only [map_natCast]
  ring

theorem base_two (j : ℕ) :
    ∃ ρ : ℤ[X], (X - 1 : ℤ[X]) ^ 2 ^ j = X ^ 2 ^ j + 1 + 2 * ρ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq Nat.prime_two (X : ℤ[X]) (-1) j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨-1, by ring⟩
  · refine ⟨X * -1 * r, ?_⟩
    have he : Even (2 ^ j) := (Nat.even_pow' (by omega)).2 even_two
    rw [sub_eq_add_neg, hr, he.neg_one_pow]
    push_cast
    ring

/-- For odd `p`, `n = p ^ k` sites and exponent sum divisible by `p`, configurations of powers of an
element of order `p` are erased after `n` steps. -/
theorem ideal_odd (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (hp2 : p ≠ 2) (W : Word)
    (hs : (p : ℤ) ∣ exponentSum W) {t : ℕ} (ht : p ^ k ≤ t) :
    ∃ α β : ℤ[X], wordPoly W ^ t = C (p : ℤ) * α + (X ^ p ^ k - 1) * β := by
  obtain ⟨ψ, -, hψ⟩ := wordPoly_expand W
  obtain ⟨s, hs⟩ := hs
  obtain ⟨ρ, hρ⟩ := base_pow p k hp2
  obtain ⟨γ, hγ⟩ := sub_dvd_pow_sub_pow (wordPoly W) ((X - 1) * ψ) (p ^ k)
  have h1 : wordPoly W - (X - 1) * ψ = C (p : ℤ) * C s := by
    rw [hψ, hs, C_mul]
    ring
  rw [h1, mul_pow, hρ] at hγ
  refine ⟨(C s * γ + ρ * ψ ^ p ^ k) * wordPoly W ^ (t - p ^ k),
    ψ ^ p ^ k * wordPoly W ^ (t - p ^ k), ?_⟩
  have h2 : wordPoly W ^ p ^ k = C (p : ℤ) * (C s * γ + ρ * ψ ^ p ^ k) +
      (X ^ p ^ k - 1) * ψ ^ p ^ k := by linear_combination hγ
  rw [← Nat.add_sub_cancel' ht, pow_add, h2]
  simp only [Nat.add_sub_cancel_left]
  ring

/-- For `p = 2` and exponent sum divisible by `4`, configurations of powers of an element of order
`4` are erased after `3 n / 2` steps. -/
theorem ideal_four (j : ℕ) (W : Word) (hs : (4 : ℤ) ∣ exponentSum W) {t : ℕ} (ht : 3 * 2 ^ j ≤ t) :
    ∃ α β : ℤ[X], wordPoly W ^ t = C ((4 : ℕ) : ℤ) * α + (X ^ 2 ^ (j + 1) - 1) * β := by
  obtain ⟨ψ, -, hψ⟩ := wordPoly_expand W
  obtain ⟨s, hs⟩ := hs
  obtain ⟨ρ, hρ⟩ := base_two j
  obtain ⟨γ, hγ⟩ := sub_dvd_pow_sub_pow (wordPoly W) ((X - 1) * ψ) (3 * 2 ^ j)
  have h4 : (C ((4 : ℕ) : ℤ) : ℤ[X]) = 4 := by simp
  have h1 : wordPoly W - (X - 1) * ψ = 4 * C s := by
    rw [hψ, hs, C_mul]
    have : (C (4 : ℤ) : ℤ[X]) = 4 := by simp
    rw [this]
    ring
  have h3 : (X - 1 : ℤ[X]) ^ (3 * 2 ^ j) = (X ^ 2 ^ j + 1 + 2 * ρ) ^ 3 := by
    rw [mul_comm, pow_mul, hρ]
  have h5 : (X : ℤ[X]) ^ 2 ^ (j + 1) = (X ^ 2 ^ j) ^ 2 := by rw [← pow_mul, pow_succ]
  rw [h1, mul_pow, h3] at hγ
  rw [h4, h5]
  generalize (X : ℤ[X]) ^ 2 ^ j = u at *
  have h2 : wordPoly W ^ (3 * 2 ^ j) =
      4 * (C s * γ + ((u + 1) + 3 * ρ * (u + 1) + 3 * ρ ^ 2 * (u + 1) + 2 * ρ ^ 3) *
        ψ ^ (3 * 2 ^ j)) + (u ^ 2 - 1) * ((u + 3 + 6 * ρ) * ψ ^ (3 * 2 ^ j)) := by
    linear_combination hγ
  refine ⟨(C s * γ + ((u + 1) + 3 * ρ * (u + 1) + 3 * ρ ^ 2 * (u + 1) + 2 * ρ ^ 3) *
        ψ ^ (3 * 2 ^ j)) * wordPoly W ^ (t - 3 * 2 ^ j),
    ((u + 3 + 6 * ρ) * ψ ^ (3 * 2 ^ j)) * wordPoly W ^ (t - 3 * 2 ^ j), ?_⟩
  rw [← Nat.add_sub_cancel' ht, pow_add, h2]
  simp only [Nat.add_sub_cancel_left]
  ring

/-- The lower bound in Section 8 of the written proof: the power of the polynomial lies in the ideal
of `2 ^ a` and `X ^ n - 1` only from the exponent `a n / 2` on. The argument uses the factor
`X ^ (n / 2) + 1` of `X ^ n - 1` and values at `1` in place of the ring of cyclotomic integers. -/
theorem le_of_ideal (j : ℕ) (W : Word) (hs : (4 : ℤ) ∣ exponentSum W) (hc : Odd (indexSum W))
    {a t : ℕ} (h : ∃ α β : ℤ[X],
      wordPoly W ^ t = C ((2 ^ a : ℕ) : ℤ) * α + (X ^ 2 ^ (j + 1) - 1) * β) :
    a * 2 ^ j ≤ t := by
  by_contra hlt
  obtain ⟨α, β, h⟩ := h
  obtain ⟨ψ, hψ1, hψ⟩ := wordPoly_expand W
  obtain ⟨s, hs⟩ := hs
  obtain ⟨σ, hσ⟩ := base_two j
  obtain ⟨γ, hγ⟩ := sub_dvd_pow_sub_pow (wordPoly W) ((X - 1) * ψ) (2 ^ j)
  have h4 : (C (4 : ℤ) : ℤ[X]) = 4 := by simp
  have h1 : wordPoly W - (X - 1) * ψ = 4 * C s := by
    rw [hψ, hs, C_mul, h4]
    ring
  rw [h1, mul_pow, hσ] at hγ
  have hσ1 : σ.eval 1 = -1 := by
    have h2 := congrArg (eval 1) hσ
    simp only [eval_pow, eval_sub, eval_X, eval_one, sub_self, eval_add, one_pow, eval_mul,
      eval_ofNat] at h2
    rw [zero_pow (by positivity)] at h2
    omega
  set ρ := σ * ψ ^ 2 ^ j + 2 * (C s * γ) with hρ
  set Φ : ℤ[X] := X ^ 2 ^ j + 1 with hΦ
  have h2 : wordPoly W ^ 2 ^ j = Φ * ψ ^ 2 ^ j + 2 * ρ := by
    rw [hρ]
    linear_combination hγ
  have hρ1 : Odd (ρ.eval 1) := by
    rw [hρ]
    simp only [eval_add, eval_mul, eval_pow, hσ1, hψ1, eval_ofNat, eval_C]
    refine Odd.add_even ?_ (even_two_mul _)
    exact (Odd.mul (by decide) hc.pow)
  have hmon : Φ.Monic := by
    have := monic_X_pow_add_C (1 : ℤ) (n := 2 ^ j) (by positivity)
    simpa [hΦ] using this
  -- both expressions for the power of exponent `a n / 2`
  obtain ⟨δ₁, hδ₁⟩ := sub_dvd_pow_sub_pow (wordPoly W ^ 2 ^ j) (2 * ρ) a
  have h5 : wordPoly W ^ 2 ^ j - 2 * ρ = Φ * ψ ^ 2 ^ j := by rw [h2]; ring
  rw [h5] at hδ₁
  have hq : (C ((2 ^ a : ℕ) : ℤ) : ℤ[X]) = 2 ^ a := by simp
  obtain ⟨c, hc'⟩ : ∃ c, a * 2 ^ j = t + 1 + c := ⟨a * 2 ^ j - (t + 1), by omega⟩
  have h6 : (wordPoly W ^ 2 ^ j) ^ a = wordPoly W * (wordPoly W ^ c * wordPoly W ^ t) := by
    rw [← pow_mul, mul_comm, hc']
    ring
  have h7 : (X : ℤ[X]) ^ 2 ^ (j + 1) - 1 = Φ * (X ^ 2 ^ j - 1) := by
    rw [pow_succ, pow_mul, hΦ]
    ring
  rw [h, hq, h7] at h6
  have h8 : (2 : ℤ[X]) ^ a * (ρ ^ a - wordPoly W * (wordPoly W ^ c * α)) =
      Φ * (wordPoly W * wordPoly W ^ c * ((X ^ 2 ^ j - 1) * β) - ψ ^ 2 ^ j * δ₁) := by
    rw [mul_pow] at hδ₁
    linear_combination h6 - hδ₁
  set δ := wordPoly W * wordPoly W ^ c * ((X ^ 2 ^ j - 1) * β) - ψ ^ 2 ^ j * δ₁ with hδ
  have h9 : (C ((2 ^ a : ℕ) : ℤ) : ℤ[X]) ∣ δ := by
    have h10 : (δ.map (Int.castRingHom (ZMod (2 ^ a)))) = 0 := by
      have h11 := congrArg (Polynomial.map (Int.castRingHom (ZMod (2 ^ a)))) h8
      rw [← hq, Polynomial.map_mul, Polynomial.map_mul, map_C] at h11
      have h12 : (Int.castRingHom (ZMod (2 ^ a))) ((2 ^ a : ℕ) : ℤ) = 0 := by
        rw [eq_intCast, Int.cast_natCast, ZMod.natCast_self]
      rw [h12, C_0, zero_mul] at h11
      exact (hmon.map _).mul_right_eq_zero_iff.1 h11.symm
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    have h11 := congrArg (fun q => q.coeff i) h10
    simp only [coeff_map, eq_intCast, coeff_zero] at h11
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h11
  obtain ⟨δ₂, hδ₂⟩ := h9
  rw [hδ₂, hq] at h8
  have h10 : ρ ^ a - wordPoly W * (wordPoly W ^ c * α) = Φ * δ₂ := by
    have h11 : (2 : ℤ[X]) ^ a ≠ 0 := pow_ne_zero _ (by norm_num)
    refine mul_left_cancel₀ h11 ?_
    rw [h8]
    ring
  have h11 := congrArg (eval 1) h10
  simp only [eval_sub, eval_mul, eval_pow, wordPoly_eval, hs, hΦ, eval_add, eval_X, one_pow,
    eval_one] at h11
  have h12 : Odd (eval 1 ρ ^ a) := hρ1.pow
  have h13 : eval 1 ρ ^ a = 2 * (2 * s * ((4 * s) ^ c * eval 1 α) + eval 1 δ₂) := by
    linear_combination h11
  rw [h13] at h12
  exact absurd (even_two_mul _) (Int.not_even_iff_odd.2 h12)

/-! ## 4. An element of large order -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem one_add_pow {r : ℕ} (N : Mat p r) (b : ℕ) : (1 + N) ^ p ^ b = 1 + N ^ p ^ b := by
  have h1 : (1 + X : (ZMod p)[X]) ^ p ^ b = 1 + X ^ p ^ b := by
    rw [add_pow_char_pow, one_pow]
  have h2 := congrArg (aeval N) h1
  simpa using h2

/-- In `U_(r+1)(F_p)` there is an element whose order is divisible by every power `p ^ a` with
`p ^ (a - 1) ≤ r`. -/
theorem exists_order {r a : ℕ} (ha : p ^ a ≤ r) :
    ∃ g : unitriangularGroup p r, ∀ z : ℤ, g ^ z = 1 → ((p ^ (a + 1) : ℕ) : ℤ) ∣ z := by
  set L := List.replicate r 0 with hL
  obtain ⟨g, hg⟩ := exists_unit (pm p r L 0) (strict_pm L 0)
  have h1 : ∀ b, inc p r (g ^ p ^ b) = 1 + pm p r L 0 ^ p ^ b := by
    intro b
    rw [map_pow, hg, one_add_pow]
  have h2 : g ^ p ^ a ≠ 1 := by
    intro h3
    have h4 := h1 a
    rw [h3, map_one, left_eq_add] at h4
    have h5 := pm_prod (p := p) (r := r) L (by simp [hL]) (List.replicate (p ^ a) 0) 0
      ⟨p ^ a, by omega⟩
    rw [List.map_replicate, List.prod_replicate, h4, ite_eq_left] at h5
    · exact zero_ne_one h5
    · simp only [Fin.val_zero, List.length_replicate, zero_add, List.drop_zero, true_and]
      exact ⟨List.replicate (r - p ^ a) 0, by rw [List.replicate_append_replicate, hL,
        Nat.add_sub_cancel' ha]⟩
  have h3 : g ^ p ^ (r + 1) = 1 := by
    refine inc_injective ?_
    rw [h1, map_one, add_eq_left]
    have h4 := prod_strict (p := p) (r := r) (pm p r L) (strict_pm L)
      (List.replicate (p ^ (r + 1)) 0) (by
        rw [List.length_replicate]
        have := Nat.lt_pow_self hp.out.one_lt (n := r + 1)
        omega)
    rwa [List.map_replicate, List.prod_replicate] at h4
  refine ⟨g, fun z hz => ?_⟩
  have h4 := orderOf_dvd_iff_zpow_eq_one.2 hz
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one h3)
  refine dvd_trans ?_ h4
  rw [hm]
  refine Int.natCast_dvd_natCast.2 (pow_dvd_pow p ?_)
  by_contra h5
  refine h2 (orderOf_dvd_iff_pow_eq_one.1 ?_)
  rw [hm]
  exact pow_dvd_pow p (by omega)

end OneSmallMatrixGroupDecidesWordCellularAutomata
