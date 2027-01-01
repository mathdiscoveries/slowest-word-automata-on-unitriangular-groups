/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Expand
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Lucas

/-!
# Differences of one step, and the propagation of cost bounds

For `n = p ^ k` and a word whose exponent sum `p` divides, this file gives the differences of the
next configuration up to error spans: in general in `step_general`, and for the top difference with
the explicit quadratic part in `step_top_odd` and `step_top_two`. `engine` turns this into a rule
that carries lower bounds on the filtration degree of all differences from one time to the next.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {B : Type*} [Ring B] [Algebra (ZMod p) B]
  {G : Type*} [Group G] [Finite G]

/-! ## 1. Pure terms -/

theorem one_add_pow_mem' {n : ℕ} {z w : ZMod n → B} {q : ℕ} (hw : w ∈ T (p := p) z q 0) (N : ℕ) :
    (1 + w) ^ N - 1 ∈ T (p := p) z q 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := T_anti (l' := q) (a' := 0) (by omega) (by omega)
      (T_mul ih (add_mem T_one (T_to_zero hw)))
    have h2 := add_mem h1 hw
    convert h2 using 1
    noncomm_ring

/-- The pure terms have at least `p ^ a` factors if `p ^ a` divides the exponent sum. -/
theorem pure_mem {n : ℕ} (f : G →* B) (x : ZMod n → G) (a : ℕ) {s : ℤ}
    (hs : ((p ^ a : ℕ) : ℤ) ∣ s) :
    vl n f (x ^ s) - 1 ∈ T (p := p) (vl n f x - 1) (p ^ a) 0 := by
  obtain ⟨m, rfl⟩ := hs
  set z := vl n f x - 1 with hz
  have hx : vl n f x = 1 + z := by simp [z]
  have hzq : z ^ (p ^ a) ∈ T (p := p) z (p ^ a) 0 := by
    have := T_list (p := p) (z := z) (List.replicate (p ^ a) 0)
    simpa using this
  have hq : vl n f (x ^ (p ^ a)) = 1 + z ^ (p ^ a) := by
    rw [map_pow, hx]
    have h1 : (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p ^ a) = 1 + Polynomial.X ^ (p ^ a) := by
      rw [add_pow_char_pow, one_pow]
    have h2 := congrArg (Polynomial.aeval z) h1
    simpa only [map_pow, map_add, Polynomial.aeval_X, map_one] using h2
  obtain ⟨N, hN⟩ := exists_inv_eq_pow G
  obtain ⟨M, hM⟩ : ∃ M : ℕ, x ^ (((p ^ a : ℕ) : ℤ) * m) = (x ^ (p ^ a)) ^ M := by
    rw [zpow_mul, zpow_natCast]
    rcases Int.eq_nat_or_neg m with ⟨M, rfl | rfl⟩
    · exact ⟨M, zpow_natCast _ _⟩
    · refine ⟨N * M, ?_⟩
      rw [zpow_neg, zpow_natCast, pow_mul, ← inv_pow]
      congr 1
      exact funext fun i => hN _
  rw [hM, map_pow, hq]
  exact one_add_pow_mem' hzq M

/-- For `p = 2` and an exponent sum with remainder `2` on division by `4` the pure part is `z * z`
up to products of at least four factors. -/
theorem pure_two {n : ℕ} {B : Type*} [Ring B] [Algebra (ZMod 2) B] (f : G →* B) (x : ZMod n → G)
    {s : ℤ} (hs : s % 4 = 2) :
    vl n f (x ^ s) - 1 - (vl n f x - 1) * (vl n f x - 1) ∈
      T (p := 2) (vl n f x - 1) 4 0 := by
  set z := vl n f x - 1 with hz
  have hx : vl n f x = 1 + z := by simp [z]
  have h1 : ((2 ^ 2 : ℕ) : ℤ) ∣ s - 2 := by
    norm_num
    omega
  have h2 := pure_mem (p := 2) f x 2 h1
  rw [← hz] at h2
  have h22 : (2 : ZMod n → B) = 0 := by
    have : ((2 : ZMod 2) • (1 : ZMod n → B)) = 0 := by
      rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
    rwa [two_smul, one_add_one_eq_two] at this
  have hsq : vl n f (x ^ (2 : ℤ)) = 1 + z * z := by
    have : x ^ (2 : ℤ) = x * x := by rw [zpow_ofNat, pow_two]
    rw [this, map_mul, hx]
    have e : (1 + z) * (1 + z) = 1 + z * z + 2 * z := by noncomm_ring
    rw [e, h22, zero_mul, add_zero]
  have h3 := T_anti (l' := 4) (a' := 0) (by omega) (by omega)
    (T_mul h2 (add_mem T_one (T_to_zero (T_mul (T_gen0 (p := 2) (z := z)) T_gen0))))
  convert h3 using 1
  have e : x ^ s = x ^ (s - 2) * x ^ (2 : ℤ) := by rw [← zpow_add]; simp
  rw [e, map_mul, hsq]
  noncomm_ring

/-! ## 2. Binomial coefficients of `p ^ k - 1` -/

/-- Formula (1.2) of the written proof. -/
theorem choose_card_sub_one (k i : ℕ) (hi : i ≤ p ^ k - 1) :
    ((p ^ k - 1).choose i : ZMod p) = (-1) ^ i := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (p ^ k).choose (i + 1) = (p ^ k - 1).choose i + (p ^ k - 1).choose (i + 1) := by
      conv_lhs => rw [show p ^ k = p ^ k - 1 + 1 by omega]
      exact Nat.choose_succ_succ _ _
    have h2 : (((p ^ k).choose (i + 1) : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hp.dvd_choose_pow (by omega) (by omega)
    rw [h1, Nat.cast_add, ih (by omega)] at h2
    rw [pow_succ, mul_neg_one]
    exact (neg_eq_of_add_eq_zero_right h2).symm

/-! ## 3. Differences of the next configuration -/

theorem J_le_two {n : ℕ} {z : ZMod n → B} : J (p := p) z ≤ T z 2 1 :=
  sup_le (T_anti le_rfl (by omega)) (T_anti (by omega) le_rfl)

/-- The next configuration as linear part, mixed products, pure part and error. -/
theorem step_general {n : ℕ} (f : G →* B) (x : ZMod n → G) (W : Word) {q : ℕ}
    (hq : vl n f (x ^ exponentSum W) - 1 ∈ T (p := p) (vl n f x - 1) q 0) (j : ℕ) :
    let z := vl n f x - 1
    ∃ r₁ ∈ T (p := p) z 1 (j + 2), ∃ r₂ ∈ T (p := p) z 2 (j + 1), ∃ r₃ ∈ T (p := p) z q j,
      (dl p n B ^ j) (vl n f (wordMap n W x) - 1) =
        (indexSum W : ZMod p) • (dl p n B ^ (j + 1)) z + r₁ + r₂ + r₃ := by
  intro z
  obtain ⟨α, β, -, h⟩ := word_expand (p := p) f x W
  change _ ∈ J (p := p) z at h
  set e := vl n f (wordMap n W x) - vl n f (x ^ exponentSum W) - lin p n B W z -
        α • (z * dl p n B z) - β • (dl p n B z * z) with he
  have h1 := dl_pow_mem j (lin_mem (p := p) W z)
  have g1 : z * dl p n B z ∈ T (p := p) z 2 1 :=
    T_anti (l := 1 + 1) (by omega) (by omega) (T_mul T_gen0 T_gen1)
  have g2 : dl p n B z * z ∈ T (p := p) z 2 1 :=
    T_anti (l := 1 + 1) (by omega) (by omega) (T_mul T_gen1 T_gen0)
  have h2 := dl_pow_mem j (add_mem (add_mem (Submodule.smul_mem _ α g1) (Submodule.smul_mem _ β g2))
    (J_le_two h))
  have h3 := dl_pow_mem j hq
  refine ⟨_, T_anti le_rfl (by omega) h1, _, T_anti le_rfl (by omega) h2, _,
    T_anti le_rfl (by omega) h3, ?_⟩
  rw [pow_succ, Module.End.mul_apply, ← map_smul, ← map_add, ← map_add, ← map_add]
  congr 1
  rw [he]
  abel

theorem T_one_le_two {z : ZMod (p ^ k) → B} {a : ℕ} (ha : p ^ k ≤ a) :
    T (p := p) z 1 a ≤ T z 2 a := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, h1, h2, rfl⟩
  rcases L with _ | ⟨b, _ | ⟨c, L⟩⟩
  · simp at h1
  · have hb : p ^ k ≤ b := by simpa using ha.trans h2
    simp [dl_pow_ge hb]
  · exact Submodule.subset_span ⟨_, by simp, h2, rfl⟩

omit [Finite G] in
/-- Formula (4.1) of the written proof: the least terms of the top difference of the two mixed
products. -/
theorem top_mixed (z : ZMod (p ^ k) → B) (α β : ZMod p) :
    (dl p (p ^ k) B ^ (p ^ k - 1)) (α • (z * dl p _ B z) + β • (dl p _ B z * z)) -
      (α - β) • ∑ i ∈ Ico 1 (p ^ k), (-1 : ZMod p) ^ i •
        ((dl p _ B ^ i) z * (dl p _ B ^ (p ^ k - i)) z) ∈
      T (p := p) z 2 (p ^ k + 1) := by
  have hpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  obtain ⟨N, hN⟩ : ∃ N, p ^ k = N + 1 := ⟨p ^ k - 1, by omega⟩
  have hch : ∀ i ≤ N, ((N.choose i : ℕ) : ZMod p) = (-1) ^ i := by
    intro i hi
    have := choose_card_sub_one (p := p) k i (by omega)
    rwa [show p ^ k - 1 = N by omega] at this
  have h1 := dl_pow_two (p := p) (z := z) 0 1 (p ^ k - 1)
  have h2 := dl_pow_two (p := p) (z := z) 1 0 (p ^ k - 1)
  simp only [pow_zero, Module.End.one_apply, pow_one, zero_add, add_zero] at h1 h2
  have hz : ∀ {j : ℕ}, N + 1 ≤ j → (dl p (p ^ k) B ^ j) z = 0 := fun hj => dl_pow_ge (by omega) z
  have s1 : ∑ ij ∈ antidiagonal (p ^ k - 1), (p ^ k - 1).choose ij.1 •
      ((dl p _ B ^ ij.1) z * (dl p _ B ^ (1 + ij.2)) z) =
      ∑ i ∈ Ico 1 (p ^ k), (-1 : ZMod p) ^ i •
        ((dl p _ B ^ i) z * (dl p _ B ^ (p ^ k - i)) z) := by
    rw [show p ^ k - 1 = N by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range]
    simp only [Nat.sub_zero, pow_zero, Module.End.one_apply]
    rw [hz (show N + 1 ≤ 1 + N by omega), mul_zero, smul_zero, add_zero,
      show p ^ k - 1 = N by omega]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < N := Finset.mem_range.1 hi
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), hch _ (by omega), add_comm 1 i,
      show 1 + (N - (i + 1)) = p ^ k - (i + 1) by omega]
  have s2 : ∑ ij ∈ antidiagonal (p ^ k - 1), (p ^ k - 1).choose ij.1 •
      ((dl p _ B ^ (1 + ij.1)) z * (dl p _ B ^ ij.2) z) =
      -∑ i ∈ Ico 1 (p ^ k), (-1 : ZMod p) ^ i •
        ((dl p _ B ^ i) z * (dl p _ B ^ (p ^ k - i)) z) := by
    rw [show p ^ k - 1 = N by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]
    rw [hz (show N + 1 ≤ 1 + N by omega), zero_mul, smul_zero, add_zero,
      show p ^ k - 1 = N by omega, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < N := Finset.mem_range.1 hi
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), hch _ (by omega), ← neg_smul,
      show p ^ k - (1 + i) = N - i by omega, pow_add]
    congr 1
    ring
  rw [s1] at h1
  rw [s2] at h2
  have h3 := add_mem (Submodule.smul_mem _ α h1) (Submodule.smul_mem _ β h2)
  rw [show 1 + (p ^ k - 1) + 1 = p ^ k + 1 by omega] at h3
  convert h3 using 1
  rw [map_add, map_smul, map_smul]
  module

/-- The top difference of the next configuration: Lemma 6(b) of the written proof before the costs
are inserted. -/
theorem step_top_odd (f : G →* B) (x : ZMod (p ^ k) → G) (W : Word) {q : ℕ}
    (hq : vl _ f (x ^ exponentSum W) - 1 ∈ T (p := p) (vl _ f x - 1) q 0) :
    let z := vl _ f x - 1
    ∃ r₁ ∈ T (p := p) z 2 (p ^ k + 1), ∃ r₂ ∈ T (p := p) z 3 (p ^ k),
      ∃ r₃ ∈ T (p := p) z q (p ^ k - 1),
      (dl p _ B ^ (p ^ k - 1)) (vl _ f (wordMap _ W x) - 1) =
        (pairSum W : ZMod p) • ∑ i ∈ Ico 1 (p ^ k), (-1 : ZMod p) ^ i •
          ((dl p _ B ^ i) z * (dl p _ B ^ (p ^ k - i)) z) + r₁ + r₂ + r₃ := by
  intro z
  have hpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  obtain ⟨α, β, hαβ, h⟩ := word_expand (p := p) f x W
  change _ ∈ J (p := p) z at h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
  have h1 := dl_pow_mem (p ^ k - 1) (lin_mem (p := p) W z)
  have h1' := T_one_le_two (by omega) h1
  have h2 := top_mixed (p := p) z α β
  rw [hαβ] at h2
  have h3 := dl_pow_mem (p ^ k - 1) hq
  have ha' := dl_pow_mem (p ^ k - 1) ha
  have hb' := dl_pow_mem (p ^ k - 1) hb
  refine ⟨_, add_mem (add_mem (T_anti le_rfl (by omega) h1') h2) (T_anti le_rfl (by omega) ha'), _,
    T_anti le_rfl (by omega) hb', _, T_anti le_rfl (by omega) h3, ?_⟩
  have h0 : (dl p (p ^ k) B ^ (p ^ k - 1)) (dl p _ B z) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ]
    exact dl_pow_ge (by omega) z
  have e : vl _ f (wordMap _ W x) - 1 = (lin p _ B W z - (indexSum W : ZMod p) • dl p _ B z) +
      (indexSum W : ZMod p) • dl p _ B z + (α • (z * dl p _ B z) + β • (dl p _ B z * z)) +
      a + b + (vl _ f (x ^ exponentSum W) - 1) := by
    have : a + b = vl _ f (wordMap _ W x) - vl _ f (x ^ exponentSum W) - lin p _ B W z -
      α • (z * dl p _ B z) - β • (dl p _ B z * z) := hab
    rw [add_assoc _ a b, this]
    abel
  rw [e]
  simp only [map_add, map_smul, h0, smul_zero, map_sub]
  abel

/-- The top difference for `p = 2` and exponent sum with remainder `2` on division by `4`:
Lemma 6(c) of the written proof before the costs are inserted. -/
theorem step_top_two {B : Type*} [Ring B] [Algebra (ZMod 2) B] (f : G →* B)
    (x : ZMod (2 ^ k) → G) (W : Word) (hs : exponentSum W % 4 = 2) :
    let z := vl _ f x - 1
    ∃ r₁ ∈ T (p := 2) z 2 (2 ^ k), ∃ r₂ ∈ T (p := 2) z 3 (2 ^ k - 1),
      (dl 2 _ B ^ (2 ^ k - 1)) (vl _ f (wordMap _ W x) - 1) =
        ∑ i ∈ Ico 1 (2 ^ k + 1), (-1 : ZMod 2) ^ i •
          ((dl 2 _ B ^ (i - 1)) z * (dl 2 _ B ^ (2 ^ k + 1 - i - 1)) z) + r₁ + r₂ := by
  intro z
  have hpos : 0 < 2 ^ k := pow_pos (by omega) k
  obtain ⟨α, β, -, h⟩ := word_expand (p := 2) f x W
  change _ ∈ J (p := 2) z at h
  set e := vl _ f (wordMap _ W x) - vl _ f (x ^ exponentSum W) - lin 2 _ B W z -
        α • (z * dl 2 _ B z) - β • (dl 2 _ B z * z) with he
  have hpure := pure_two f x hs
  change vl _ f (x ^ exponentSum W) - 1 - z * z ∈ T (p := 2) z 4 0 at hpure
  have g1 : z * dl 2 _ B z ∈ T (p := 2) z 2 1 :=
    T_anti (l := 1 + 1) (by omega) (by omega) (T_mul T_gen0 T_gen1)
  have g2 : dl 2 _ B z * z ∈ T (p := 2) z 2 1 :=
    T_anti (l := 1 + 1) (by omega) (by omega) (T_mul T_gen1 T_gen0)
  have h1 := T_one_le_two (by omega) (dl_pow_mem (2 ^ k - 1) (lin_mem (p := 2) W z))
  have h2 := dl_pow_mem (2 ^ k - 1) (add_mem (add_mem (Submodule.smul_mem _ α g1)
    (Submodule.smul_mem _ β g2)) (J_le_two h))
  have h3 := dl_pow_mem (2 ^ k - 1) hpure
  have h4 := dl_pow_two (p := 2) (z := z) 0 0 (2 ^ k - 1)
  simp only [pow_zero, Module.End.one_apply, zero_add] at h4
  have h0 : (dl 2 (2 ^ k) B ^ (2 ^ k - 1)) (dl 2 _ B z) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ]
    exact dl_pow_ge (by omega) z
  have s1 : ∑ ij ∈ antidiagonal (2 ^ k - 1), (2 ^ k - 1).choose ij.1 •
      ((dl 2 _ B ^ ij.1) z * (dl 2 _ B ^ ij.2) z) =
      ∑ i ∈ Ico 1 (2 ^ k + 1), (-1 : ZMod 2) ^ i •
          ((dl 2 _ B ^ (i - 1)) z * (dl 2 _ B ^ (2 ^ k + 1 - i - 1)) z) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_Ico_eq_sum_range,
      show 2 ^ k + 1 - 1 = 2 ^ k - 1 + 1 by omega]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < 2 ^ k - 1 + 1 := Finset.mem_range.1 hi
    have h5 := choose_card_sub_one (p := 2) k i (by omega)
    have h6 : (-1 : ZMod 2) = 1 := by decide
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2), h5, h6, one_pow, one_pow]
    rw [show 1 + i - 1 = i by omega, show 2 ^ k + 1 - (1 + i) - 1 = 2 ^ k - 1 - i by omega]
  rw [s1] at h4
  refine ⟨_, add_mem (add_mem (T_anti le_rfl (by omega) h1) (T_anti le_rfl (by omega) h2))
    (T_anti le_rfl (by omega) h4), _, T_anti (by omega) (by omega) h3, ?_⟩
  have e' : vl _ f (wordMap _ W x) - 1 = (lin 2 _ B W z - (indexSum W : ZMod 2) • dl 2 _ B z) +
      (indexSum W : ZMod 2) • dl 2 _ B z +
      (α • (z * dl 2 _ B z) + β • (dl 2 _ B z * z) + e) +
      z * z + (vl _ f (x ^ exponentSum W) - 1 - z * z) := by
    rw [he]
    abel
  rw [e']
  simp only [map_add, map_smul, h0, smul_zero, map_sub]
  abel

/-! ## 4. Filtrations and the propagation of bounds -/

/-- A decreasing filtration of the algebra `B` by subspaces that is compatible with products and
has the unit in degree `0`. -/
structure Fil (p : ℕ) [Fact p.Prime] (B : Type*) [Ring B] [Algebra (ZMod p) B] where
  F : ℕ → Submodule (ZMod p) B
  anti : Antitone F
  one : 1 ∈ F 0
  mul : ∀ {a b : ℕ} {x y : B}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)

/-- The configurations all of whose entries lie in degree `c` of the filtration. -/
def Fil.pt (Φ : Fil p B) (n c : ℕ) : Submodule (ZMod p) (ZMod n → B) where
  carrier := {y | ∀ i, y i ∈ Φ.F c}
  add_mem' h h' i := add_mem (h i) (h' i)
  zero_mem' _ := zero_mem _
  smul_mem' a _ h i := Submodule.smul_mem _ a (h i)

theorem Fil.pt_anti (Φ : Fil p B) {n c c' : ℕ} (h : c ≤ c') : Φ.pt n c' ≤ Φ.pt n c :=
  fun _ hy i => Φ.anti h (hy i)

/-- Products of differences lie in the degree given by the sum of the bounds for the factors. -/
theorem Fil.list_mem (Φ : Fil p B) {z : ZMod (p ^ k) → B} {κ : ℕ → ℕ}
    (h : ∀ a < p ^ k, (dl p _ B ^ a) z ∈ Φ.pt _ (κ a)) (L : List ℕ) (hL : ∀ a ∈ L, a < p ^ k) :
    (L.map fun j => (dl p _ B ^ j) z).prod ∈ Φ.pt _ (L.map κ).sum := by
  induction L with
  | nil => exact fun _ => Φ.one
  | cons a L ih =>
    have h1 := h a (hL a List.mem_cons_self)
    have h2 := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact fun i => Φ.mul (h1 i) (h2 i)

theorem Fil.T_le (Φ : Fil p B) {z : ZMod (p ^ k) → B} {κ : ℕ → ℕ}
    (h : ∀ a < p ^ k, (dl p _ B ^ a) z ∈ Φ.pt _ (κ a)) {l a c : ℕ}
    (hc : ∀ L : List ℕ, (∀ b ∈ L, b < p ^ k) → l ≤ L.length → a ≤ L.sum → c ≤ (L.map κ).sum) :
    T (p := p) z l a ≤ Φ.pt _ c := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, h1, h2, rfl⟩
  by_cases hL : ∀ b ∈ L, b < p ^ k
  · exact Φ.pt_anti (hc L hL h1 h2) (Φ.list_mem h L hL)
  · push Not at hL
    obtain ⟨b, hb, hb'⟩ := hL
    have : (L.map fun j => (dl p _ B ^ j) z).prod = 0 := by
      obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hb
      simp [dl_pow_ge hb']
    rw [this]
    exact zero_mem _

/-- The lists of orders that can occur in the `j`-th difference of the next configuration, apart
from the single linear term of order `j + 1`. If `exc` holds and `q ≥ 3`, the two-factor lists
of sum `n` do not occur for `j = n - 1`. -/
def Adm (n q : ℕ) (exc : Prop) (j : ℕ) (L : List ℕ) : Prop :=
  (1 ≤ L.length ∧ j + 2 ≤ L.sum) ∨
    (2 ≤ L.length ∧ j + 1 ≤ L.sum ∧ ¬ (exc ∧ j + 1 = n ∧ L.length = 2 ∧ L.sum = n)) ∨
    (q ≤ L.length ∧ j ≤ L.sum)

/-- Propagation of bounds. If all differences of the initial configuration lie in the degrees
`κ 0 j`, and `κ (t + 1) j` is at most the bound for each term that can occur, then all differences
at time `t` lie in the degrees `κ t j`. -/
theorem engine (hk : 1 ≤ k) (Φ : Fil p B) (f : G →* B) (x : ZMod (p ^ k) → G) (W : Word)
    {a : ℕ} (hs : ((p ^ a : ℕ) : ℤ) ∣ exponentSum W) {exc : Prop}
    (hexc : exc → (pairSum W : ZMod p) = 0) (κ : ℕ → ℕ → ℕ)
    (h0 : ∀ j < p ^ k, (dl p _ B ^ j) (vl _ f x - 1) ∈ Φ.pt _ (κ 0 j))
    (h1 : (indexSum W : ZMod p) ≠ 0 → ∀ t j, j + 1 < p ^ k → κ (t + 1) j ≤ κ t (j + 1))
    (h2 : ∀ t j L, j < p ^ k → (∀ b ∈ L, b < p ^ k) → Adm (p ^ k) (p ^ a) exc j L →
      κ (t + 1) j ≤ (L.map (κ t)).sum) (t : ℕ) :
    ∀ j < p ^ k, (dl p _ B ^ j) (vl _ f ((wordMap _ W)^[t] x) - 1) ∈ Φ.pt _ (κ t j) := by
  have hn : 1 < p ^ k := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro j hj
    rw [Function.iterate_succ_apply']
    set y := (wordMap _ W)^[t] x
    have hq := pure_mem (p := p) f y a hs
    by_cases hc : exc ∧ j + 1 = p ^ k
    · obtain ⟨r₁, g1, r₂, g2, r₃, g3, e⟩ := step_top_odd (p := p) f y W hq
      obtain rfl : j = p ^ k - 1 := by omega
      rw [e, hexc hc.1, zero_smul, zero_add]
      refine add_mem (add_mem (Φ.T_le ih ?_ g1) (Φ.T_le ih ?_ g2)) (Φ.T_le ih ?_ g3)
      · exact fun L hL l1 l2 => h2 t _ L hj hL (Or.inl ⟨by omega, by omega⟩)
      · exact fun L hL l1 l2 => h2 t _ L hj hL
          (Or.inr (Or.inl ⟨by omega, by omega, fun h => by omega⟩))
      · exact fun L hL l1 l2 => h2 t _ L hj hL (Or.inr (Or.inr ⟨l1, l2⟩))
    · obtain ⟨r₁, g1, r₂, g2, r₃, g3, e⟩ := step_general (p := p) f y W hq j
      rw [e]
      refine add_mem (add_mem (add_mem ?_ (Φ.T_le ih ?_ g1)) (Φ.T_le ih ?_ g2)) (Φ.T_le ih ?_ g3)
      · by_cases hj' : j + 1 < p ^ k
        · by_cases hcc : (indexSum W : ZMod p) = 0
          · rw [hcc, zero_smul]
            exact zero_mem _
          · exact Submodule.smul_mem _ _ (Φ.pt_anti (h1 hcc t j hj') (ih _ hj'))
        · rw [dl_pow_ge (by omega), smul_zero]
          exact zero_mem _
      · exact fun L hL l1 l2 => h2 t _ L hj hL (Or.inl ⟨by omega, by omega⟩)
      · exact fun L hL l1 l2 => h2 t _ L hj hL
          (Or.inr (Or.inl ⟨by omega, by omega, fun h => hc ⟨h.1, h.2.1⟩⟩))
      · exact fun L hL l1 l2 => h2 t _ L hj hL (Or.inr (Or.inr ⟨l1, l2⟩))

end OneSmallMatrixGroupDecidesWordCellularAutomata
