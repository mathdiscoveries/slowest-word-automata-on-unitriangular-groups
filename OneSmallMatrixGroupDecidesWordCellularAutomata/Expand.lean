/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Shift

/-!
# The expansion of one step

Let `f : G →* B` be a homomorphism from a finite group to the units of an algebra over `ZMod p`, and
let `x` be a configuration in `G`. With `z = f(x) - 1` this file computes `f(F_W(x)) - 1` up to
products of differences of `z` that have too many factors or too large a total order. It is the
expansion (1.3) of the written proof with the coefficients (1.4) to (1.6), in the form in which the
later sections use it.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset

/-! ## 1. Recursion for the three integers -/

theorem exponentSum_cons (l : ℕ × ℤˣ) (W : Word) :
    exponentSum (l :: W) = l.2 + exponentSum W := by simp [exponentSum]

theorem indexSum_cons (l : ℕ × ℤˣ) (W : Word) :
    indexSum (l :: W) = l.2 * l.1 + indexSum W := by simp [indexSum]

theorem sum_get (W : Word) (g : ℕ × ℤˣ → ℤ) :
    ∑ h : Fin W.length, g (W.get h) = (W.map g).sum := by
  induction W with
  | nil => simp
  | cons l W ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    exact congrArg _ ih

theorem pairSum_cons (l : ℕ × ℤˣ) (W : Word) :
    pairSum (l :: W) = l.2 * (indexSum W - l.1 * exponentSum W) + pairSum W := by
  have h1 : ∑ h' : Fin W.length, (l.2 : ℤ) * ((W.get h').2 : ℤ) *
      (((W.get h').1 : ℤ) - (l.1 : ℤ)) = l.2 * (indexSum W - l.1 * exponentSum W) := by
    rw [sum_get W fun x => (l.2 : ℤ) * (x.2 : ℤ) * ((x.1 : ℤ) - (l.1 : ℤ))]
    unfold indexSum exponentSum
    induction W with
    | nil => simp
    | cons a W ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring
  unfold pairSum
  simp only [List.length_cons, Fin.sum_univ_succ]
  simp only [lt_self_iff_false, if_false, zero_add, Fin.succ_pos, if_true, Fin.not_lt_zero,
    Fin.succ_lt_succ_iff]
  rw [← h1]
  rfl

/-! ## 2. Configurations in a group mapped to an algebra -/

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {B : Type*} [Ring B] [Algebra (ZMod p) B]
  {G : Type*} [Group G]

/-- The image of a configuration in `G` under a homomorphism to `B`. -/
def vl (n : ℕ) (f : G →* B) : (ZMod n → G) →* (ZMod n → B) where
  toFun x i := f (x i)
  map_one' := funext fun _ => map_one f
  map_mul' _ _ := funext fun _ => map_mul f _ _

/-- The configuration `x` read `a` sites further. -/
def sg (a : ℕ) (x : ZMod n → G) : ZMod n → G := fun i => x (i + a)

theorem wordMap_nil (x : ZMod n → G) : wordMap n [] x = 1 := rfl

theorem wordMap_cons (l : ℕ × ℤˣ) (W : Word) (x : ZMod n → G) :
    wordMap n (l :: W) x = sg l.1 x ^ (l.2 : ℤ) * wordMap n W x := by
  funext i
  simp [wordMap, sg]

theorem vl_sg (f : G →* B) (a : ℕ) (x : ZMod n → G) :
    vl n f (sg a x) = 1 + (shf p n B ^ a) (vl n f x - 1) := by
  funext i
  rw [Pi.add_apply, shf_pow_apply]
  simp [vl, sg]

variable [Finite G]

theorem exists_inv_eq_pow (G : Type*) [Group G] [Finite G] : ∃ N : ℕ, ∀ g : G, g⁻¹ = g ^ N := by
  refine ⟨Nat.card G - 1, fun g => ?_⟩
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one']

/-- The span of products with at least two factors and total order at least two, or with at least
three factors and total order at least one: the error terms of the second-order expansion. -/
def J (z : ZMod n → B) : Submodule (ZMod p) (ZMod n → B) := T z 2 2 ⊔ T z 3 1

section

variable {z : ZMod n → B}

theorem J_left {x : ZMod n → B} (hx : x ∈ T (p := p) z 2 2) : x ∈ J (p := p) z :=
  Submodule.mem_sup_left hx

theorem J_right {x : ZMod n → B} (hx : x ∈ T (p := p) z 3 1) : x ∈ J (p := p) z :=
  Submodule.mem_sup_right hx

theorem mul_J {x y : ZMod n → B} (hx : x ∈ T (p := p) z 0 0) (hy : y ∈ J (p := p) z) :
    x * y ∈ J (p := p) z := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  rw [mul_add]
  exact add_mem (J_left (T_anti (by omega) (by omega) (T_mul hx ha)))
    (J_right (T_anti (by omega) (by omega) (T_mul hx hb)))

theorem J_mul {x y : ZMod n → B} (hx : x ∈ T (p := p) z 0 0) (hy : y ∈ J (p := p) z) :
    y * x ∈ J (p := p) z := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  rw [add_mul]
  exact add_mem (J_left (T_anti (by omega) (by omega) (T_mul ha hx)))
    (J_right (T_anti (by omega) (by omega) (T_mul hb hx)))

theorem T_to_zero {l a : ℕ} {x : ZMod n → B} (hx : x ∈ T (p := p) z l a) :
    x ∈ T (p := p) z 0 0 := T_anti (by omega) (by omega) hx

theorem one_add_pow_mem {w : ZMod n → B} (hw : w ∈ T (p := p) z 1 0) (N : ℕ) :
    (1 + w) ^ N - 1 ∈ T (p := p) z 1 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := T_anti (l' := 1) (a' := 0) (by omega) (by omega)
      (T_mul ih (add_mem T_one (T_to_zero hw)))
    have h2 := add_mem h1 hw
    convert h2 using 1
    noncomm_ring

end

variable (f : G →* B) (x : ZMod n → G)

/-- The inverse of a shifted configuration to second order. -/
theorem inv_expand (a : ℕ) :
    let z := vl n f x - 1
    let w := (shf p n B ^ a) z
    w ∈ T (p := p) z 1 0 ∧ vl n f (sg a x)⁻¹ - 1 ∈ T (p := p) z 1 0 ∧
      vl n f (sg a x)⁻¹ - (1 - w) ∈ T (p := p) z 2 0 := by
  intro z w
  have hw : w ∈ T (p := p) z 1 0 := by
    have h1 := T_anti (l' := 1) (a' := 0) le_rfl (by omega) (shf_pow_sub (p := p) (z := z) a)
    have h2 := Submodule.smul_mem _ (a : ZMod p) (T_anti (l' := 1) (a' := 0) le_rfl (by omega)
      (T_gen1 (p := p) (z := z)))
    have h3 := add_mem (add_mem h1 h2) (T_gen0 (p := p) (z := z))
    convert h3 using 1
    simp only [w]
    abel
  have hv : vl n f (sg a x) = 1 + w := vl_sg f a x
  obtain ⟨N, hN⟩ := exists_inv_eq_pow G
  have h1 : vl n f (sg a x)⁻¹ - 1 ∈ T (p := p) z 1 0 := by
    have : (sg a x)⁻¹ = sg a x ^ N := funext fun i => hN _
    rw [this, map_pow, hv]
    exact one_add_pow_mem hw N
  refine ⟨hw, h1, ?_⟩
  have h2 : vl n f (sg a x) * vl n f (sg a x)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [hv] at h2
  set v := vl n f (sg a x)⁻¹ with hvdef
  have h3 := T_anti (l := 1 + 1) (l' := 2) (a' := 0) (by omega) (by omega) (T_mul hw h1)
  have h4 : v - (1 - w) = -(w * (v - 1)) := by
    have : v = 1 - w * v := by rw [← h2]; noncomm_ring
    calc v - (1 - w) = (1 - w * v) - (1 - w) := by rw [← this]
      _ = _ := by noncomm_ring
  rw [h4]
  exact neg_mem h3

/-- One letter to second order, compared with the same letter at the site itself. -/
theorem letter_expand (a : ℕ) (ε : ℤˣ) :
    let z := vl n f x - 1
    let D := (shf p n B ^ a) z - z
    ∃ γ : ZMod p, vl n f (sg a x ^ (ε : ℤ)) - vl n f (x ^ (ε : ℤ)) - ((ε : ℤ) : ZMod p) • D -
      γ • (z * dl p n B z + dl p n B z * z) ∈ J (p := p) z := by
  intro z D
  have hD := shf_pow_sub (p := p) (z := z) a
  have hx : vl n f x = 1 + z := by simp [z]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨0, ?_⟩
    simp only [Units.val_one, zpow_one, Int.cast_one, one_smul, zero_smul, sub_zero]
    have h1 : vl n f (sg a x) = 1 + (shf p n B ^ a) z := vl_sg f a x
    have h2 : vl n f (sg a x) - vl n f x - D = 0 := by
      rw [h1, hx]
      simp only [D]
      abel
    rw [h2]
    exact zero_mem _
  · refine ⟨a, ?_⟩
    simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one, Int.cast_neg, Int.cast_one]
    obtain ⟨hw, hv1, hv2⟩ := inv_expand (p := p) f x a
    obtain ⟨-, hu1, hu2⟩ := inv_expand (p := p) f x 0
    have hx0 : sg 0 x = x := by funext i; simp [sg]
    rw [hx0] at hu1 hu2
    simp only [pow_zero, Module.End.one_apply] at hu2
    change (shf p n B ^ a) z ∈ T (p := p) z 1 0 at hw
    change vl n f (sg a x)⁻¹ - 1 ∈ T (p := p) z 1 0 at hv1
    change vl n f (sg a x)⁻¹ - (1 - (shf p n B ^ a) z) ∈ T (p := p) z 2 0 at hv2
    change vl n f x⁻¹ - 1 ∈ T (p := p) z 1 0 at hu1
    change vl n f x⁻¹ - (1 - z) ∈ T (p := p) z 2 0 at hu2
    have e1 : vl n f (sg a x) * vl n f (sg a x)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have e1' : vl n f (sg a x)⁻¹ * vl n f (sg a x) = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    have e2 : vl n f x * vl n f x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have e3 : vl n f (sg a x) - vl n f x = D := by
      have h1 : vl n f (sg a x) = 1 + (shf p n B ^ a) z := vl_sg f a x
      rw [h1, hx]
      simp only [D]
      abel
    set v := vl n f (sg a x)⁻¹
    set u := vl n f x⁻¹
    set w := (shf p n B ^ a) z
    set z1 := dl p n B z with hz1
    have hD1 : D ∈ T (p := p) z 1 1 := by
      have h2 := add_mem (T_anti (l' := 1) (a' := 1) le_rfl (by omega) hD)
        (Submodule.smul_mem _ (a : ZMod p) (T_gen1 (p := p) (z := z)))
      convert h2 using 1
      simp only [D]
      abel
    have hdiff : v - u = -(v * D * u) := by
      rw [← e3, mul_sub, sub_mul, e1', one_mul, mul_assoc, e2, mul_one]
      abel
    have t1 : v * D * (u - (1 - z)) ∈ J (p := p) z := by
      have hv0 : v ∈ T (p := p) z 0 0 := by
        have := add_mem (T_to_zero hv1) (T_one (p := p) (z := z))
        simpa using this
      exact J_right (T_anti (by omega) (by omega) (T_mul (T_mul hv0 hD1) hu2))
    have t2 : (v - (1 - w)) * D * (1 - z) ∈ J (p := p) z :=
      J_right (T_anti (by omega) (by omega)
        (T_mul (T_mul hv2 hD1) (sub_mem T_one (T_to_zero T_gen0))))
    have t3 : w * D * z ∈ J (p := p) z :=
      J_right (T_anti (by omega) (by omega) (T_mul (T_mul hw hD1) T_gen0))
    have t4 : (w - z) * D ∈ J (p := p) z :=
      J_left (T_anti (by omega) (by omega) (T_mul hD1 hD1))
    have t5 : z * (w - z - (a : ZMod p) • z1) ∈ J (p := p) z :=
      J_left (T_anti (by omega) (by omega) (T_mul T_gen0 hD))
    have t6 : (w - z - (a : ZMod p) • z1) * z ∈ J (p := p) z :=
      J_left (T_anti (by omega) (by omega) (T_mul hD T_gen0))
    have ht := add_mem (add_mem (add_mem (sub_mem (sub_mem t4 t2) t1) t5) t6) (neg_mem t3)
    convert ht using 1
    have e4 : v - u - (-1 : ZMod p) • D - (a : ZMod p) • (z * z1 + z1 * z) =
        D - v * D * u - (z * ((a : ZMod p) • z1) + ((a : ZMod p) • z1) * z) := by
      rw [hdiff, mul_smul_comm, smul_mul_assoc]
      module
    rw [e4]
    simp only [D]
    noncomm_ring

/-- An integral power of `1 + z` to second order. -/
theorem zpow_expand (s : ℤ) :
    let z := vl n f x - 1
    vl n f (x ^ s) - 1 - (s : ZMod p) • z ∈ T (p := p) z 2 0 := by
  intro z
  have hx : vl n f x = 1 + z := by simp [z]
  obtain ⟨-, hu1, hu2⟩ := inv_expand (p := p) f x 0
  have hx0 : sg 0 x = x := by funext i; simp [sg]
  rw [hx0] at hu1 hu2
  simp only [pow_zero, Module.End.one_apply] at hu2
  change vl n f x⁻¹ - 1 ∈ T (p := p) z 1 0 at hu1
  change vl n f x⁻¹ - (1 - z) ∈ T (p := p) z 2 0 at hu2
  have hz := T_gen0 (p := p) (z := z)
  have hzz : z * z ∈ T (p := p) z 2 0 := by simpa using T_two (p := p) (z := z) 0 0
  induction s using Int.induction_on with
  | zero => simp
  | succ s ih =>
    have h1 := T_anti (l' := 2) (a' := 0) (by omega) (by omega)
      (T_mul ih (add_mem T_one (T_to_zero hz)))
    have h2 := add_mem h1 (Submodule.smul_mem _ ((s : ℤ) : ZMod p) hzz)
    convert h2 using 1
    rw [zpow_add_one, map_mul, hx, ← smul_mul_assoc]
    push_cast
    rw [add_smul, one_smul]
    noncomm_ring
  | pred s ih =>
    set u := vl n f x⁻¹
    have hu0 : u ∈ T (p := p) z 0 0 := by
      have := add_mem (T_to_zero hu1) (T_one (p := p) (z := z))
      simpa using this
    have h1 := T_anti (l' := 2) (a' := 0) (by omega) (by omega) (T_mul ih hu0)
    have h2 := Submodule.smul_mem _ (((-(s : ℤ) : ℤ)) : ZMod p)
      (T_anti (l' := 2) (a' := 0) (by omega) (by omega) (T_mul hz hu1))
    have h3 := add_mem (add_mem h1 h2) hu2
    convert h3 using 1
    rw [zpow_sub_one, map_mul, ← smul_mul_assoc]
    push_cast
    rw [sub_smul, one_smul]
    noncomm_ring

/-- The sum of `eps_h (shf ^ i_h - 1)` over the letters of the word `W`. In `word_expand` it is the
linear part of one step that remains after the pure power `x ^ s(W)` is subtracted. -/
def lin (p n : ℕ) (B : Type*) [Ring B] [Algebra (ZMod p) B] (W : Word) :
    Module.End (ZMod p) (ZMod n → B) :=
  (W.map fun l => ((l.2 : ℤ) : ZMod p) • (shf p n B ^ l.1 - 1)).sum

theorem lin_cons (l : ℕ × ℤˣ) (W : Word) (z : ZMod n → B) :
    lin p n B (l :: W) z =
      ((l.2 : ℤ) : ZMod p) • ((shf p n B ^ l.1) z - z) + lin p n B W z := by
  simp [lin]

omit [Finite G] in
theorem lin_mem (W : Word) (z : ZMod n → B) :
    lin p n B W z - (indexSum W : ZMod p) • dl p n B z ∈ T (p := p) z 1 2 := by
  induction W with
  | nil => simp [lin, indexSum]
  | cons l W ih =>
    have h := add_mem (Submodule.smul_mem _ ((l.2 : ℤ) : ZMod p)
      (shf_pow_sub (p := p) (z := z) l.1)) ih
    convert h using 1
    rw [lin_cons, indexSum_cons]
    push_cast
    module

/-- The second-order expansion of one step. The two coefficients of the mixed products differ
by `A(W)`, which is (1.6) of the written proof. -/
theorem word_expand (W : Word) :
    let z := vl n f x - 1
    ∃ α β : ZMod p, α - β = (pairSum W : ZMod p) ∧
      vl n f (wordMap n W x) - vl n f (x ^ exponentSum W) - lin p n B W z -
        α • (z * dl p n B z) - β • (dl p n B z * z) ∈ J (p := p) z := by
  intro z
  induction W with
  | nil =>
    refine ⟨0, 0, by simp [pairSum], ?_⟩
    simp [wordMap_nil, exponentSum, lin]
  | cons l W ih =>
    obtain ⟨α, β, hαβ, hb⟩ := ih
    obtain ⟨γ, ha⟩ := letter_expand (p := p) f x l.1 l.2
    set ε : ZMod p := ((l.2 : ℤ) : ZMod p) with hε
    set s : ZMod p := (exponentSum W : ZMod p) with hs
    set c : ZMod p := (indexSum W : ZMod p) with hc
    refine ⟨α + γ + ε * c, β + γ + ε * (l.1 * s), ?_, ?_⟩
    · rw [pairSum_cons]
      push_cast
      rw [← hαβ, ← hε, ← hs, ← hc]
      ring
    change vl n f (sg l.1 x ^ (l.2 : ℤ)) - vl n f (x ^ (l.2 : ℤ)) -
      ε • ((shf p n B ^ l.1) z - z) - γ • (z * dl p n B z + dl p n B z * z) ∈ J (p := p) z at ha
    have hD := shf_pow_sub (p := p) (z := z) l.1
    have hM := lin_mem (p := p) W z
    have hp1 := zpow_expand (p := p) f x (l.2 : ℤ)
    have hp2 := zpow_expand (p := p) f x (exponentSum W)
    change vl n f (x ^ (l.2 : ℤ)) - 1 - ε • z ∈ T (p := p) z 2 0 at hp1
    change vl n f (x ^ exponentSum W) - 1 - s • z ∈ T (p := p) z 2 0 at hp2
    rw [wordMap_cons, exponentSum_cons, zpow_add, map_mul, map_mul, lin_cons, ← hε]
    set a := vl n f (sg l.1 x ^ (l.2 : ℤ))
    set b := vl n f (wordMap n W x)
    set p1 := vl n f (x ^ (l.2 : ℤ))
    set p2 := vl n f (x ^ exponentSum W)
    set M := lin p n B W z
    set z1 := dl p n B z with hz1
    set D := (shf p n B ^ l.1) z - z with hDdef
    have gz := T_gen0 (p := p) (z := z)
    have gz1 : z1 ∈ T (p := p) z 1 1 := T_gen1
    have gD : D ∈ T (p := p) z 1 1 := by
      have h2 := add_mem (T_anti (l' := 1) (a' := 1) le_rfl (by omega) hD)
        (Submodule.smul_mem _ (l.1 : ZMod p) gz1)
      convert h2 using 1
      abel
    have gM : M ∈ T (p := p) z 1 1 := by
      have h2 := add_mem (T_anti (l' := 1) (a' := 1) le_rfl (by omega) hM)
        (Submodule.smul_mem _ c gz1)
      convert h2 using 1
      abel
    have gp1 : p1 - 1 ∈ T (p := p) z 1 0 := by
      have h2 := add_mem (T_anti (l' := 1) (a' := 0) (by omega) (by omega) hp1)
        (Submodule.smul_mem _ ε gz)
      convert h2 using 1
      abel
    have gp2 : p2 - 1 ∈ T (p := p) z 1 0 := by
      have h2 := add_mem (T_anti (l' := 1) (a' := 0) (by omega) (by omega) hp2)
        (Submodule.smul_mem _ s gz)
      convert h2 using 1
      abel
    have gzz1 : z * z1 ∈ T (p := p) z 2 1 :=
      T_anti (l := 1 + 1) (by omega) (by omega) (T_mul gz gz1)
    have gz1z : z1 * z ∈ T (p := p) z 2 1 :=
      T_anti (l := 1 + 1) (by omega) (by omega) (T_mul gz1 gz)
    set q1 := γ • (z * z1 + z1 * z) with hq1
    set q2 := α • (z * z1) + β • (z1 * z) with hq2
    have gq1 : q1 ∈ T (p := p) z 2 1 := Submodule.smul_mem _ _ (add_mem gzz1 gz1z)
    have gq2 : q2 ∈ T (p := p) z 2 1 :=
      add_mem (Submodule.smul_mem _ _ gzz1) (Submodule.smul_mem _ _ gz1z)
    have hb' : b - p2 - M - q2 ∈ J (p := p) z := by
      convert hb using 1
      rw [hq2]
      abel
    have g1 : ∀ {l a : ℕ} {y : ZMod n → B}, y ∈ T (p := p) z l a → y ∈ T (p := p) z 0 0 :=
      T_to_zero
    have p20 : p2 ∈ T (p := p) z 0 0 := by
      have := add_mem (g1 gp2) (T_one (p := p) (z := z))
      simpa using this
    have p10 : p1 ∈ T (p := p) z 0 0 := by
      have := add_mem (g1 gp1) (T_one (p := p) (z := z))
      simpa using this
    have J0 : ∀ {y : ZMod n → B}, y ∈ J (p := p) z → y ∈ T (p := p) z 0 0 := by
      intro y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
      exact add_mem (g1 hu) (g1 hv)
    have b0 : b ∈ T (p := p) z 0 0 := by
      have := add_mem (add_mem (add_mem (J0 hb') (g1 gq2)) (g1 gM)) p20
      convert this using 1
      abel
    -- the error terms
    have t1 : (a - p1 - ε • D - q1) * b ∈ J (p := p) z := J_mul b0 ha
    have t2 : (p1 + ε • D + q1) * (b - p2 - M - q2) ∈ J (p := p) z :=
      mul_J (add_mem (add_mem p10 (Submodule.smul_mem _ _ (g1 gD))) (g1 gq1)) hb'
    have t3 : (p1 - 1 - ε • z) * M ∈ J (p := p) z :=
      J_right (T_anti (by omega) (by omega) (T_mul hp1 gM))
    have t4 : ε • (z * (M - c • z1)) ∈ J (p := p) z :=
      Submodule.smul_mem _ _ (J_left (T_anti (by omega) (by omega) (T_mul gz hM)))
    have t5 : ε • (D * (p2 - 1 - s • z)) ∈ J (p := p) z :=
      Submodule.smul_mem _ _ (J_right (T_anti (by omega) (by omega) (T_mul gD hp2)))
    have t6 : ε • s • ((D - (l.1 : ZMod p) • z1) * z) ∈ J (p := p) z :=
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (J_left (T_anti (by omega) (by omega) (T_mul hD gz))))
    have t7 : ε • (D * M) ∈ J (p := p) z :=
      Submodule.smul_mem _ _ (J_left (T_anti (by omega) (by omega) (T_mul gD gM)))
    have t8 : (p1 - 1) * q2 ∈ J (p := p) z :=
      J_right (T_anti (by omega) (by omega) (T_mul gp1 gq2))
    have t9 : ε • (D * q2) ∈ J (p := p) z :=
      Submodule.smul_mem _ _ (J_right (T_anti (by omega) (by omega) (T_mul gD gq2)))
    have t10 : q1 * (p2 - 1) ∈ J (p := p) z :=
      J_right (T_anti (by omega) (by omega) (T_mul gq1 gp2))
    have t11 : q1 * M ∈ J (p := p) z :=
      J_right (T_anti (by omega) (by omega) (T_mul gq1 gM))
    have t12 : q1 * q2 ∈ J (p := p) z :=
      J_right (T_anti (by omega) (by omega) (T_mul gq1 gq2))
    have ht := add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
      (add_mem (add_mem t1 t2) t3) t4) t5) t6) t7) t8) t9) t10) t11) t12
    convert ht using 1
    have e1 : (α + γ + ε * c) • (z * z1) + (β + γ + ε * (l.1 * s)) • (z1 * z) =
        q1 + q2 + ε • (z * (c • z1)) + ε • s • (((l.1 : ZMod p) • z1) * z) := by
      rw [hq1, hq2, mul_smul_comm, smul_mul_assoc]
      module
    have e2 : a * b - p1 * p2 - (ε • D + M) - (α + γ + ε * c) • (z * z1) -
        (β + γ + ε * (l.1 * s)) • (z1 * z) =
        a * b - p1 * p2 - ε • D - M -
          (q1 + q2 + ε • (z * (c • z1)) + ε • s • (((l.1 : ZMod p) • z1) * z)) := by
      rw [← e1]
      abel
    rw [e2]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_sub, smul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
    abel

end OneSmallMatrixGroupDecidesWordCellularAutomata
