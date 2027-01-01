/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Main
public import OneSmallMatrixGroupDecidesWordCellularAutomata.CyclicTwo
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests of the definitions and witnesses for the hypotheses

Every test is a named public theorem. Section 1 evaluates each definition on concrete input, with
one statement that holds and one that fails. Section 2 has values for each compared theorem
that takes hypotheses or parameters, two compared theorems applied to concrete values, and further
words that meet the conditions inside the conclusions.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata.Sanity

open OneSmallMatrixGroupDecidesWordCellularAutomata
open scoped goldenRatio

/-! ## 1. Tests of the definitions -/

/-- A word is a list of letters with a site offset and a sign. -/
theorem word_length : ([(0, 1), (3, -1)] : Word).length = 2 := rfl

/-- The sign of a letter matters. -/
theorem word_sign_matters : ([(0, 1)] : Word) ≠ [(0, -1)] := by decide

/-- The word `y_0 y_1^(-1)` multiplies an entry by the inverse of the next one. -/
theorem wordMap_two_letters {G : Type} [Group G] (n : ℕ) (x : ZMod n → G) (i : ZMod n) :
    wordMap n [(0, 1), (1, -1)] x i = x i * (x (i + 1))⁻¹ := by
  simp [wordMap]

/-- The empty word sends every configuration to the all-identity configuration. -/
theorem wordMap_empty {G : Type} [Group G] (n : ℕ) (x : ZMod n → G) : wordMap n [] x = 1 := by
  funext i
  simp [wordMap]

/-- The sites are taken modulo `n`: on two sites the letter `y_2` reads the site itself. -/
theorem wordMap_wraps {G : Type} [Group G] (x : ZMod 2 → G) (i : ZMod 2) :
    wordMap 2 [(2, 1)] x i = x i := by
  have h : ((2 : ℕ) : ZMod 2) = 0 := by decide
  simp only [wordMap, List.map_cons, List.map_nil, List.prod_singleton, h, add_zero, Units.val_one,
    zpow_one]

/-- Two permutations of three points that do not commute, placed on two sites. -/
def twoSwaps : ZMod 2 → Equiv.Perm (Fin 3) :=
  fun i => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2

/-- The product is taken in the order of the word, not in the reverse order. -/
theorem wordMap_order_matters :
    wordMap 2 [(0, 1), (1, 1)] twoSwaps 0 ≠ twoSwaps 1 * twoSwaps 0 := by
  have h : wordMap 2 [(0, 1), (1, 1)] twoSwaps 0 = twoSwaps 0 * twoSwaps 1 := by
    simp [wordMap]
  rw [h]
  decide

/-- The matrix with rows `(1, 1)` and `(0, 1)` over `ZMod 2`. -/
def upperUnit : (Matrix (Fin (1 + 1)) (Fin (1 + 1)) (ZMod 2))ˣ :=
  ⟨!![1, 1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩

/-- The matrix with rows `(1, 0)` and `(1, 1)` over `ZMod 2`. -/
def lowerUnit : (Matrix (Fin (1 + 1)) (Fin (1 + 1)) (ZMod 2))ˣ :=
  ⟨!![1, 0; 1, 1], !![1, 0; 1, 1], by decide, by decide⟩

theorem isUnitriangular_upperUnit : IsUnitriangular 2 1 upperUnit := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · intro i
    fin_cases i <;> rfl

theorem not_isUnitriangular_lowerUnit : ¬ IsUnitriangular 2 1 lowerUnit := by
  intro h
  have h10 : lowerUnit.val 1 0 = 0 := h.1 1 0 (by decide)
  revert h10
  decide

theorem upperUnit_mem : upperUnit ∈ unitriangularGroup 2 1 := isUnitriangular_upperUnit

theorem lowerUnit_not_mem : lowerUnit ∉ unitriangularGroup 2 1 := not_isUnitriangular_lowerUnit

/-- The nontrivial element of `U_2(F_2)`. -/
def upperElement : unitriangularGroup 2 1 := ⟨upperUnit, upperUnit_mem⟩

theorem upperElement_ne_one : upperElement ≠ (1 : unitriangularGroup 2 1) := by
  intro h
  have h1 := congrArg (fun g : unitriangularGroup 2 1 => g.1.val 0 1) h
  revert h1
  decide

/-- `U_2(F_2)` has only the two elements `1` and `upperElement`. -/
theorem eq_one_or_upperElement (g : unitriangularGroup 2 1) : g = 1 ∨ g = upperElement := by
  have h10 : g.1.val 1 0 = 0 := g.2.1 1 0 (by decide)
  have h00 : g.1.val 0 0 = 1 := g.2.2 0
  have h11 : g.1.val 1 1 = 1 := g.2.2 1
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (g.1.val 0 1) with h01 | h01
  · left
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  · right
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11

theorem upperElement_mul_self : upperElement * upperElement = (1 : unitriangularGroup 2 1) := by
  apply Subtype.ext
  apply Units.ext
  change upperUnit.val * upperUnit.val = 1
  decide

/-- On two sites the rule `x_i x_(i+1)` over `U_2(F_2)` erases everything in two steps. -/
theorem erasesAt_two : ErasesAt 2 [(0, 1), (1, 1)] (unitriangularGroup 2 1) 2 := by
  intro x
  have hc : ∀ g g' : unitriangularGroup 2 1, g * g' * (g' * g) = 1 := by
    intro g g'
    rcases eq_one_or_upperElement g with rfl | rfl <;>
      rcases eq_one_or_upperElement g' with rfl | rfl <;>
      simp [upperElement_mul_self]
  have h2 : ∀ i : ZMod 2, i + 1 + 1 = i := by decide
  funext i
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, wordMap,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.cast_zero, Nat.cast_one,
    add_zero, Units.val_one, zpow_one, mul_one, h2, Pi.one_apply]
  exact hc _ _

/-- One step is not enough. -/
theorem not_erasesAt_one : ¬ ErasesAt 2 [(0, 1), (1, 1)] (unitriangularGroup 2 1) 1 := by
  intro h
  have h0 := congrFun (h fun i => if i = 0 then upperElement else 1) 0
  refine upperElement_ne_one ?_
  simpa [wordMap] using h0

theorem not_erasesAt_zero (W : Word) : ¬ ErasesAt 2 W (unitriangularGroup 2 1) 0 := by
  intro h
  exact upperElement_ne_one (congrFun (h fun _ => upperElement) 0)

/-- The extinction time of the rule `x_i x_(i+1)` on two sites over `U_2(F_2)` is `2`. -/
theorem extinctionTime_product : extinctionTime 2 2 [(0, 1), (1, 1)] 1 = 2 := by
  apply le_antisymm
  · exact iInf₂_le 2 erasesAt_two
  · refine le_iInf₂ fun t ht => ?_
    have h0 : t ≠ 0 := by
      rintro rfl
      exact not_erasesAt_zero _ ht
    have h1 : t ≠ 1 := by
      rintro rfl
      exact not_erasesAt_one ht
    have h2 : 2 ≤ t := by omega
    exact_mod_cast h2

/-- The identity rule `x_i` never erases, so its extinction time is infinite. -/
theorem extinctionTime_identity : extinctionTime 2 2 [(0, 1)] 1 = ⊤ := by
  have hid : ∀ x : ZMod 2 → unitriangularGroup 2 1, wordMap 2 [(0, 1)] x = x := by
    intro x
    funext i
    simp [wordMap]
  refine iInf₂_eq_top.2 fun t ht => ?_
  have h := congrFun (ht fun _ => upperElement) 0
  rw [Function.iterate_fixed (hid _)] at h
  exact absurd h upperElement_ne_one

theorem extinctionTime_ne_one : extinctionTime 2 2 [(0, 1), (1, 1)] 1 ≠ 1 := by
  rw [extinctionTime_product]
  decide

theorem exponentSum_value : exponentSum [(0, 1), (2, 1), (5, -1)] = 1 := by decide

theorem exponentSum_ne : exponentSum [(0, 1), (2, -1)] ≠ 2 := by decide

theorem indexSum_value : indexSum [(0, 1), (2, 1), (5, -1)] = -3 := by decide

theorem indexSum_ne : indexSum [(0, -1), (1, 1)] ≠ 0 := by decide

theorem pairSum_value : pairSum [(0, 1), (2, 1), (5, -1)] = -6 := by decide

/-- Exchanging the two letters changes the sign of `A`. -/
theorem pairSum_reversed : pairSum [(2, 1), (0, 1)] = -2 := by decide

theorem pairSum_ne : pairSum [(1, 1), (0, 1)] ≠ pairSum [(0, 1), (1, 1)] := by decide

/-- For `p = 2` the word `y_0 y_1` is full. -/
theorem isFull_two : IsFull 2 [(0, 1), (1, 1)] := Or.inr ⟨rfl, by decide, by decide⟩

/-- For `p = 3` the word `y_0^(-1) y_1` is full. -/
theorem isFull_three : IsFull 3 [(0, -1), (1, 1)] :=
  Or.inl ⟨by decide, by decide, by decide⟩

/-- For `p = 2` the word `y_0^(-1) y_1` is not full: its exponent sum is `0`. -/
theorem not_isFull_two : ¬ IsFull 2 [(0, -1), (1, 1)] := by
  rintro (⟨h, -⟩ | ⟨-, h, -⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- For `p = 3` the word `y_0 y_1 y_0^(-1) y_1^(-1)` is not full: its index sum is `0`. -/
theorem not_isFull_three : ¬ IsFull 3 [(0, 1), (1, 1), (0, -1), (1, -1)] := by
  rintro (⟨-, -, h⟩ | ⟨h, -⟩)
  · exact h (by decide)
  · exact absurd h (by decide)

theorem shift_two : shift 2 = 1 := rfl

theorem shift_three_ne : shift 3 ≠ 1 := by decide

theorem oddSpan_two : oddSpan 2 4 = 5 := rfl

theorem oddSpan_three_ne : oddSpan 3 9 ≠ 10 := by decide

theorem minPlus_small {m u : ℕ} (h : u < m) : minPlus m u = 1 := by
  rw [minPlus, dite_eq_left h]

/-- For `m = 3` the recurrence is the Fibonacci recurrence. -/
theorem minPlus_three_step (u : ℕ) :
    minPlus 3 (u + 3) = minPlus 3 (u + 2) + minPlus 3 (u + 1) := by
  rw [minPlus, dite_eq_right (by omega)]
  have hs : {v : ℕ | ∃ (i : ℕ) (_ : 1 ≤ i ∧ i ≤ (3 - 1) / 2),
      v = minPlus 3 (u + 3 - i) + minPlus 3 (u + 3 - 3 + i)} =
      {minPlus 3 (u + 2) + minPlus 3 (u + 1)} := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain rfl : i = 1 := by omega
      rfl
    · rintro rfl
      exact ⟨1, by omega, rfl⟩
  rw [hs, csInf_singleton]

/-- The values of `D_3` at `0, ..., 6` are `1, 1, 1, 2, 3, 5, 8`. -/
theorem minPlus_three_values :
    minPlus 3 0 = 1 ∧ minPlus 3 1 = 1 ∧ minPlus 3 2 = 1 ∧ minPlus 3 3 = 2 ∧ minPlus 3 4 = 3 ∧
      minPlus 3 5 = 5 ∧ minPlus 3 6 = 8 := by
  have h0 : minPlus 3 0 = 1 := minPlus_small (by decide)
  have h1 : minPlus 3 1 = 1 := minPlus_small (by decide)
  have h2 : minPlus 3 2 = 1 := minPlus_small (by decide)
  have h3 : minPlus 3 3 = 2 := by rw [minPlus_three_step 0, h2, h1]
  have h4 : minPlus 3 4 = 3 := by rw [minPlus_three_step 1, h3, h2]
  have h5 : minPlus 3 5 = 5 := by rw [minPlus_three_step 2, h4, h3]
  have h6 : minPlus 3 6 = 8 := by rw [minPlus_three_step 3, h5, h4]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- For `m = 5` the recurrence takes a minimum over the two indices `i = 1` and `i = 2`. At `u = 9`
they give `D_5(8) + D_5(5) = 6` and `D_5(7) + D_5(6) = 5`, so the value is `5`. -/
theorem minPlus_five_nine : minPlus 5 9 = 5 := by
  have h : ∀ u < 5, minPlus 5 u = 1 := fun u hu => minPlus_small hu
  have step : ∀ u, minPlus 5 (u + 5) =
      min (minPlus 5 (u + 4) + minPlus 5 (u + 1)) (minPlus 5 (u + 3) + minPlus 5 (u + 2)) := by
    intro u
    rw [minPlus, dite_eq_right (by omega)]
    have hs : {v : ℕ | ∃ (i : ℕ) (_ : 1 ≤ i ∧ i ≤ (5 - 1) / 2),
        v = minPlus 5 (u + 5 - i) + minPlus 5 (u + 5 - 5 + i)} =
        {minPlus 5 (u + 4) + minPlus 5 (u + 1), minPlus 5 (u + 3) + minPlus 5 (u + 2)} := by
      ext v
      constructor
      · rintro ⟨i, hi, rfl⟩
        have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
    rw [hs, csInf_pair]
  have h5 : minPlus 5 5 = 2 := by
    rw [step 0, h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide)]
    rfl
  have h6 : minPlus 5 6 = 2 := by
    rw [step 1, h5, h _ (by decide), h _ (by decide), h _ (by decide)]
    rfl
  have h7 : minPlus 5 7 = 3 := by
    rw [step 2, h6, h5, h _ (by decide), h _ (by decide)]
    rfl
  have h8 : minPlus 5 8 = 4 := by
    rw [step 3, h7, h6, h5, h _ (by decide)]
    rfl
  rw [step 4, h8, h7, h6, h5]
  rfl

theorem minPlus_three_ne : minPlus 3 3 ≠ 1 := by
  rw [minPlus_three_values.2.2.2.1]
  decide

/-- `tau_2(3,2) = 4`, since `D_3(4) = 3` and `D_3(5) = 5`. -/
theorem tau_two_two_three : tau 2 2 3 = 4 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := minPlus_three_values
  apply le_antisymm
  · refine Nat.sInf_le ?_
    change 3 < minPlus 3 5
    omega
  · refine le_csInf ⟨4, ?_⟩ fun t ht => ?_
    · change 3 < minPlus 3 5
      omega
    · by_contra hlt
      change 3 < minPlus 3 (t + 1) at ht
      have : t < 4 := by omega
      interval_cases t <;> simp only [Nat.reduceAdd] at ht <;> omega

/-- `tau_3(5,3) = 6`, since `D_3(5) = 5` and `D_3(6) = 8`. -/
theorem tau_three_three_five : tau 3 3 5 = 6 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := minPlus_three_values
  apply le_antisymm
  · refine Nat.sInf_le ?_
    change 5 < minPlus 3 6
    omega
  · refine le_csInf ⟨6, ?_⟩ fun t ht => ?_
    · change 5 < minPlus 3 6
      omega
    · by_contra hlt
      change 5 < minPlus 3 t at ht
      have : t < 6 := by omega
      interval_cases t <;> omega

theorem tau_ne : tau 2 2 3 ≠ 3 := by
  rw [tau_two_two_three]
  decide

/-- For `m = 3` the growth constant is the golden ratio. -/
theorem growthRoot_three : growthRoot 3 = φ := by
  have hs : {x : ℝ | 1 < x ∧ x ^ ((3 + 1) / 2) = x + 1} = {φ} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      change x ^ 2 = x + 1 at h
      have hg := Real.goldenRatio_sq
      have h1 := Real.one_lt_goldenRatio
      have h2 : (x - φ) * (x + φ - 1) = 0 := by linear_combination h - hg
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exfalso
        linarith
    · rintro rfl
      exact ⟨Real.one_lt_goldenRatio, Real.goldenRatio_sq⟩
  rw [growthRoot, hs, csInf_singleton]

theorem growthRoot_three_ne : growthRoot 3 ≠ 2 := by
  rw [growthRoot_three]
  exact Real.goldenRatio_lt_two.ne

/-- The augmentation ideal consists of the elements whose coefficients have sum `0`. -/
theorem mem_augmentationIdeal {p : ℕ} {G : Type} [Group G] (f : MonoidAlgebra (ZMod p) G) :
    f ∈ augmentationIdeal p G ↔ (f.coeff.sum fun _ a => a) = 0 := by
  simp [augmentationIdeal, MonoidAlgebra.lift_apply]

/-- `g - 1` lies in the augmentation ideal for every group element `g`. -/
theorem of_sub_one_mem.{u} {p : ℕ} {G : Type u} [Group G] (g : G) :
    MonoidAlgebra.of (ZMod p) G g - 1 ∈ augmentationIdeal p G := by
  simp [augmentationIdeal]

theorem one_not_mem_augmentationIdeal {G : Type} [Group G] :
    (1 : MonoidAlgebra (ZMod 2) G) ∉ augmentationIdeal 2 G := by
  simp [augmentationIdeal]

theorem powerWord_value : powerWord 2 (-1) = [(0, 1), (0, 1), (1, -1)] := by decide

theorem powerWord_ne : powerWord 1 (-1) ≠ powerWord (-1) 1 := by decide

/-! ## 2. Witnesses for the hypotheses -/

theorem isUnitriangular_mul_nonvacuous :
    ∃ (p r : ℕ) (g g' : (Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p))ˣ)
      (_ : IsUnitriangular p r g) (_ : IsUnitriangular p r g'), True :=
  ⟨2, 1, upperUnit, upperUnit, isUnitriangular_upperUnit, isUnitriangular_upperUnit, trivial⟩

theorem isUnitriangular_inv_nonvacuous :
    ∃ (p r : ℕ) (g : (Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p))ˣ)
      (_ : IsUnitriangular p r g), True :=
  ⟨2, 1, upperUnit, isUnitriangular_upperUnit, trivial⟩

theorem sub_index_lt_nonvacuous :
    ∃ (m u i : ℕ) (_ : ¬ u < m) (_ : 1 ≤ i ∧ i ≤ (m - 1) / 2), True :=
  ⟨3, 3, 1, by decide, by decide, trivial⟩

theorem sub_add_index_lt_nonvacuous :
    ∃ (m u i : ℕ) (_ : ¬ u < m) (_ : 1 ≤ i ∧ i ≤ (m - 1) / 2), True :=
  ⟨5, 7, 2, by decide, by decide, trivial⟩

theorem recurrence_well_defined_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨2, ⟨Nat.prime_two⟩, 1, le_rfl, trivial⟩

theorem part1_extinction_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ) (_ : 1 ≤ k) (_ : Word), True :=
  ⟨3, ⟨Nat.prime_three⟩, 2, by decide, [(0, 1), (4, -1)], trivial⟩

theorem part2_universal_bound_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ) (_ : 1 ≤ k) (W : Word) (_ : (p : ℤ) ∣ exponentSum W)
      (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨3, ⟨Nat.prime_three⟩, 1, le_rfl, [(0, 1), (1, 1), (1, 1)], by decide, 5, by decide, trivial⟩

/-- For the group of order two and `p = 2` the square of the augmentation ideal is zero. -/
theorem augmentationIdeal_cyclicTwo_sq.{u} : augmentationIdeal 2 CyclicTwo.{u} ^ (1 + 1) = ⊥ := by
  have hform : ∀ f ∈ augmentationIdeal 2 CyclicTwo.{u},
      ∃ a : ZMod 2, f = a • (1 + MonoidAlgebra.of (ZMod 2) CyclicTwo.{u} cyclicGen) := by
    intro f hf
    have hne : (1 : CyclicTwo.{u}) ≠ cyclicGen := by
      intro h
      have h' := congrArg ULift.down h
      revert h'
      decide
    have hsplit : f = f.coeff 1 • (1 : MonoidAlgebra (ZMod 2) CyclicTwo.{u}) +
        f.coeff cyclicGen • MonoidAlgebra.of (ZMod 2) CyclicTwo.{u} cyclicGen := by
      ext g
      rcases eq_one_or_cyclicGen g with rfl | rfl
      · simp [MonoidAlgebra.one_def, hne.symm]
      · simp [MonoidAlgebra.one_def, hne]
    have hsum : f.coeff 1 + f.coeff cyclicGen = 0 := by
      have h0 : MonoidAlgebra.lift (ZMod 2) (ZMod 2) CyclicTwo.{u} 1 f = 0 := hf
      rw [hsplit] at h0
      simpa using h0
    have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
    refine ⟨f.coeff 1, ?_⟩
    rw [smul_add]
    conv_lhs => rw [hsplit, h2 _ _ hsum]
  have hsq : (1 + MonoidAlgebra.of (ZMod 2) CyclicTwo.{u} cyclicGen) *
      (1 + MonoidAlgebra.of (ZMod 2) CyclicTwo.{u} cyclicGen) = 0 := by
    have hu : MonoidAlgebra.of (ZMod 2) CyclicTwo.{u} cyclicGen *
        MonoidAlgebra.of (ZMod 2) CyclicTwo.{u} cyclicGen = 1 := by
      rw [← map_mul, cyclicTwo_mul_self, map_one]
    have hchar : ∀ f : MonoidAlgebra (ZMod 2) CyclicTwo.{u}, f + f = 0 := by
      intro f
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← one_smul (ZMod 2) f, ← add_smul, h11, zero_smul]
    rw [mul_add, add_mul, add_mul, hu, one_mul, mul_one, one_mul]
    rw [add_comm (MonoidAlgebra.of (ZMod 2) CyclicTwo.{u} cyclicGen) 1]
    exact hchar _
  rw [eq_bot_iff, pow_succ, pow_one, Submodule.mul_le]
  intro f hf g hg
  obtain ⟨a, rfl⟩ := hform f hf
  obtain ⟨b, rfl⟩ := hform g hg
  rw [Submodule.mem_bot, smul_mul_smul_comm, hsq, smul_zero]

/-- So the identity is the only `g` with `g - 1` in that square. -/
theorem cyclicTwo_cutoff.{u} (g : CyclicTwo.{u})
    (hg : MonoidAlgebra.of (ZMod 2) CyclicTwo.{u} g - 1 ∈
      augmentationIdeal 2 CyclicTwo.{u} ^ (1 + 1)) : g = 1 := by
  rw [augmentationIdeal_cyclicTwo_sq, Submodule.mem_bot, sub_eq_zero] at hg
  exact MonoidAlgebra.of_injective (hg.trans (map_one _).symm)

theorem part2_finite_p_groups_nonvacuous.{u} :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ) (_ : 1 ≤ k) (W : Word) (_ : (p : ℤ) ∣ exponentSum W)
      (G : Type u) (_ : Group G) (_ : Finite G) (_ : IsPGroup p G) (r : ℕ) (_ : 1 ≤ r)
      (_ : ∀ g : G,
        MonoidAlgebra.of (ZMod p) G g - 1 ∈ augmentationIdeal p G ^ (r + 1) → g = 1)
      (t : ℕ) (_ : tau p (p ^ k) r ≤ t) (_ : ZMod (p ^ k) → G), True :=
  ⟨2, ⟨Nat.prime_two⟩, 1, le_rfl, [(0, 1), (1, 1)], by decide, CyclicTwo.{u}, inferInstance,
    inferInstance, isPGroup_cyclicTwo, 1, le_rfl, cyclicTwo_cutoff, tau 2 (2 ^ 1) 1, le_rfl,
    fun _ => 1, trivial⟩

/-- Here `p = n = 3`, so the assumption on `9` is in force; the exponent sum is `9`. -/
theorem part3_one_group_decides_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ) (_ : 1 ≤ k) (W : Word) (_ : (p : ℤ) ∣ exponentSum W)
      (_ : p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W), True :=
  ⟨3, ⟨Nat.prime_three⟩, 1, le_rfl, powerWord 1 8, by decide, fun _ => by decide, trivial⟩

theorem part3_tau_values_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨2, ⟨Nat.prime_two⟩, 2, by decide, trivial⟩

theorem part4_rate_gap_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ) (_ : 1 ≤ k) (W : Word) (_ : (p : ℤ) ∣ exponentSum W)
      (_ : p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W), True :=
  ⟨2, ⟨Nat.prime_two⟩, 1, le_rfl, [(0, 1), (1, 1)], by decide, fun h => absurd h.1 (by decide),
    trivial⟩

theorem part5_four_divides_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (W : Word) (_ : (4 : ℤ) ∣ exponentSum W) (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨1, le_rfl, [(0, -1), (1, 1)], by decide, 3, by decide, trivial⟩

theorem corollary_two_site_power_rules_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ) (_ : 1 ≤ k) (a : ℤ) (b : ℤ) (_ : a ≠ 0) (_ : b ≠ 0),
      True :=
  ⟨5, ⟨Nat.prime_five⟩, 1, le_rfl, 1, 4, by decide, by decide, trivial⟩

theorem corollary_basic_rules_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ) (_ : 1 ≤ k) (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨2, ⟨Nat.prime_two⟩, 1, le_rfl, 3, by decide, trivial⟩

theorem word_automata_extinction_law_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : ℕ) (_ : 1 ≤ k) (_ : Word), True :=
  ⟨2, ⟨Nat.prime_two⟩, 1, le_rfl, [(0, 1), (1, 1)], trivial⟩

/-- The main theorem at `p = n = 2` and the word `y_0 y_1`, which is full: for `4`-by-`4` matrices
the extinction time equals `tau`. The proof applies `word_automata_extinction_law` to these values
and uses the equivalence in Part 3. -/
theorem word_automata_extinction_law_applied :
    extinctionTime 2 (2 ^ 1) [(0, 1), (1, 1)] 3 = (tau 2 (2 ^ 1) 3 : ℕ∞) :=
  have h := ((word_automata_extinction_law.{0} 2 1 le_rfl [(0, 1), (1, 1)]).2.2 (by decide)).2.2.1
    (fun h => absurd h.1 (by decide))
  have hr : ∀ r ≥ 1, extinctionTime 2 (2 ^ 1) [(0, 1), (1, 1)] r = (tau 2 (2 ^ 1) r : ℕ∞) :=
    (h.1.out 3 1).1 isFull_two
  hr 3 (by decide)

/-- The corollary on two-site rules at `p = n = 3`, `a = 1` and `b = 8`, where the assumption on `9`
is in force: for `3`-by-`3` matrices the extinction time equals `tau`. The proof applies
`corollary_two_site_power_rules` to these values. -/
theorem corollary_two_site_power_rules_applied :
    extinctionTime 3 (3 ^ 1) (powerWord 1 8) 2 = (tau 3 (3 ^ 1) 2 : ℕ∞) :=
  ((corollary_two_site_power_rules.{0} 3 1 le_rfl 1 8 (by decide) (by decide)).2.1 (by decide)
    (by decide) (fun _ => by decide)).2 (by decide) 2 (by decide)

/-- A word whose exponent sum `3` does not divide: the first case of Part 1 occurs. -/
theorem some_word_not_dividing : ¬ (3 : ℤ) ∣ exponentSum [(0, 1)] := by decide

/-- A word that meets the assumptions of Parts 3 and 4 for `p = n = 3` and is full. -/
theorem some_full_word_nine_divides :
    (3 : ℤ) ∣ exponentSum (powerWord 1 8) ∧ (9 : ℤ) ∣ exponentSum (powerWord 1 8) ∧
      IsFull 3 (powerWord 1 8) :=
  ⟨by decide, by decide, Or.inl ⟨by decide, by decide, by decide⟩⟩

/-- For `p = 2` the word `y_0^(-1) y_1` meets the assumptions of Part 3 and both assumptions of
Part 5, and by `not_isFull_two` it is not full. -/
theorem some_word_four_divides :
    (2 : ℤ) ∣ exponentSum [(0, -1), (1, 1)] ∧ (4 : ℤ) ∣ exponentSum [(0, -1), (1, 1)] ∧
      Odd (indexSum [(0, -1), (1, 1)]) := by decide

/-- Exponents that meet the assumptions of the corollary: `a = 1`, `b = 8` for `p = 3` with `n = 3`,
and `a = b = 1` for `p = 2`. In both cases the word is full. -/
theorem some_exponents :
    ((3 : ℤ) ∣ 1 + 8 ∧ (9 : ℤ) ∣ 1 + 8 ∧ ¬ (3 : ℤ) ∣ 1 ∧ IsFull 3 (powerWord 1 8)) ∧
      (Even ((1 : ℤ) + 1) ∧ Odd (1 : ℤ) ∧ ((1 : ℤ) + 1) % 4 = 2 ∧ IsFull 2 (powerWord 1 1)) :=
  ⟨⟨by decide, by decide, by decide, Or.inl ⟨by decide, by decide, by decide⟩⟩,
    ⟨by decide, by decide, by decide, Or.inr ⟨rfl, by decide, by decide⟩⟩⟩

end OneSmallMatrixGroupDecidesWordCellularAutomata.Sanity
