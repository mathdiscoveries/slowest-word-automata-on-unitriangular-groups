/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.TreeValues
public import OneSmallMatrixGroupDecidesWordCellularAutomata.Rate

/-!
# The two examples of Part 6

The upper bound for the first example comes from the computation with truncated polynomials, the one
for the second example from Part 5. The lower bounds come from configurations of powers of one
element, of order divisible by `9` in the first example and by `4` in the second. For the first
example on 3x3 matrices the upper bound is the one for all words, and the lower bound comes from a
start with two noncommuting entries.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

/-! ## 1. The words `y_0 y_1 y_1` for `p = n = 3` -/

/-- The value of `tau` for `p = n = 3` and `r = 5`. -/
theorem tau_example_three : tau 3 3 5 = 6 := by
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
  have h6 : minPlus (2 * 1 + 1) 6 = 8 := by rw [key 6 (by omega), h5, h4]
  refine tau_eq (p := 3) (k := 1) (t := 5) le_rfl ?_ ?_
  · change 5 < minPlus (2 * 1 + 1) 6
    rw [h6]
    norm_num
  · exact h5.le

/-- The value of `tau` for `p = n = 2` and `r = 2`. -/
theorem tau_example_two : tau 2 2 2 = 3 := by
  have h0 : ∀ u < 3, minPlus (2 * 1 + 1) u = 1 := fun u hu => minPlus_of_lt (by omega)
  have key : ∀ u, 3 ≤ u → minPlus (2 * 1 + 1) u =
      minPlus (2 * 1 + 1) (u - 1) + minPlus (2 * 1 + 1) (u - 3 + 1) := by
    intro u hu
    obtain ⟨i, hi1, hi2, hi⟩ := minPlus_eq (h := 1) le_rfl (show 2 * 1 + 1 ≤ u by omega)
    obtain rfl : i = 1 := by omega
    exact hi
  have h3 : minPlus (2 * 1 + 1) 3 = 2 := by rw [key 3 le_rfl, h0 _ (by omega), h0 _ (by omega)]
  have h4 : minPlus (2 * 1 + 1) 4 = 3 := by rw [key 4 (by omega), h3, h0 _ (by omega)]
  refine tau_eq (p := 2) (k := 1) (t := 2) le_rfl ?_ ?_
  · change 2 < minPlus (2 * 1 + 1) 4
    rw [h4]
    norm_num
  · exact h3.le

theorem wordMap_three {G : Type*} [Group G] (x : ZMod 3 → G) (i : ZMod 3) :
    wordMap 3 [(0, 1), (1, 1), (1, 1)] x i = x i * (x (i + 1) * x (i + 1)) := by
  simp [wordMap]

/-- The trees `y` compute the configuration `x` up to degree `6`. -/
def Tracks (N : Fin 3 → Mat 3 5) (y : Tree 5 × Tree 5 × Tree 5)
    (x : ZMod 3 → unitriangularGroup 3 5) : Prop :=
  y.1.ev N - inc 3 5 (x 0) ∈ (degFil 3 5).F 6 ∧ y.2.1.ev N - inc 3 5 (x 1) ∈ (degFil 3 5).F 6 ∧
    y.2.2.ev N - inc 3 5 (x 2) ∈ (degFil 3 5).F 6

theorem Tracks.step {N : Fin 3 → Mat 3 5} (hN : ∀ i, N i ∈ (degFil 3 5).F 1)
    {y : Tree 5 × Tree 5 × Tree 5} {x : ZMod 3 → unitriangularGroup 3 5} (h : Tracks N y x) :
    Tracks N (treeStep y) (wordMap 3 [(0, 1), (1, 1), (1, 1)] x) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [wordMap_three, map_mul, map_mul]
    exact Tree.mul_congr hN h0 (Tree.mul_congr hN h1 h1)
  · rw [wordMap_three, map_mul, map_mul]
    exact Tree.mul_congr hN h1 (Tree.mul_congr hN h2 h2)
  · rw [wordMap_three, map_mul, map_mul]
    exact Tree.mul_congr hN h2 (Tree.mul_congr hN h0 h0)

/-- If the trees are `1`, the configuration they compute is the all-identity configuration. -/
theorem Tracks.eq_one {N : Fin 3 → Mat 3 5} {y : Tree 5 × Tree 5 × Tree 5}
    {x : ZMod 3 → unitriangularGroup 3 5} (h : Tracks N y x)
    (hy : (fun x : Tree 5 × Tree 5 × Tree 5 => x.1.isOne && x.2.1.isOne && x.2.2.isOne) y = true) :
    x = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Bool.and_eq_true] at hy
  rw [Tree.ev_isOne _ hy.1.1] at h1
  rw [Tree.ev_isOne _ hy.1.2] at h2
  rw [Tree.ev_isOne _ hy.2] at h3
  have key : ∀ g : unitriangularGroup 3 5, 1 - inc 3 5 g ∈ (degFil 3 5).F 6 → g = 1 := by
    intro g hg
    refine eq_one_of_mem_deg (c := 6) (by norm_num) ?_
    rw [← neg_sub]
    exact neg_mem hg
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    revert i
    decide
  rcases hi with rfl | rfl | rfl
  · exact key _ h1
  · exact key _ h2
  · exact key _ h3

/-- The rule erases all configurations over `U_6(F_3)` after `5` steps. -/
theorem erases_example_three :
    ErasesAt 3 [(0, 1), (1, 1), (1, 1)] (unitriangularGroup 3 5) 5 := by
  intro x
  set N : Fin 3 → Mat 3 5 := fun i => inc 3 5 (x i) - 1 with hNdef
  have hN : ∀ i, N i ∈ (degFil 3 5).F 1 := fun i => inc_mem_deg _
  have hg : ∀ i : Fin 3, (Tree.gen i 4).ev N - inc 3 5 (x i) ∈ (degFil 3 5).F 6 := by
    intro i
    have h1 : (Tree.gen i 4).ev N - inc 3 5 (x i) = 0 := by
      rw [Tree.ev_gen, hNdef]
      simp only
      abel
    rw [h1]
    exact zero_mem _
  have h0 : Tracks N (Tree.gen 0 4, Tree.gen 1 4, Tree.gen 2 4) x := ⟨hg 0, hg 1, hg 2⟩
  exact (((((h0.step hN).step hN).step hN).step hN).step hN).eq_one tree_five

/-- The configuration with the entries `a`, `b`, `c` at the sites `0`, `1`, `2`. -/
def tri {G : Type*} (a b c : G) : ZMod 3 → G := fun i => if i = 0 then a else if i = 1 then b else c

/-- The rule does not erase all configurations over `U_6(F_3)` after `4` steps. -/
theorem not_erases_example_three :
    ¬ ErasesAt 3 [(0, 1), (1, 1), (1, 1)] (unitriangularGroup 3 5) 4 := by
  intro h
  obtain ⟨g, hg⟩ := exists_order (p := 3) (r := 5) (a := 1) (by norm_num)
  have h1 : ∀ u v w : ℤ, wordMap 3 [(0, 1), (1, 1), (1, 1)] (tri (g ^ u) (g ^ v) (g ^ w)) =
      tri (g ^ (u + (v + v))) (g ^ (v + (w + w))) (g ^ (w + (u + u))) := by
    intro u v w
    funext i
    rw [wordMap_three]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      revert i
      decide
    rcases hi with rfl | rfl | rfl
    · exact ((zpow_add g u _).trans (congrArg _ (zpow_add g v v))).symm
    · exact ((zpow_add g v _).trans (congrArg _ (zpow_add g w w))).symm
    · exact ((zpow_add g w _).trans (congrArg _ (zpow_add g u u))).symm
  have h2 := h (tri (g ^ (1 : ℤ)) (g ^ (0 : ℤ)) (g ^ (0 : ℤ)))
  rw [show 4 = 0 + 1 + 1 + 1 + 1 from rfl, Function.iterate_succ_apply, h1,
    Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h1, Function.iterate_succ_apply,
    h1, Function.iterate_zero_apply] at h2
  have h3 := hg _ (show g ^ _ = 1 from congrFun h2 0)
  norm_num at h3

/-- The step on 3x3 matrices needed for the extinction time of the first example over `U_3(F_3)`:
one start with two noncommuting entries is not erased after `3` steps. -/
theorem not_erases_example_three_small :
    ¬ ErasesAt 3 [(0, 1), (1, 1), (1, 1)] (unitriangularGroup 3 2) 3 := by
  intro h
  let M : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
  let N : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, 0, 0; 0, 1, 1; 0, 0, 1]
  have hM : (∀ i j : Fin 3, j < i → M i j = 0) ∧ ∀ i : Fin 3, M i i = 1 := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> decide +kernel
    · fin_cases i <;> decide +kernel
  have hN : (∀ i j : Fin 3, j < i → N i j = 0) ∧ ∀ i : Fin 3, N i i = 1 := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> decide +kernel
    · fin_cases i <;> decide +kernel
  let a : unitriangularGroup 3 2 :=
    ⟨⟨M, M * M, by decide +kernel, by decide +kernel⟩, hM⟩
  let b : unitriangularGroup 3 2 :=
    ⟨⟨N, N * N, by decide +kernel, by decide +kernel⟩, hN⟩
  have h1 : ∀ u v w : unitriangularGroup 3 2, wordMap 3 [(0, 1), (1, 1), (1, 1)] (tri u v w) =
      tri (u * (v * v)) (v * (w * w)) (w * (u * u)) := by
    intro u v w
    funext i
    rw [wordMap_three]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      revert i
      decide
    rcases hi with rfl | rfl | rfl <;> rfl
  have h2 : wordMap 3 [(0, 1), (1, 1), (1, 1)] (wordMap 3 [(0, 1), (1, 1), (1, 1)]
      (wordMap 3 [(0, 1), (1, 1), (1, 1)] (tri a b 1))) = 1 := h (tri a b 1)
  rw [h1, h1, h1] at h2
  have h3 := congrArg (inc 3 2) (congrFun h2 0)
  simp only [tri, ite_true, Pi.one_apply, map_mul, map_one] at h3
  have ha : inc 3 2 a = M := rfl
  have hb : inc 3 2 b = N := rfl
  rw [ha, hb] at h3
  revert h3
  decide +kernel

/-- For the first example, `T_W(2,3) = 4` and `tau_3(2,3) = 4`: the bound is met on 3x3 matrices. -/
theorem time_example_three_small :
    extinctionTime 3 3 [(0, 1), (1, 1), (1, 1)] 2 = 4 ∧ tau 3 3 2 = 4 := by
  have h1 : tau 3 3 2 = 4 := tau_odd (p := 3) (k := 1) (h := 1) le_rfl (by decide) le_rfl rfl
  have h2 : ErasesAt 3 [(0, 1), (1, 1), (1, 1)] (unitriangularGroup 3 2) (tau 3 3 2) :=
    erases_unitriangular (p := 3) (k := 1) le_rfl _ (by simp [exponentSum]) 2
  rw [h1] at h2
  refine ⟨le_antisymm (extinctionTime_le (p := 3) h2)
    (le_extinctionTime (p := 3) (t := 4) fun s hs hE => ?_), h1⟩
  exact not_erases_example_three_small (erasesAt_mono hE (by omega))

/-! ## 2. The word `y_0^(-1) y_1` for `p = n = 2` -/

theorem not_erases_example_two {r : ℕ} (hr : 2 ≤ r) :
    ¬ ErasesAt 2 [(0, -1), (1, 1)] (unitriangularGroup 2 r) 2 := by
  intro h
  obtain ⟨g, hg⟩ := exists_order (p := 2) (r := r) (a := 1) (by simpa using hr)
  have h1 : ∀ a : ZMod 2 → ℤ, wordMap 2 [(0, -1), (1, 1)] (fun i => g ^ a i) =
      fun i => g ^ (-a i + a (i + 1)) := by
    intro a
    funext i
    simp [wordMap, zpow_add]
  have h2 := congrFun (h fun i => g ^ (if i = 0 then 1 else 0 : ℤ)) 0
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, h1] at h2
  have h3 := hg _ h2
  revert h3
  decide

/-- The extinction time of `y_0^(-1) y_1` for `p = n = 2` and `r = 2` or `r = 3`. -/
theorem time_example_two {r : ℕ} (hr : 2 ≤ r) (hr3 : r ≤ 3) :
    extinctionTime 2 2 [(0, -1), (1, 1)] r = 3 := by
  have hs : (4 : ℤ) ∣ exponentSum [(0, -1), (1, 1)] := by
    simp [exponentSum]
  obtain ⟨t, ht⟩ := exists_time (p := 2) (k := 1) le_rfl [(0, -1), (1, 1)]
    (dvd_trans (by norm_num) hs) r
  have h1 := (four_divides (p := 2) (k := 1) le_rfl rfl _ hs (by omega) ht).1
  have h2 : Real.logb 2 r < 2 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast (by omega : 0 < r))]
    have : (r : ℝ) ≤ 3 := by exact_mod_cast hr3
    norm_num
    linarith
  have h3 : (t : ℝ) < 4 := by
    norm_num at h1
    linarith
  have h4 : t < 4 := by exact_mod_cast h3
  have h5 : 3 ≤ t := by
    by_contra h6
    exact not_erases_example_two hr (erasesAt_mono (erasesAt_of_eq ht).1 (by omega))
  obtain rfl : t = 3 := by omega
  exact ht

end OneSmallMatrixGroupDecidesWordCellularAutomata
