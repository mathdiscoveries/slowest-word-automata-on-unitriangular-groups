/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-!
# Differences on the ring of configurations

For an algebra `B` over `ZMod p` the configurations `ZMod n → B` form an algebra with the shift
`shf`. This file has the difference operator `dl = shf - 1`, its Leibniz rule, `dl ^ n = 0` for
`n = p ^ k`, and the spans `T z l a` of products of at least `l` differences of `z` whose orders
add up to at least `a`.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {B : Type*} [Ring B] [Algebra (ZMod p) B]

/-- The shift of configurations, `(shf y) i = y (i + 1)`. -/
def shf (p n : ℕ) (B : Type*) [Ring B] [Algebra (ZMod p) B] :
    Module.End (ZMod p) (ZMod n → B) where
  toFun y i := y (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The difference operator, `(dl y) i = y (i + 1) - y i`. -/
def dl (p n : ℕ) (B : Type*) [Ring B] [Algebra (ZMod p) B] :
    Module.End (ZMod p) (ZMod n → B) :=
  shf p n B - 1

theorem dl_eq (y : ZMod n → B) : dl p n B y = shf p n B y - y := rfl

theorem shf_eq (y : ZMod n → B) : shf p n B y = y + dl p n B y := by
  rw [dl_eq]; abel

theorem shf_mul (x y : ZMod n → B) : shf p n B (x * y) = shf p n B x * shf p n B y := rfl

theorem shf_pow_apply (a : ℕ) (y : ZMod n → B) (i : ZMod n) :
    (shf p n B ^ a) y i = y (i + a) := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shf p n B ^ a) y (i + 1) = _
    rw [ih]
    push_cast
    congr 1
    ring

/-- The Leibniz rule. -/
theorem dl_mul (x y : ZMod n → B) :
    dl p n B (x * y) = dl p n B x * y + x * dl p n B y + dl p n B x * dl p n B y := by
  simp only [dl_eq, shf_mul]
  noncomm_ring

theorem dl_one : dl p n B 1 = 0 := by
  rw [dl_eq]
  exact sub_self _

/-- `Delta ^ n = 0` for `n = p ^ k`. -/
theorem dl_pow_card (k : ℕ) : dl p (p ^ k) B ^ (p ^ k) = 0 := by
  have h1 : (Polynomial.X - 1 : Polynomial (ZMod p)) ^ (p ^ k) = Polynomial.X ^ (p ^ k) - 1 := by
    rw [sub_pow_char_pow, one_pow]
  have h2 := congrArg (Polynomial.aeval (shf p (p ^ k) B)) h1
  simp only [map_pow, map_sub, Polynomial.aeval_X, map_one] at h2
  rw [dl, h2, sub_eq_zero]
  refine LinearMap.ext fun y => funext fun i => ?_
  rw [shf_pow_apply]
  simp

theorem dl_pow_ge {k j : ℕ} (hj : p ^ k ≤ j) (y : ZMod (p ^ k) → B) :
    (dl p (p ^ k) B ^ j) y = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [pow_add, dl_pow_card, mul_zero]
  rfl

/-! ## Spans of products of differences -/

/-- The span of the products of `dl ^ j` applied to `z`, over the finite lists of orders `j` of
length at least `l` and sum at least `a`. -/
def T (z : ZMod n → B) (l a : ℕ) : Submodule (ZMod p) (ZMod n → B) :=
  Submodule.span (ZMod p) {v | ∃ L : List ℕ, l ≤ L.length ∧ a ≤ L.sum ∧
    v = (L.map fun j => (dl p n B ^ j) z).prod}

variable {z : ZMod n → B}

theorem T_list (L : List ℕ) :
    (L.map fun j => (dl p n B ^ j) z).prod ∈ T (p := p) z L.length L.sum :=
  Submodule.subset_span ⟨L, le_rfl, le_rfl, rfl⟩

theorem T_anti {l a l' a' : ℕ} (hl : l' ≤ l) (ha : a' ≤ a) :
    T (p := p) z l a ≤ T z l' a' :=
  Submodule.span_mono fun _ ⟨L, h1, h2, h3⟩ => ⟨L, hl.trans h1, ha.trans h2, h3⟩

theorem T_mul {l a l' a' : ℕ} {x y : ZMod n → B} (hx : x ∈ T (p := p) z l a)
    (hy : y ∈ T (p := p) z l' a') : x * y ∈ T (p := p) z (l + l') (a + a') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [T, T, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨L, h1, h2, rfl⟩, _, ⟨L', h1', h2', rfl⟩, rfl⟩
  exact ⟨L ++ L', by rw [List.length_append]; omega, by rw [List.sum_append]; omega, by simp⟩

theorem T_one : (1 : ZMod n → B) ∈ T (p := p) z 0 0 := by
  simpa using T_list (p := p) (z := z) []

theorem T_gen (j : ℕ) : (dl p n B ^ j) z ∈ T (p := p) z 1 j := by
  simpa using T_list (p := p) (z := z) [j]

theorem T_gen0 : z ∈ T (p := p) z 1 0 := by simpa using T_gen (p := p) (z := z) 0

theorem T_gen1 : dl p n B z ∈ T (p := p) z 1 1 := by simpa using T_gen (p := p) (z := z) 1

theorem T_two (a b : ℕ) : (dl p n B ^ a) z * (dl p n B ^ b) z ∈ T (p := p) z 2 (a + b) :=
  T_anti (l := 1 + 1) (by omega) le_rfl (T_mul (T_gen a) (T_gen b))

theorem dl_list (L : List ℕ) :
    dl p n B (L.map fun j => (dl p n B ^ j) z).prod ∈ T (p := p) z L.length (L.sum + 1) := by
  induction L with
  | nil => simp [dl_one]
  | cons j L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
    rw [dl_mul, ← Module.End.mul_apply, ← pow_succ']
    refine add_mem (add_mem ?_ ?_) ?_
    · exact T_anti (by omega) (by omega) (T_mul (T_gen (j + 1)) (T_list L))
    · exact T_anti (by omega) (by omega) (T_mul (T_gen j) ih)
    · exact T_anti (by omega) (by omega) (T_mul (T_gen (j + 1)) ih)

theorem dl_mem {l a : ℕ} {x : ZMod n → B} (hx : x ∈ T (p := p) z l a) :
    dl p n B x ∈ T (p := p) z l (a + 1) := by
  have : T (p := p) z l a ≤ (T (p := p) z l (a + 1)).comap (dl p n B) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨L, h1, h2, rfl⟩
    exact T_anti h1 (by omega) (dl_list L)
  exact this hx

theorem dl_pow_mem (j : ℕ) {l a : ℕ} {x : ZMod n → B} (hx : x ∈ T (p := p) z l a) :
    (dl p n B ^ j) x ∈ T (p := p) z l (a + j) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact dl_mem ih

/-- The Leibniz rule for a power of the difference and two factors: the terms of least total order
with their binomial coefficients. -/
theorem dl_pow_two (a b j : ℕ) :
    (dl p n B ^ j) ((dl p n B ^ a) z * (dl p n B ^ b) z) -
      ∑ ij ∈ antidiagonal j, j.choose ij.1 •
        ((dl p n B ^ (a + ij.1)) z * (dl p n B ^ (b + ij.2)) z) ∈
      T (p := p) z 2 (a + b + j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsum := Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i i' => (dl p n B ^ (a + i)) z * (dl p n B ^ (b + i')) z) j
    have h1 := dl_mem ih
    have h2 : ∀ ij ∈ antidiagonal j, dl p n B ((dl p n B ^ (a + ij.1)) z * (dl p n B ^ (b + ij.2)) z)
        - ((dl p n B ^ (a + (ij.1 + 1))) z * (dl p n B ^ (b + ij.2)) z +
          (dl p n B ^ (a + ij.1)) z * (dl p n B ^ (b + (ij.2 + 1))) z) ∈
        T (p := p) z 2 (a + b + j + 2) := by
      intro ij hij
      have hij' : ij.1 + ij.2 = j := mem_antidiagonal.1 hij
      rw [dl_mul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ',
        add_assoc a ij.1 1, add_assoc b ij.2 1, add_sub_cancel_left]
      exact T_anti le_rfl (by omega) (T_two _ _)
    have h3 := Submodule.sum_mem (T (p := p) z 2 (a + b + j + 2))
      (t := antidiagonal j) (f := fun ij => j.choose ij.1 •
        (dl p n B ((dl p n B ^ (a + ij.1)) z * (dl p n B ^ (b + ij.2)) z)
        - ((dl p n B ^ (a + (ij.1 + 1))) z * (dl p n B ^ (b + ij.2)) z +
          (dl p n B ^ (a + ij.1)) z * (dl p n B ^ (b + (ij.2 + 1))) z)))
      fun ij hij => Submodule.smul_of_tower_mem _ _ (h2 ij hij)
    have h4 : ∑ ij ∈ antidiagonal j, j.choose ij.2 •
        ((dl p n B ^ (a + (ij.1 + 1))) z * (dl p n B ^ (b + ij.2)) z) =
        ∑ ij ∈ antidiagonal j, j.choose ij.1 •
        ((dl p n B ^ (a + (ij.1 + 1))) z * (dl p n B ^ (b + ij.2)) z) :=
      Finset.sum_congr rfl fun ij hij => by
        have hij' : ij.1 + ij.2 = j := mem_antidiagonal.1 hij
        rw [Nat.choose_symm_of_eq_add hij'.symm]
    rw [hsum, h4]
    refine (Submodule.add_mem _ h1 h3 : _) |> fun h => ?_
    convert h using 1
    rw [map_sub, map_sum, pow_succ', Module.End.mul_apply]
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, map_nsmul]
    abel

/-! ## Shifts of one configuration -/

theorem shf_pow_sub (a : ℕ) :
    (shf p n B ^ a) z - z - (a : ZMod p) • dl p n B z ∈ T (p := p) z 1 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := dl_mem ih
    have h2 : (dl p n B ^ 2) z ∈ T (p := p) z 1 2 := T_gen 2
    rw [pow_two, Module.End.mul_apply] at h2
    have h3 := add_mem (add_mem ih (T_anti le_rfl (by omega) h1))
      (Submodule.smul_mem _ (a : ZMod p) h2)
    convert h3 using 1
    rw [pow_succ', Module.End.mul_apply, shf_eq, map_sub, map_sub, map_smul]
    push_cast
    module

end OneSmallMatrixGroupDecidesWordCellularAutomata
