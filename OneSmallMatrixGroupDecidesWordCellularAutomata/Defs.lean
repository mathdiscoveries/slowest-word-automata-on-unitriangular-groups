/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.TFAE

/-!
# Word cellular automata on unitriangular groups: definitions

The objects of `sources/target.md`: words and their update rules on a ring of `n` sites, the group
of upper unitriangular matrices over `ZMod p`, extinction times, the three integers attached to a
word, the min-plus recurrence with its hitting time, the growth constant and full words.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Filter Topology

/-! ## 1. Words and their update rules -/

/-- A word `W = y_(i_1)^(eps_1) ... y_(i_q)^(eps_q)`: the finite list of its letters
`(i_h, eps_h)` in order, with `i_h` a natural number and `eps_h` a unit of `ℤ`, that is `1` or
`-1`. The list may be empty and need not be reduced. -/
abbrev Word : Type := List (ℕ × ℤˣ)

/-- The rule `F_W` on configurations `x : ZMod n → G`: the new entry at the site `i` is the product
`x (i + i_1) ^ eps_1 * ... * x (i + i_q) ^ eps_q` in the order of the word, with sites taken
modulo `n`. The empty product is `1`. All sites are updated at once. -/
def wordMap.{u} (n : ℕ) (W : Word) {G : Type u} [Group G] (x : ZMod n → G) : ZMod n → G :=
  fun i => (W.map fun l => x (i + (l.1 : ZMod n)) ^ (l.2 : ℤ)).prod

/-- `ErasesAt n W G t`: after exactly `t` steps the rule `F_W` has turned every configuration with
entries in `G` into the all-identity configuration. -/
def ErasesAt.{u} (n : ℕ) (W : Word) (G : Type u) [Group G] (t : ℕ) : Prop :=
  ∀ x : ZMod n → G, (wordMap n W)^[t] x = 1

/-! ## 2. The unitriangular group and the extinction time -/

/-- An invertible matrix over `ZMod p` with zeros below the diagonal and ones on it. -/
def IsUnitriangular (p r : ℕ) (g : (Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p))ˣ) : Prop :=
  (∀ i j, j < i → g.val i j = 0) ∧ ∀ i, g.val i i = 1

/-- The identity matrix is unitriangular. -/
theorem isUnitriangular_one (p r : ℕ) : IsUnitriangular p r 1 := by
  constructor
  · intro i j h
    simp [h.ne']
  · intro i
    simp

/-- Products of unitriangular matrices are unitriangular. -/
theorem isUnitriangular_mul (p r : ℕ) {g g' : (Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p))ˣ}
    (hg : IsUnitriangular p r g) (hg' : IsUnitriangular p r g') :
    IsUnitriangular p r (g * g') := by
  constructor
  · intro i j h
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hk | hk
    · rw [hg.1 i k hk, zero_mul]
    · rw [hg'.1 k j (lt_of_lt_of_le h hk), mul_zero]
  · intro i
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hg.2 i, hg'.2 i, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hg.1 i k h, zero_mul]
      · rw [hg'.1 k i h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- Inverses of unitriangular matrices are unitriangular. -/
theorem isUnitriangular_inv (p r : ℕ) {g : (Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p))ˣ}
    (hg : IsUnitriangular p r g) : IsUnitriangular p r g⁻¹ := by
  have hlow : ∀ i j, j < i → (g⁻¹).val i j = 0 := by
    have hb : Matrix.BlockTriangular g.val id := fun i j h => hg.1 i j h
    let _ := g.invertible
    have h := Matrix.blockTriangular_inv_of_blockTriangular hb
    intro i j hij
    rw [Matrix.coe_units_inv]
    exact h hij
  refine ⟨hlow, fun i => ?_⟩
  have h1 : (g.val * (g⁻¹).val) i i = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
  · rwa [hg.2 i, one_mul] at h1
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hg.1 i k h, zero_mul]
    · rw [hlow k i h, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The group `U_(r+1)(F_p)` of upper triangular `(r+1)`-by-`(r+1)` matrices over `ZMod p` with all
diagonal entries `1`, under matrix multiplication. -/
def unitriangularGroup (p r : ℕ) : Subgroup (Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p))ˣ where
  carrier := {g | IsUnitriangular p r g}
  one_mem' := isUnitriangular_one p r
  mul_mem' := isUnitriangular_mul p r
  inv_mem' := isUnitriangular_inv p r

/-- The extinction time `T_W(r,n)` over `U_(r+1)(F_p)`: the least number of steps after which `F_W`
has turned every configuration into the all-identity configuration, and `⊤` if there is no such
number. -/
noncomputable def extinctionTime (p n : ℕ) (W : Word) (r : ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : ErasesAt n W (unitriangularGroup p r) t), (t : ℕ∞)

/-! ## 3. Three integers attached to a word -/

/-- `s(W)`, the sum of all exponents `eps_h`. -/
def exponentSum (W : Word) : ℤ :=
  (W.map fun l => (l.2 : ℤ)).sum

/-- `c(W)`, the sum of all `eps_h * i_h`. -/
def indexSum (W : Word) : ℤ :=
  (W.map fun l => (l.2 : ℤ) * (l.1 : ℤ)).sum

/-- `A(W)`, the sum of `eps_h * eps_h' * (i_h' - i_h)` over all pairs of positions `h < h'`. -/
def pairSum (W : Word) : ℤ :=
  ∑ h : Fin W.length, ∑ h' : Fin W.length,
    if h < h' then
      ((W.get h).2 : ℤ) * ((W.get h').2 : ℤ) * (((W.get h').1 : ℤ) - ((W.get h).1 : ℤ))
    else 0

/-- `W` is full for the prime `p`: either `p` is odd, `p` divides `s(W)` and `p` does not divide
`c(W) * A(W)`, or `p = 2`, `s(W)` leaves the remainder `2` on division by `4` and `c(W)` is odd. -/
def IsFull (p : ℕ) (W : Word) : Prop :=
  (Odd p ∧ (p : ℤ) ∣ exponentSum W ∧ ¬ (p : ℤ) ∣ indexSum W * pairSum W) ∨
    (p = 2 ∧ exponentSum W % 4 = 2 ∧ Odd (indexSum W))

/-! ## 4. The recurrence, its hitting time and the growth constant -/

/-- The first argument in the recurrence is smaller than `u`. -/
theorem sub_index_lt {m u i : ℕ} (hu : ¬ u < m) (hi : 1 ≤ i ∧ i ≤ (m - 1) / 2) : u - i < u :=
  Nat.sub_lt (hi.1.trans (hi.2.trans ((Nat.div_le_self _ _).trans
    ((Nat.sub_le _ _).trans (Nat.le_of_not_lt hu))))) hi.1

/-- The second argument in the recurrence is smaller than `u`. -/
theorem sub_add_index_lt {m u i : ℕ} (hu : ¬ u < m) (hi : 1 ≤ i ∧ i ≤ (m - 1) / 2) :
    u - m + i < u :=
  have h0 : 0 < m - 1 := Nat.pos_of_ne_zero fun h => by
    rw [h] at hi
    exact absurd (hi.1.trans hi.2) (by decide)
  have h1 : i < m := (hi.2.trans (Nat.div_le_self _ _)).trans_lt
    (Nat.sub_lt (h0.trans_le (Nat.sub_le _ _)) Nat.one_pos)
  (Nat.add_lt_add_left h1 _).trans_eq (Nat.sub_add_cancel (Nat.le_of_not_lt hu))

/-- The recurrence `D_m`: `D_m(u) = 1` for `u < m`, and for `u ≥ m` the value `D_m(u)` is the
minimum of `D_m(u - i) + D_m(u - m + i)` over the integers `i` with `1 ≤ i ≤ (m - 1) / 2`.
The minimum is over a nonempty set when `m ≥ 3`, the only case in use. -/
noncomputable def minPlus (m u : ℕ) : ℕ :=
  if hu : u < m then 1
  else sInf {v : ℕ | ∃ (i : ℕ) (hi : 1 ≤ i ∧ i ≤ (m - 1) / 2),
    v = minPlus m (u - i) + minPlus m (u - m + i)}
termination_by u
decreasing_by
  · exact sub_index_lt hu hi
  · exact sub_add_index_lt hu hi

/-- The number `e`: `1` if `p = 2`, and `0` otherwise. -/
def shift (p : ℕ) : ℕ :=
  if p = 2 then 1 else 0

/-- The span `m = n + e`. It is odd and at least `3` when `n` is a positive power of the
prime `p`. -/
def oddSpan (p n : ℕ) : ℕ :=
  n + shift p

/-- `tau_p(r,n)`, the least `t` with `D_m(t + e) > r`, where `m = n + e`. -/
noncomputable def tau (p n r : ℕ) : ℕ :=
  sInf {t : ℕ | r < minPlus (oddSpan p n) (t + shift p)}

/-- `lambda_m`, the real number `x > 1` with `x ^ ((m + 1) / 2) = x + 1`. For odd `m ≥ 3` there is
exactly one, so the infimum is that number. For the values of `m` in use, `m = oddSpan p (p ^ k)`
with `p` prime and `k ≥ 1`, this is part of `recurrence_well_defined`. -/
noncomputable def growthRoot (m : ℕ) : ℝ :=
  sInf {x : ℝ | 1 < x ∧ x ^ ((m + 1) / 2) = x + 1}

/-! ## 5. The augmentation ideal and the two-site power words -/

/-- The augmentation ideal `I` of the group algebra `F_p[G]`, as a subspace over `ZMod p`: the
elements whose coefficients have sum `0`. Its power `I ^ k` is the span of all products of `k`
elements of `I`. For `k ≥ 1` this is the usual power of the ideal. -/
noncomputable def augmentationIdeal.{u} (p : ℕ) (G : Type u) [Group G] :
    Submodule (ZMod p) (MonoidAlgebra (ZMod p) G) :=
  LinearMap.ker (MonoidAlgebra.lift (ZMod p) (ZMod p) G 1).toLinearMap

/-- The word `y_0^a y_1^b` for integers `a` and `b`: `|a|` letters `y_0` with the sign of `a`,
followed by `|b|` letters `y_1` with the sign of `b`. -/
def powerWord (a b : ℤ) : Word :=
  List.replicate a.natAbs (0, if 0 < a then 1 else -1) ++
    List.replicate b.natAbs (1, if 0 < b then 1 else -1)

end OneSmallMatrixGroupDecidesWordCellularAutomata
