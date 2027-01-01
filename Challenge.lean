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
# Word cellular automata on unitriangular groups: statements

Put matrices from `U_(r+1)(F_p)` on a ring of `n = p ^ k` sites and update every site at once by one
fixed word in nearby entries and their inverses. This file holds the definitions and the statements
of Parts 1 to 6 of the theorem in `sources/target.md` and of its corollary. The last theorem puts
Parts 1 to 5 together, without the values of `tau` in Part 3. It imports only Mathlib. The proofs
of the compared theorems are placeholders here.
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

/-! ## 6. The compared theorems

Unless a theorem fixes them otherwise, `p` is a prime, `k ≥ 1`, the ring has `n = p ^ k` sites,
`m = oddSpan p (p ^ k)`, and `W` is any word. -/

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
  sorry

/-- **Part 1 (extinction).** If `p` does not divide `s(W)`, the extinction time is infinite for
every `r ≥ 1`. If `p` divides `s(W)`, it is finite for every `r ≥ 1`. -/
theorem part1_extinction (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (W : Word) :
    (¬ (p : ℤ) ∣ exponentSum W → ∀ r ≥ 1, extinctionTime p (p ^ k) W r = ⊤) ∧
    ((p : ℤ) ∣ exponentSum W → ∀ r ≥ 1, extinctionTime p (p ^ k) W r < ⊤) := by
  sorry

/-- **Part 2 (universal bound).** If `p` divides `s(W)`, then `T_W(r,n) ≤ tau_p(r,n)` for every
`r ≥ 1`. -/
theorem part2_universal_bound (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (W : Word)
    (hs : (p : ℤ) ∣ exponentSum W) (r : ℕ) (hr : 1 ≤ r) :
    extinctionTime p (p ^ k) W r ≤ (tau p (p ^ k) r : ℕ∞) := by
  sorry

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
  sorry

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
  sorry

/-- **The values of `tau` in Part 3.** With `n = p ^ k`: `tau_p(2,n) = (3n - 1) / 2` for odd `p`,
`tau_2(3,n) = 7n / 4` for `n ≥ 4`, and `tau_2(3,2) = 4`. The two quotients are stated with the
denominators cleared, so nothing is rounded. -/
theorem part3_tau_values (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    (Odd p → 2 * tau p (p ^ k) 2 + 1 = 3 * p ^ k) ∧
    (p = 2 → 4 ≤ p ^ k → 4 * tau p (p ^ k) 3 = 7 * p ^ k) ∧
    (p = 2 → p ^ k = 2 → tau p (p ^ k) 3 = 4) := by
  sorry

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
  sorry

/-- **Part 5 (characteristic two, exponent sum divisible by 4).** Let `p = 2`, `n = 2 ^ k`, let `4`
divide `s(W)` and let `r ≥ 1`. The extinction time is a natural number `t` with
`t ≤ n + (n / 2) log_2 r`, and if `c(W)` is odd, then also
`t ≥ (n / 2) (floor(log_2 r) + 1)`. -/
theorem part5_four_divides (k : ℕ) (hk : 1 ≤ k) (W : Word) (hs : (4 : ℤ) ∣ exponentSum W)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ t : ℕ, extinctionTime 2 (2 ^ k) W r = (t : ℕ∞) ∧
      (t : ℝ) ≤ (2 : ℝ) ^ k + (2 : ℝ) ^ k / 2 * Real.logb 2 r ∧
      (Odd (indexSum W) → (2 : ℝ) ^ k / 2 * ((⌊Real.logb 2 r⌋ : ℝ) + 1) ≤ (t : ℝ)) := by
  sorry

/-- **Part 6, first example.** For `p = n = 3` and `W = y_0 y_1 y_1` one has `s(W) = 3`, `c(W) = 2`
and `A(W) = 2`, so `W` is full, but `T_W(5,3) = 5` while `tau_3(5,3) = 6`. So the assumption
`9 ∣ s(W)` cannot be omitted in Part 3 when `p = n = 3`. -/
theorem part6_example_three :
    exponentSum [(0, 1), (1, 1), (1, 1)] = 3 ∧ indexSum [(0, 1), (1, 1), (1, 1)] = 2 ∧
    pairSum [(0, 1), (1, 1), (1, 1)] = 2 ∧ IsFull 3 [(0, 1), (1, 1), (1, 1)] ∧
    extinctionTime 3 3 [(0, 1), (1, 1), (1, 1)] 5 = 5 ∧ tau 3 3 5 = 6 ∧
    ¬ ∀ r ≥ 1, extinctionTime 3 3 [(0, 1), (1, 1), (1, 1)] r = (tau 3 3 r : ℕ∞) := by
  sorry

/-- **Part 6, second example.** For `p = n = 2` and `W = y_0^(-1) y_1` one has
`T_W(2,2) = tau_2(2,2) = 3`, but `T_W(3,2) = 3` while `tau_2(3,2) = 4`. So for `p = 2` the value
`r_0 = 3` in Part 3 cannot be replaced by `2`. -/
theorem part6_example_two :
    (2 : ℤ) ∣ exponentSum [(0, -1), (1, 1)] ∧
    extinctionTime 2 2 [(0, -1), (1, 1)] 2 = 3 ∧ tau 2 2 2 = 3 ∧
    extinctionTime 2 2 [(0, -1), (1, 1)] 3 = 3 ∧ tau 2 2 3 = 4 ∧
    ¬ ∀ r ≥ 1, extinctionTime 2 2 [(0, -1), (1, 1)] r = (tau 2 2 r : ℕ∞) := by
  sorry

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
  sorry

/-- **Corollary, the two basic rules.** For every `r ≥ 1`, the rule `x_i x_(i+1)` for `p = 2` and
the rule `x_i^(-1) x_(i+1)` for odd `p` have extinction time exactly `tau_p(r,n)`, the least `t`
with `D_m(t + e) > r`. -/
theorem corollary_basic_rules (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : 1 ≤ r) :
    (p = 2 → extinctionTime p (p ^ k) [(0, 1), (1, 1)] r = (tau p (p ^ k) r : ℕ∞)) ∧
    (Odd p → extinctionTime p (p ^ k) [(0, -1), (1, 1)] r = (tau p (p ^ k) r : ℕ∞)) := by
  sorry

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
  sorry

end OneSmallMatrixGroupDecidesWordCellularAutomata
