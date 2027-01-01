/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Engine
public import OneSmallMatrixGroupDecidesWordCellularAutomata.Elimination
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Path matrices and the reduction to words

Lemma 1 of the written proof, for the group `U_(r+1)(F_p)` directly. A list `L` of at most `r`
letters gives strictly upper triangular matrices `pm p r L u`, one for each letter `u`, whose product
along a word `w` has the entry `1` at `(0, |L|)` exactly if `w = L`, among the words of length `|L|`.
So the coefficients of a noncommutative polynomial are entries of its values, and to test whether a
rule erases all configurations over `U_(r+1)(F_p)` it is enough to test the configurations `x` with
`x - 1 = newton k (pm p r L)`. They exist by `exists_cfg`, and `erases_of_paths` is this reduction.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- The square matrices of size `r + 1` over `ZMod p`. -/
abbrev Mat (p r : ℕ) : Type := Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod p)

/-! ## 1. The filtration given by costs of the steps `(k, k + 1)` -/

/-- Degree `c` consists of the upper triangular matrices whose entry `(i, j)` vanishes unless the
steps from `i` to `j` cost at least `c`, where the step `(k, k + 1)` costs `q k`. -/
def pathFil (p r : ℕ) [Fact p.Prime] (q : ℕ → ℕ) : Fil p (Mat p r) where
  F c :=
    { carrier := {M | ∀ i j, M i j ≠ 0 → i ≤ j ∧ c ≤ ∑ k ∈ Ico i.1 j.1, q k}
      add_mem' := by
        intro M N hM hN i j h
        by_cases h1 : M i j = 0
        · exact hN i j fun h2 => h (by rw [Matrix.add_apply, h1, h2, add_zero])
        · exact hM i j h1
      zero_mem' := fun i j h => absurd rfl h
      smul_mem' := by
        intro a M hM i j h
        exact hM i j fun h2 => h (by rw [Matrix.smul_apply, h2, smul_zero]) }
  anti := fun _ _ hc _ hM i j h => ⟨(hM i j h).1, hc.trans (hM i j h).2⟩
  one := by
    intro i j h
    have : i = j := by
      by_contra hne
      exact h (Matrix.one_apply_ne hne)
    exact ⟨this.le, Nat.zero_le _⟩
  mul := by
    intro a b M N hM hN i j h
    rw [Matrix.mul_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := hM i k (left_ne_zero_of_mul hk)
    have h2 := hN k j (right_ne_zero_of_mul hk)
    refine ⟨h1.1.trans h2.1, ?_⟩
    rw [← Finset.sum_Ico_consecutive _ (Fin.le_def.1 h1.1) (Fin.le_def.1 h2.1)]
    exact add_le_add h1.2 h2.2

theorem mem_pathFil {r : ℕ} {q : ℕ → ℕ} {c : ℕ} {M : Mat p r} :
    M ∈ (pathFil p r q).F c ↔ ∀ i j, M i j ≠ 0 → i ≤ j ∧ c ≤ ∑ k ∈ Ico i.1 j.1, q k := Iff.rfl

/-! ## 2. Path matrices -/

/-- The matrix of the letter `u` for the list `L`: the sum of the matrix units `(i, i + 1)` over the
positions `i` at which `L` has the letter `u`. -/
def pm (p r : ℕ) (L : List ℕ) (u : ℕ) : Mat p r :=
  Matrix.of fun i j => if j.1 = i.1 + 1 ∧ L[i.1]? = some u then 1 else 0

theorem pm_apply {r : ℕ} (L : List ℕ) (u : ℕ) (i j : Fin (r + 1)) :
    pm p r L u i j = if j.1 = i.1 + 1 ∧ L[i.1]? = some u then 1 else 0 := rfl

theorem pm_mem {r : ℕ} (L : List ℕ) (γ : ℕ → ℕ) (u : ℕ) :
    pm p r L u ∈ (pathFil p r fun k => γ (L.getD k 0)).F (γ u) := by
  intro i j h
  rw [pm_apply] at h
  have h1 : j.1 = i.1 + 1 ∧ L[i.1]? = some u := by
    by_contra hne
    exact h (ite_eq_right hne)
  refine ⟨Fin.le_def.2 (by omega), ?_⟩
  rw [h1.1, Nat.Ico_succ_singleton, Finset.sum_singleton]
  simp [List.getD, h1.2]

theorem sum_getD (L : List ℕ) (γ : ℕ → ℕ) :
    ∑ k ∈ Ico 0 L.length, γ (L.getD k 0) = (L.map γ).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [← Finset.range_eq_Ico] at ih ⊢
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih, add_comm]

theorem pm_prod {r : ℕ} (L : List ℕ) (hL : L.length ≤ r) (w : List ℕ) (i j : Fin (r + 1)) :
    (w.map (pm p r L)).prod i j = if j.1 = i.1 + w.length ∧ w <+: L.drop i.1 then 1 else 0 := by
  induction w generalizing i with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, add_zero, List.nil_prefix, and_true]
    rw [Matrix.one_apply]
    simp only [Fin.ext_iff, eq_comm]
  | cons u w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    by_cases hu : L[i.1]? = some u
    · have hlt : i.1 < L.length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hu
        exact absurd hu (by simp)
      have hi : i.1 + 1 < r + 1 := by omega
      rw [Finset.sum_eq_single (⟨i.1 + 1, hi⟩ : Fin (r + 1))]
      · rw [pm_apply, ite_eq_left ⟨rfl, hu⟩, one_mul, ih]
        have hd : L.drop i.1 = u :: L.drop (i.1 + 1) := by
          rw [List.drop_eq_getElem_cons hlt]
          congr 1
          rw [List.getElem?_eq_getElem hlt] at hu
          exact Option.some.inj hu
        rw [hd]
        simp only [List.length_cons, List.cons_prefix_cons, true_and]
        congr 1
        rw [show i.1 + 1 + w.length = i.1 + (w.length + 1) by omega]
      · intro k _ hk
        rw [pm_apply, ite_eq_right, zero_mul]
        rintro ⟨h1, -⟩
        exact hk (Fin.ext h1)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, ite_eq_right]
      · rintro ⟨-, h2⟩
        apply hu
        obtain ⟨s, hs⟩ := h2
        have := congrArg (fun l => l[0]?) hs
        simpa using this.symm
      · intro k _
        rw [pm_apply, ite_eq_right (fun h => hu h.2), zero_mul]

/-- The value of a noncommutative polynomial as a sum over words. -/
theorem lift_eq_sum {A : Type*} [Ring A] [Algebra (ZMod p) A] (g : ℕ → A)
    (f : FreeAlgebra (ZMod p) ℕ) :
    FreeAlgebra.lift (ZMod p) g f = (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.sum
      fun w a => a • (w.toList.map g).prod := by
  have h : FreeAlgebra.lift (ZMod p) g =
      (MonoidAlgebra.lift (ZMod p) A (FreeMonoid ℕ) (FreeMonoid.lift g)).comp
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ZMod p) (X := ℕ)).toAlgHom := by
    apply FreeAlgebra.hom_ext
    funext x
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [h, AlgHom.comp_apply, MonoidAlgebra.lift_apply]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [FreeMonoid.lift_apply]

/-- Coefficients are entries of values at path matrices. -/
theorem lift_pm {r : ℕ} (L : List ℕ) (hL : L.length ≤ r) (f : FreeAlgebra (ZMod p) ℕ) :
    FreeAlgebra.lift (ZMod p) (pm p r L) f 0 ⟨L.length, by omega⟩ = cf f (FreeMonoid.ofList L) := by
  classical
  rw [lift_eq_sum, Finsupp.sum, Matrix.sum_apply]
  have h1 : ∀ w : FreeMonoid ℕ, (w.toList.map (pm p r L)).prod 0 ⟨L.length, by omega⟩ =
      if w = FreeMonoid.ofList L then 1 else 0 := by
    intro w
    rw [pm_prod L hL]
    refine if_congr ?_ rfl rfl
    simp only [Fin.val_zero, zero_add, List.drop_zero]
    constructor
    · rintro ⟨h2, h3⟩
      exact FreeMonoid.toList.injective (h3.eq_of_length h2.symm)
    · rintro rfl
      exact ⟨rfl, List.prefix_rfl⟩
  simp only [Matrix.smul_apply, h1, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

/-! ## 3. Configurations of unitriangular matrices -/

/-- The inclusion of `U_(r+1)(F_p)` into the matrix algebra. -/
def inc (p r : ℕ) : unitriangularGroup p r →* Mat p r :=
  (Units.coeHom _).comp (unitriangularGroup p r).subtype

theorem inc_injective {r : ℕ} : Function.Injective (inc p r) := by
  intro g g' h
  exact Subtype.ext (Units.ext h)

instance {r : ℕ} : Finite (unitriangularGroup p r) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_injective _ (inc_injective (p := p) (r := r))

/-- A matrix that vanishes on and below the diagonal. -/
def Strict {r : ℕ} (M : Mat p r) : Prop := ∀ i j, M i j ≠ 0 → i < j

theorem strict_pm {r : ℕ} (L : List ℕ) (u : ℕ) : Strict (pm p r L u) := by
  intro i j h
  rw [pm_apply] at h
  have h1 : j.1 = i.1 + 1 ∧ L[i.1]? = some u := by
    by_contra hne
    exact h (ite_eq_right hne)
  exact Fin.lt_def.2 (by omega)

theorem strict_inc {r : ℕ} (g : unitriangularGroup p r) : Strict (inc p r g - 1) := by
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hij
  · subst hij
    refine absurd ?_ h
    rw [Matrix.sub_apply, Matrix.one_apply_eq]
    exact sub_eq_zero.2 (g.2.2 i)
  · refine absurd ?_ h
    rw [Matrix.sub_apply, Matrix.one_apply_ne hij.ne', sub_zero]
    exact g.2.1 i j hij

theorem exists_unit {r : ℕ} (M : Mat p r) (hM : Strict M) :
    ∃ g : unitriangularGroup p r, inc p r g = 1 + M := by
  have h0 : ∀ i j, j ≤ i → M i j = 0 := fun i j hij => by
    by_contra h
    exact absurd (hM i j h) (not_lt.2 hij)
  have hu : Matrix.IsUpperTriangular (1 + M) := by
    intro i j hij
    have hij' : j < i := hij
    rw [Matrix.add_apply, Matrix.one_apply_ne hij'.ne', h0 i j hij'.le, add_zero]
  have hd : (1 + M).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hu]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Matrix.add_apply, Matrix.one_apply_eq, h0 i i le_rfl, add_zero]
  have hunit : IsUnit (1 + M) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hd]; exact isUnit_one)
  obtain ⟨u, hu'⟩ := hunit
  refine ⟨⟨u, fun i j hij => ?_, fun i => ?_⟩, hu'⟩
  · rw [hu']
    exact hu hij
  · rw [hu', Matrix.add_apply, Matrix.one_apply_eq, h0 i i le_rfl, add_zero]

variable {k : ℕ}

/-- The configuration whose differences of the orders `0 ≤ j < p ^ k` at the site `0` are the
prescribed `N j`. The later members of `N` are not used. -/
def newton {B : Type*} [Ring B] [Algebra (ZMod p) B] (k : ℕ) (N : ℕ → B) : ZMod (p ^ k) → B :=
  fun i => ∑ j ∈ range (p ^ k), (i.val.choose j : ZMod p) • N j

theorem dl_newton {B : Type*} [Ring B] [Algebra (ZMod p) B] (N : ℕ → B)
    (hN : ∀ j, p ^ k ≤ j → N j = 0) :
    dl p (p ^ k) B (newton (p := p) k N) = newton (p := p) k fun j => N (j + 1) := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p ^ k := pow_pos hp.pos k
  haveI : NeZero (p ^ k) := ⟨hpos.ne'⟩
  funext i
  have h1 : newton (p := p) k N (i + 1) =
      ∑ j ∈ range (p ^ k), ((i.val + 1).choose j : ZMod p) • N j := by
    by_cases hi : i.val + 1 < p ^ k
    · have : (i + 1).val = i.val + 1 := by
        have h2 : ((i.val + 1 : ℕ) : ZMod (p ^ k)) = i + 1 := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
        rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
      simp only [newton, this]
    · have hv := ZMod.val_lt i
      have hi' : i.val + 1 = p ^ k := by omega
      have h0 : i + 1 = 0 := by
        have : ((i.val + 1 : ℕ) : ZMod (p ^ k)) = 0 := by rw [hi']; exact ZMod.natCast_self _
        rwa [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at this
      simp only [newton, h0, hi', ZMod.val_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · rw [Nat.choose_eq_zero_of_lt hj0,
          (ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_pow (by omega) (by omega))]
        simp
  change newton (p := p) k N (i + 1) - newton (p := p) k N i = _
  rw [h1]
  simp only [newton]
  rw [← Finset.sum_sub_distrib]
  have key : ∀ c m : ℕ, N m = 0 → 0 < m →
      ∑ j ∈ range m, (((c + 1).choose j : ZMod p) • N j - (c.choose j : ZMod p) • N j) =
        ∑ j ∈ range m, (c.choose j : ZMod p) • N (j + 1) := by
    intro c m hm hm0
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hm]
    simp only [Nat.choose_zero_right, sub_self, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, ← sub_smul]
    push_cast
    congr 1
    ring
  exact key _ _ (hN _ le_rfl) hpos

theorem dl_pow_newton {B : Type*} [Ring B] [Algebra (ZMod p) B] (j : ℕ) (N : ℕ → B)
    (hN : ∀ j, p ^ k ≤ j → N j = 0) :
    (dl p (p ^ k) B ^ j) (newton (p := p) k N) = newton (p := p) k fun j' => N (j' + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, dl_newton _ fun j' hj' => hN _ (by omega)]
    congr 1
    funext j'
    congr 1
    omega

theorem newton_zero {B : Type*} [Ring B] [Algebra (ZMod p) B] (N : ℕ → B) :
    newton (p := p) k N 0 = N 0 := by
  have hpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  haveI : NeZero (p ^ k) := ⟨hpos.ne'⟩
  simp only [newton, ZMod.val_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · intro h
    exact absurd (Finset.mem_range.2 hpos) h

/-- A configuration `x` in `U_(r+1)(F_p)` for which the differences of `x - 1` of the orders
`0 ≤ j < p ^ k` at the site `0` are the prescribed strictly upper triangular matrices `N j`. -/
theorem exists_cfg {r : ℕ} (N : ℕ → Mat p r) (hN : ∀ j, Strict (N j)) :
    ∃ x : ZMod (p ^ k) → unitriangularGroup p r, vl _ (inc p r) x - 1 = newton (p := p) k N := by
  have hs : ∀ i, Strict (newton (p := p) k N i) := by
    intro i a b hab
    by_contra hne
    apply hab
    simp only [newton, Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : N j a b = 0 := by
      by_contra h
      exact hne (hN j a b h)
    rw [this, smul_zero]
  choose x hx using fun i => exists_unit _ (hs i)
  refine ⟨x, funext fun i => ?_⟩
  rw [Pi.sub_apply, Pi.one_apply]
  change inc p r (x i) - 1 = _
  rw [hx, add_sub_cancel_left]

/-- Newton's forward difference formula at the site `0`. -/
theorem newton_forward {n : ℕ} {B : Type*} [Ring B] [Algebra (ZMod p) B] (y : ZMod n → B) (a : ℕ) :
    y a = ∑ j ∈ range (a + 1), (a.choose j : ZMod p) • (dl p n B ^ j) y 0 := by
  have h1 : (shf p n B ^ a) y 0 = y a := by rw [shf_pow_apply, zero_add]
  have h2 : shf p n B = dl p n B + 1 := by rw [dl, sub_add_cancel]
  rw [← h1, h2, (Commute.one_right (dl p n B)).add_pow]
  simp only [one_pow, mul_one, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.cast_comm, ← nsmul_eq_mul, LinearMap.smul_apply, Pi.smul_apply,
    ← Nat.cast_smul_eq_nsmul (ZMod p)]

/-! ## 4. Iterates as noncommutative polynomials -/

/-- For every time and site one noncommutative polynomial in the differences at the site `0` gives
the value of the iterate, for all configurations in `U_(r+1)(F_p)` together. -/
theorem universal_poly (r : ℕ) (W : Word) (t : ℕ) (i : ZMod (p ^ k)) :
    ∃ f : FreeAlgebra (ZMod p) ℕ, ∀ x : ZMod (p ^ k) → unitriangularGroup p r,
      inc p r ((wordMap _ W)^[t] x i) =
        FreeAlgebra.lift (ZMod p) (fun j => (dl p _ _ ^ j) (vl _ (inc p r) x - 1) 0) f := by
  haveI : NeZero (p ^ k) := ⟨(pow_pos (Fact.out : p.Prime).pos k).ne'⟩
  induction t generalizing i with
  | zero =>
    refine ⟨1 + ∑ j ∈ range (i.val + 1), (i.val.choose j : ZMod p) • FreeAlgebra.ι _ j,
      fun x => ?_⟩
    have h := newton_forward (p := p) (vl _ (inc p r) x - 1) i.val
    rw [ZMod.natCast_zmod_val] at h
    simp only [map_add, map_one, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
    rw [← h, Pi.sub_apply, Pi.one_apply, add_sub_cancel]
    rfl
  | succ t ih =>
    choose f hf using ih
    obtain ⟨N, hN⟩ := exists_inv_eq_pow (unitriangularGroup p r)
    refine ⟨(W.map fun l => if (l.2 : ℤ) = 1 then f (i + (l.1 : ZMod (p ^ k)))
      else f (i + (l.1 : ZMod (p ^ k))) ^ N).prod, fun x => ?_⟩
    rw [Function.iterate_succ_apply']
    simp only [wordMap]
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply]
    rcases Int.units_eq_one_or l.2 with h | h
    · simp only [h, Units.val_one, zpow_one, if_true]
      exact hf _ x
    · have h1 : ((-1 : ℤˣ) : ℤ) ≠ 1 := by decide
      rw [h, ite_eq_right h1, map_pow, ← hf _ x]
      simp only [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
      rw [hN, map_pow]

theorem iterate_sg {n : ℕ} {G : Type*} [Group G] (W : Word) (a t : ℕ) (x : ZMod n → G) :
    (wordMap n W)^[t] (sg a x) = sg a ((wordMap n W)^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext i
    simp only [wordMap, sg]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [add_right_comm]

theorem prod_strict {r : ℕ} (g : ℕ → Mat p r) (hg : ∀ j, Strict (g j)) (w : List ℕ)
    (hw : r < w.length) : (w.map g).prod = 0 := by
  have h1 : ∀ w : List ℕ, (w.map g).prod ∈ (pathFil p r fun _ => 1).F w.length := by
    intro w
    induction w with
    | nil => exact (pathFil p r fun _ => 1).one
    | cons a w ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm w.length 1]
      refine (pathFil p r fun _ => 1).mul ?_ ih
      intro i j h
      have := hg a i j h
      refine ⟨this.le, ?_⟩
      simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
      have := Fin.lt_def.1 this
      omega
  ext i j
  by_contra h
  have h2 := (h1 w i j h).2
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h2
  omega

/-- To erase all configurations it is enough to erase the relevant entry for each path. -/
theorem erases_of_paths {r : ℕ} (W : Word) (t : ℕ)
    (h : ∀ L : List ℕ, 1 ≤ L.length → ∀ hL : L.length ≤ r, (∀ u ∈ L, u < p ^ k) →
      ∀ x : ZMod (p ^ k) → unitriangularGroup p r,
        vl _ (inc p r) x - 1 = newton (p := p) k (pm p r L) →
        inc p r ((wordMap _ W)^[t] x 0) 0 ⟨L.length, by omega⟩ = 0) :
    ErasesAt (p ^ k) W (unitriangularGroup p r) t := by
  haveI : NeZero (p ^ k) := ⟨(pow_pos (Fact.out : p.Prime).pos k).ne'⟩
  obtain ⟨f, hf⟩ := universal_poly (p := p) (k := k) r W t 0
  have hcf : ∀ L : List ℕ, 1 ≤ L.length → L.length ≤ r → (∀ u ∈ L, u < p ^ k) →
      cf f (FreeMonoid.ofList L) = 0 := by
    intro L h1 h2 h3
    obtain ⟨x, hx⟩ := exists_cfg (k := k) (pm p r L) (strict_pm L)
    have h4 := h L h1 h2 h3 x hx
    rw [hf x, hx] at h4
    have hzero : ∀ j, p ^ k ≤ j → pm p r L j = 0 := by
      intro j hj
      ext a b
      rw [pm_apply, ite_eq_right]
      · rfl
      · rintro ⟨-, h5⟩
        have := h3 j (List.mem_of_getElem? h5)
        omega
    have h5 : (fun j => (dl p (p ^ k) (Mat p r) ^ j) (newton (p := p) k (pm p r L)) 0) =
        pm p r L := by
      funext j
      rw [dl_pow_newton j _ hzero, newton_zero, zero_add]
    rw [h5, lift_pm L h2] at h4
    exact h4
  have key : ∀ x : ZMod (p ^ k) → unitriangularGroup p r, (wordMap _ W)^[t] x 0 = 1 := by
    intro x
    set g : ℕ → Mat p r := fun j => (dl p _ _ ^ j) (vl _ (inc p r) x - 1) 0 with hg
    have hgs : ∀ j, Strict (g j) := by
      have hG : ∀ (j : ℕ) (i : ZMod (p ^ k)),
          Strict ((dl p (p ^ k) (Mat p r) ^ j) (vl _ (inc p r) x - 1) i) := by
        intro j
        induction j with
        | zero => exact fun i => strict_inc (x i)
        | succ j ih =>
          intro i a b hab
          rw [pow_succ', Module.End.mul_apply, dl_eq, Pi.sub_apply, Matrix.sub_apply] at hab
          by_contra hne
          have h1 : (dl p (p ^ k) (Mat p r) ^ j) (vl _ (inc p r) x - 1) (i + 1) a b = 0 := by
            by_contra h2
            exact hne (ih _ a b h2)
          have h2 : (dl p (p ^ k) (Mat p r) ^ j) (vl _ (inc p r) x - 1) i a b = 0 := by
            by_contra h2
            exact hne (ih _ a b h2)
          apply hab
          change (dl p (p ^ k) (Mat p r) ^ j) (vl _ (inc p r) x - 1) (i + 1) a b - _ = 0
          rw [h1, h2, sub_zero]
      exact fun j => hG j 0
    have h1 := hf x
    rw [← hg, lift_eq_sum, Finsupp.sum, Finset.sum_eq_single (1 : FreeMonoid ℕ)] at h1
    · simp only [FreeMonoid.toList_one, List.map_nil, List.prod_nil] at h1
      have h2 := congrFun (congrFun h1 0) 0
      have h3 : inc p r ((wordMap _ W)^[t] x 0) 0 0 = 1 := ((wordMap _ W)^[t] x 0).2.2 0
      rw [h3, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
      rw [← h2, one_smul] at h1
      exact inc_injective (h1.trans (map_one _).symm)
    · intro w _ hw
      by_cases h2 : r < w.toList.length
      · rw [prod_strict g hgs _ h2, smul_zero]
      · by_cases h3 : ∀ u ∈ w.toList, u < p ^ k
        · have h4 := hcf w.toList (by
            rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff]
            exact fun h5 => hw (FreeMonoid.toList.injective h5)) (by omega) h3
          change (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff w = 0 at h4
          rw [h4, zero_smul]
        · push Not at h3
          obtain ⟨u, hu, hu'⟩ := h3
          have h4 : g u = 0 := by
            rw [hg]
            simp only
            rw [dl_pow_ge hu']
            rfl
          obtain ⟨L₁, L₂, h5⟩ := List.append_of_mem hu
          rw [h5]
          simp [h4]
    · intro h2
      rw [Finsupp.notMem_support_iff.1 h2, zero_smul]
  intro x
  funext i
  have h1 := key (sg i.val x)
  rw [iterate_sg] at h1
  simp only [sg, zero_add, ZMod.natCast_zmod_val] at h1
  exact h1

/-! ## 5. The extinction time -/

theorem erasesAt_mono {n : ℕ} {G : Type*} [Group G] {W : Word} {t t' : ℕ} (h : ErasesAt n W G t)
    (ht : t ≤ t') : ErasesAt n W G t' := by
  have h1 : wordMap n W (1 : ZMod n → G) = 1 := by
    funext i
    simp [wordMap]
  intro x
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Function.iterate_add_apply, h x]
  exact Function.iterate_fixed h1 s

theorem extinctionTime_le {n r : ℕ} {W : Word} {t : ℕ}
    (h : ErasesAt n W (unitriangularGroup p r) t) : extinctionTime p n W r ≤ t :=
  iInf₂_le t h

theorem le_extinctionTime {n r : ℕ} {W : Word} {t : ℕ}
    (h : ∀ s < t, ¬ ErasesAt n W (unitriangularGroup p r) s) : (t : ℕ∞) ≤ extinctionTime p n W r := by
  refine le_iInf₂ fun s hs => ?_
  by_contra hlt
  exact h s (by exact_mod_cast not_le.1 hlt) hs

theorem erasesAt_of_eq {n r : ℕ} {W : Word} {t : ℕ} (h : extinctionTime p n W r = t) :
    ErasesAt n W (unitriangularGroup p r) t ∧
      ∀ s < t, ¬ ErasesAt n W (unitriangularGroup p r) s := by
  have h2 : ∀ s < t, ¬ ErasesAt n W (unitriangularGroup p r) s := by
    intro s hs h3
    have := extinctionTime_le h3
    rw [h] at this
    exact absurd hs (not_lt.2 (by exact_mod_cast this))
  refine ⟨?_, h2⟩
  by_contra h3
  have h4 : ((t + 1 : ℕ) : ℕ∞) ≤ extinctionTime p n W r := by
    refine le_extinctionTime fun s hs h5 => ?_
    exact h3 (erasesAt_mono h5 (by omega))
  rw [h] at h4
  have : t + 1 ≤ t := by exact_mod_cast h4
  omega

end OneSmallMatrixGroupDecidesWordCellularAutomata
