/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.MinPlus
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-!
# Elimination in a free associative algebra

Lemma 10 of the written proof. A subspace of a free algebra is called free here if it has a basis
of homogeneous elements that generates a free subalgebra freely. For a nonzero homogeneous element
`a` of a free subspace `V`, `elimination` removes `a`: in its proof the iterated commutators of `a`
with a complement of `a` in `V` span a free subspace again, and the commutator with `a` is injective
on it. The theorem states the properties of the two subspaces that are used later, and not how they
are built.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

variable {K : Type} [Field K]

/-! ## 1. Coefficients and homogeneous elements -/

/-- The coefficient of the word `w` in an element of the free algebra. -/
noncomputable def cf {ι : Type} (f : FreeAlgebra K ι) (w : FreeMonoid ι) : K :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff w

theorem cf_add {ι : Type} (f g : FreeAlgebra K ι) (w : FreeMonoid ι) :
    cf (f + g) w = cf f w + cf g w := by simp [cf]

theorem cf_smul {ι : Type} (a : K) (f : FreeAlgebra K ι) (w : FreeMonoid ι) :
    cf (a • f) w = a * cf f w := by simp [cf]

theorem cf_ext {ι : Type} {f g : FreeAlgebra K ι} (h : ∀ w, cf f w = cf g w) : f = g := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  exact h w

theorem cf_ι {ι : Type} {x : ι} {w : FreeMonoid ι} (h : cf (FreeAlgebra.ι K x) w ≠ 0) :
    FreeMonoid.of x = w := by
  classical
  by_contra hne
  exact h (by simp [cf, FreeAlgebra.equivMonoidAlgebraFreeMonoid, Finsupp.single_apply, hne])

/-- The elements whose words all have total cost `c`, where the letter `i` costs `γ i`. -/
def Homog {ι : Type} (K : Type) [Field K] (γ : ι → ℕ) (c : ℕ) : Submodule K (FreeAlgebra K ι) where
  carrier := {f | ∀ w, cf f w ≠ 0 → (w.toList.map γ).sum = c}
  add_mem' := by
    intro f g hf hg w hw
    by_cases h : cf f w = 0
    · exact hg w fun h' => hw (by rw [cf_add, h, h', add_zero])
    · exact hf w h
  zero_mem' := by
    intro w hw
    exact absurd (by simp [cf]) hw
  smul_mem' := by
    intro a f hf w hw
    exact hf w fun h => hw (by rw [cf_smul, h, mul_zero])

theorem homog_ι {ι : Type} (γ : ι → ℕ) (x : ι) : FreeAlgebra.ι K x ∈ Homog K γ (γ x) := by
  intro w hw
  rw [← cf_ι hw]
  simp

theorem homog_mul {ι : Type} {γ : ι → ℕ} {c c' : ℕ} {f g : FreeAlgebra K ι}
    (hf : f ∈ Homog K γ c) (hg : g ∈ Homog K γ c') : f * g ∈ Homog K γ (c + c') := by
  classical
  intro w hw
  rw [cf, map_mul, MonoidAlgebra.coeff_mul] at hw
  obtain ⟨u, hu, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨v, hv, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 : u * v = w := by
    by_contra h
    simp [h] at h2
  have h4 := hf u (Finsupp.mem_support_iff.1 hu)
  have h5 := hg v (Finsupp.mem_support_iff.1 hv)
  rw [← h3, FreeMonoid.toList_mul, List.map_append, List.sum_append, h4, h5]

/-- The commutator with a fixed element. -/
def ad {A : Type*} [Ring A] [Algebra K A] (a : A) : Module.End K A :=
  LinearMap.mulLeft K a - LinearMap.mulRight K a

theorem ad_apply {A : Type*} [Ring A] [Algebra K A] (a y : A) :
    ad (K := K) a y = a * y - y * a := rfl

theorem homog_ad {ι : Type} {γ : ι → ℕ} {c c' : ℕ} {f g : FreeAlgebra K ι}
    (hf : f ∈ Homog K γ c) (hg : g ∈ Homog K γ c') : ad (K := K) f g ∈ Homog K γ (c + c') := by
  rw [ad_apply]
  refine sub_mem (homog_mul hf hg) ?_
  rw [add_comm]
  exact homog_mul hg hf

theorem map_ad_pow {A A' : Type*} [Ring A] [Algebra K A] [Ring A'] [Algebra K A'] (φ : A →ₐ[K] A')
    (a y : A) (k : ℕ) : φ ((ad (K := K) a ^ k) y) = (ad (K := K) (φ a) ^ k) (φ y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih, ad_apply, ad_apply]
    simp

/-! ## 2. Free families -/

/-- The family `b` generates a free algebra freely. -/
def FreeFam {ι : Type} {A : Type*} [Ring A] [Algebra K A] (b : ι → A) : Prop :=
  Function.Injective (FreeAlgebra.lift K b)

theorem linearIndependent_letters (ι : Type) :
    LinearIndependent K (FreeAlgebra.ι K : ι → FreeAlgebra K ι) := by
  have h := (FreeAlgebra.basisFreeMonoid K ι).linearIndependent.comp FreeMonoid.of
    FreeMonoid.of_injective
  convert h using 1
  funext x
  simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem FreeFam.linearIndependent {ι : Type} {A : Type*} [Ring A] [Algebra K A] {b : ι → A}
    (h : FreeFam (K := K) b) : LinearIndependent K b := by
  have h1 := (linearIndependent_letters (K := K) ι).map' (FreeAlgebra.lift K b).toLinearMap
    (LinearMap.ker_eq_bot.2 h)
  convert h1 using 1
  funext x
  simp

/-- Replacing one member of a free family by a combination in which it occurs keeps it free. -/
theorem FreeFam.update {ι : Type} [DecidableEq ι] {A : Type*} [Ring A] [Algebra K A] {b : ι → A}
    (h : FreeFam (K := K) b) (l : ι →₀ K) {i₀ : ι} (hi : l i₀ ≠ 0) :
    FreeFam (K := K) (Function.update b i₀ (Finsupp.linearCombination K b l)) := by
  set e := (FreeAlgebra.ι K : ι → FreeAlgebra K ι) with he
  set σ := FreeAlgebra.lift K (Function.update e i₀ (Finsupp.linearCombination K e l)) with hσ
  set τ := FreeAlgebra.lift K (Function.update e i₀
    ((l i₀)⁻¹ • (e i₀ - Finsupp.linearCombination K e (l.erase i₀)))) with hτ
  have h1 : FreeAlgebra.lift K (Function.update b i₀ (Finsupp.linearCombination K b l)) =
      (FreeAlgebra.lift K b).comp σ := by
    apply FreeAlgebra.hom_ext
    funext i
    simp only [Function.comp_apply, FreeAlgebra.lift_ι_apply, AlgHom.comp_apply, hσ]
    by_cases hii : i = i₀
    · subst hii
      simp only [Function.update_self]
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
      simp [he]
    · simp [Function.update_of_ne hii, he]
  have h2 : τ.comp σ = AlgHom.id K _ := by
    apply FreeAlgebra.hom_ext
    funext i
    simp only [Function.comp_apply, FreeAlgebra.lift_ι_apply, AlgHom.comp_apply, hσ,
      AlgHom.id_apply]
    by_cases hii : i = i₀
    · subst hii
      simp only [Function.update_self]
      have h3 : τ (Finsupp.linearCombination K e (l.erase i)) =
          Finsupp.linearCombination K e (l.erase i) := by
        rw [Finsupp.linearCombination_apply, map_finsuppSum]
        refine Finsupp.sum_congr fun j hj => ?_
        have hj' : j ≠ i := by
          rintro rfl
          simp at hj
        rw [map_smul, hτ, he, FreeAlgebra.lift_ι_apply, Function.update_of_ne hj']
      have h4 : Finsupp.linearCombination K e l =
          l i • e i + Finsupp.linearCombination K e (l.erase i) := by
        conv_lhs => rw [← Finsupp.single_add_erase i l]
        rw [map_add, Finsupp.linearCombination_single]
      have h5 : τ (e i) = (l i)⁻¹ • (e i - Finsupp.linearCombination K e (l.erase i)) := by
        rw [hτ, he, FreeAlgebra.lift_ι_apply, Function.update_self]
      rw [h4, map_add, map_smul, h3, h5, smul_smul, mul_inv_cancel₀ hi, one_smul, sub_add_cancel]
    · rw [Function.update_of_ne hii, hτ, he, FreeAlgebra.lift_ι_apply, Function.update_of_ne hii]
  have h3 : Function.Injective σ := by
    intro x y hxy
    have := congrArg τ hxy
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, h2] at this
  rw [FreeFam, h1]
  exact h.comp h3

/-- The derivation of a free algebra that sends each letter `j` to the letter `s j`, read off from
a homomorphism to two-by-two matrices. -/
theorem exists_der {ι : Type} (s : ι → ι) :
    ∃ D : Module.End K (FreeAlgebra K ι), ∀ (j : ι) (y : FreeAlgebra K ι),
      D (FreeAlgebra.ι K j * y) = FreeAlgebra.ι K j * D y + FreeAlgebra.ι K (s j) * y := by
  set φ := FreeAlgebra.lift K fun j =>
    (!![FreeAlgebra.ι K j, FreeAlgebra.ι K (s j); 0, FreeAlgebra.ι K j] :
      Matrix (Fin 2) (Fin 2) (FreeAlgebra K ι)) with hφ
  have h11 : ∀ y, φ y 1 0 = 0 ∧ φ y 1 1 = y := by
    intro y
    induction y using FreeAlgebra.induction with
    | grade0 r => simp [Matrix.algebraMap_matrix_apply]
    | grade1 j => simp [hφ]
    | mul a b ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    | add a b ha hb => simp [ha, hb]
  refine ⟨{ toFun := fun y => φ y 0 1, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro a b
    simp
  · intro a b
    simp
  · intro j y
    have h1 : φ (FreeAlgebra.ι K j) = !![FreeAlgebra.ι K j, FreeAlgebra.ι K (s j);
        0, FreeAlgebra.ι K j] := by rw [hφ, FreeAlgebra.lift_ι_apply]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, h1, Matrix.mul_apply, Fin.sum_univ_two]
    simp [(h11 y).2]

/-- The iterated commutators of one member `a` of a free family with the other members form a free
family. In place of the Ore extension of the written proof, `a` acts by a derivation and the other
members act by left multiplication on the free algebra of the new family. -/
theorem FreeFam.commutators {ι : Type} {A : Type*} [Ring A] [Algebra K A] {b : ι → A}
    (h : FreeFam (K := K) b) (i₀ : ι) :
    FreeFam (K := K) fun x : {i // i ≠ i₀} × ℕ => (ad (K := K) (b i₀) ^ x.2) (b x.1) := by
  classical
  set ι' := {i // i ≠ i₀} × ℕ
  set β := FreeAlgebra.lift K fun x : ι' =>
    (ad (K := K) (FreeAlgebra.ι K i₀) ^ x.2) (FreeAlgebra.ι K x.1.1) with hβ
  have h1 : (FreeAlgebra.lift K fun x : ι' => (ad (K := K) (b i₀) ^ x.2) (b x.1)) =
      (FreeAlgebra.lift K b).comp β := by
    apply FreeAlgebra.hom_ext
    funext x
    simp only [Function.comp_apply, FreeAlgebra.lift_ι_apply, AlgHom.comp_apply, hβ]
    rw [map_ad_pow]
    simp
  obtain ⟨D, hD⟩ := exists_der (K := K) fun x : ι' => ((x.1, x.2 + 1) : ι')
  set α := FreeAlgebra.lift K fun i : ι =>
    if hi : i ≠ i₀ then LinearMap.mulLeft K (FreeAlgebra.ι K (((⟨i, hi⟩, 0) : ι')))
    else D with hα
  have h2 : ∀ (x : {i // i ≠ i₀}) (k : ℕ),
      (ad (K := K) D ^ k) (LinearMap.mulLeft K (FreeAlgebra.ι K ((x, 0) : ι'))) =
        LinearMap.mulLeft K (FreeAlgebra.ι K ((x, k) : ι')) := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ad_apply]
      refine LinearMap.ext fun y => ?_
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
      simp only [LinearMap.mulLeft_apply]
      rw [hD, add_sub_cancel_left]
  have h3 : ∀ F, α (β F) = LinearMap.mulLeft K F := by
    have : α.comp β = Algebra.lmul K (FreeAlgebra K ι') := by
      apply FreeAlgebra.hom_ext
      funext x
      simp only [Function.comp_apply, AlgHom.comp_apply, hβ, FreeAlgebra.lift_ι_apply]
      rw [map_ad_pow]
      have e1 : α (FreeAlgebra.ι K i₀) = D := by simp [hα]
      have e2 : α (FreeAlgebra.ι K x.1.1) =
          LinearMap.mulLeft K (FreeAlgebra.ι K ((x.1, 0) : ι')) := by
        rw [hα, FreeAlgebra.lift_ι_apply, dite_eq_left x.1.2]
      rw [e1, e2, h2]
      rfl
    intro F
    exact congrArg (fun φ : FreeAlgebra K ι' →ₐ[K] _ => φ F) this
  have h4 : Function.Injective β := by
    intro F F' hF
    have := congrArg (fun u => α u 1) hF
    simpa [h3] using this
  rw [FreeFam, h1]
  exact h.comp h4

/-! ## 3. The elimination lemma -/

/-- The subspace `V` has a basis of homogeneous elements that is a free family. -/
def HFree {ι : Type} (γ : ι → ℕ) (V : Submodule K (FreeAlgebra K ι)) : Prop :=
  ∃ (κ : Type) (b : κ → FreeAlgebra K ι) (δ : κ → ℕ), FreeFam (K := K) b ∧
    Submodule.span K (Set.range b) = V ∧ ∀ i, b i ∈ Homog K γ (δ i)

/-- A homogeneous combination of independent homogeneous elements uses only those of its own
cost. -/
theorem homog_support {ι κ : Type} {γ : ι → ℕ} {b : κ → FreeAlgebra K ι} {δ : κ → ℕ}
    (hb : LinearIndependent K b) (hδ : ∀ i, b i ∈ Homog K γ (δ i)) {l : κ →₀ K} {c : ℕ}
    (hl : Finsupp.linearCombination K b l ∈ Homog K γ c) {i : κ} (hi : l i ≠ 0) : δ i = c := by
  classical
  set l₁ := l.filter fun i => δ i = c with hl₁
  set l₂ := l.filter fun i => ¬ δ i = c with hl₂
  have hsum : l₁ + l₂ = l := Finsupp.filter_add_filter_not l _
  have key : ∀ (l' : κ →₀ K) (w : FreeMonoid ι),
      (∀ i, l' i ≠ 0 → cf (b i) w = 0) → cf (Finsupp.linearCombination K b l') w = 0 := by
    intro l' w hw
    rw [Finsupp.linearCombination_apply, Finsupp.sum, cf, map_sum, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := hw i (Finsupp.mem_support_iff.1 hi)
    have h2 := cf_smul (l' i) (b i) w
    rw [this, mul_zero] at h2
    exact h2
  have h2 : Finsupp.linearCombination K b l₂ = 0 := by
    apply cf_ext
    intro w
    have h0 : cf (0 : FreeAlgebra K ι) w = 0 := by simp [cf]
    rw [h0]
    by_cases hw : (w.toList.map γ).sum = c
    · refine key _ _ fun i hi => ?_
      by_contra hne
      have h3 := hδ i w hne
      rw [hl₂, Finsupp.filter_apply] at hi
      by_cases h4 : δ i = c
      · simp [h4] at hi
      · exact h4 (h3.symm.trans hw)
    · have h3 : cf (Finsupp.linearCombination K b l) w = 0 := by
        by_contra hne
        exact hw (hl w hne)
      have h4 : cf (Finsupp.linearCombination K b l₁) w = 0 := by
        refine key _ _ fun i hi => ?_
        by_contra hne
        have h5 := hδ i w hne
        rw [hl₁, Finsupp.filter_apply] at hi
        by_cases h6 : δ i = c
        · exact hw (h5.trans h6)
        · simp [h6] at hi
      rw [← hsum, map_add, cf_add, h4, zero_add] at h3
      exact h3
  have h3 : l₂ = 0 := hb (by rw [h2, map_zero])
  by_contra hne
  have := DFunLike.congr_fun h3 i
  rw [hl₂, Finsupp.filter_apply] at this
  simp [hne, hi] at this

/-- The parts of Lemma 10 and Fact A of the written proof that are used later. The proof constructs
`V'` as a complement of `a` in `V` and `V''` as the span of the iterated commutators of `a` with
`V'`, including `V'` itself. The theorem does not export these two descriptions. It states that `V'`
lies in `V''`, that `V''` is free with a homogeneous basis, that `V'` contains all homogeneous
elements of `V` of a cost other than the cost `c` of `a`, that the commutator with `a` maps `V''`
into itself, and that an element of `V''` whose commutator with `a` lies in `V'` is zero. -/
theorem elimination {ι : Type} {γ : ι → ℕ} {V : Submodule K (FreeAlgebra K ι)} (hV : HFree γ V)
    {a : FreeAlgebra K ι} {c : ℕ} (ha : a ∈ V) (ha0 : a ≠ 0) (hac : a ∈ Homog K γ c) :
    ∃ V' V'' : Submodule K (FreeAlgebra K ι), V' ≤ V'' ∧ HFree γ V'' ∧
      (∀ f ∈ V, ∀ c', f ∈ Homog K γ c' → c' ≠ c → f ∈ V') ∧
      (∀ f ∈ V'', ad (K := K) a f ∈ V'') ∧
      (∀ f ∈ V'', ad (K := K) a f ∈ V' → f = 0) := by
  classical
  obtain ⟨κ, b, δ, hb, hspan, hδ⟩ := hV
  have hli := hb.linearIndependent
  have hmem : ∀ f ∈ V, ∃ l : κ →₀ K, Finsupp.linearCombination K b l = f := by
    intro f hf
    rw [← hspan, ← Finsupp.range_linearCombination] at hf
    exact hf
  obtain ⟨l, hl⟩ := hmem a ha
  obtain ⟨i₀, hi₀⟩ : ∃ i, l i ≠ 0 := by
    by_contra h
    push Not at h
    have : l = 0 := Finsupp.ext h
    rw [this, map_zero] at hl
    exact ha0 hl.symm
  have hδ₀ : δ i₀ = c := homog_support hli hδ (hl ▸ hac) hi₀
  have hb1 := hb.update l hi₀
  rw [hl] at hb1
  have hb2 := hb1.commutators i₀
  set b₂ : {i // i ≠ i₀} × ℕ → FreeAlgebra K ι :=
    fun x => (ad (K := K) a ^ x.2) (b x.1) with hb₂
  have hb₂' : (fun x : {i // i ≠ i₀} × ℕ =>
      (ad (K := K) (Function.update b i₀ a i₀) ^ x.2) (Function.update b i₀ a x.1)) = b₂ := by
    funext x
    rw [Function.update_self, Function.update_of_ne x.1.2]
  rw [hb₂'] at hb2
  have hli2 := hb2.linearIndependent
  have hsucc : ∀ x : {i // i ≠ i₀} × ℕ, ad (K := K) a (b₂ x) = b₂ (x.1, x.2 + 1) := by
    intro x
    simp only [hb₂]
    rw [pow_succ', Module.End.mul_apply]
  refine ⟨Submodule.span K (Set.range fun i : {i // i ≠ i₀} => b₂ (i, 0)),
    Submodule.span K (Set.range b₂), ?_, ⟨_, b₂, fun x => x.2 * c + δ x.1, hb2, rfl, ?_⟩,
    ?_, ?_, ?_⟩
  · refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, k⟩
    simp only [hb₂]
    induction k with
    | zero => simpa using hδ i
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      have := homog_ad hac ih
      convert this using 2
      ring
  · intro f hf c' hc' hne
    obtain ⟨l', hl'⟩ := hmem f hf
    rw [← hl', Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    have h1 : δ i = c' := homog_support hli hδ (hl' ▸ hc') (Finsupp.mem_support_iff.1 hi)
    have h2 : i ≠ i₀ := by
      rintro rfl
      exact hne (h1.symm.trans hδ₀)
    exact Submodule.subset_span ⟨⟨i, h2⟩, rfl⟩
  · intro f hf
    have : Submodule.span K (Set.range b₂) ≤
        (Submodule.span K (Set.range b₂)).comap (ad (K := K) a) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      change ad (K := K) a (b₂ x) ∈ Submodule.span K (Set.range b₂)
      rw [hsucc]
      exact Submodule.subset_span ⟨_, rfl⟩
    exact this hf
  · intro f hf hf'
    rw [← Finsupp.range_linearCombination] at hf hf'
    obtain ⟨F, rfl⟩ := hf
    obtain ⟨E, hE⟩ := hf'
    set s : {i // i ≠ i₀} × ℕ → {i // i ≠ i₀} × ℕ := fun x => (x.1, x.2 + 1)
    have hs : Function.Injective s := by
      rintro ⟨i, k⟩ ⟨i', k'⟩ h
      simp only [s, Prod.mk.injEq] at h
      exact Prod.ext h.1 (by simpa using h.2)
    set t : {i // i ≠ i₀} → {i // i ≠ i₀} × ℕ := fun i => (i, 0)
    have h1 : ad (K := K) a (Finsupp.linearCombination K b₂ F) =
        Finsupp.linearCombination K b₂ (F.mapDomain s) := by
      rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, map_finsuppSum,
        Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun x _ => ?_
      rw [map_smul, hsucc]
      rfl
    have h2 : Finsupp.linearCombination K (fun i : {i // i ≠ i₀} => b₂ (i, 0)) E =
        Finsupp.linearCombination K b₂ (E.mapDomain t) := by
      rw [Finsupp.linearCombination_mapDomain]
      rfl
    rw [h1, h2] at hE
    have h3 := hli2 hE
    have h4 : F = 0 := by
      ext x
      have h5 := DFunLike.congr_fun h3 (s x)
      rw [Finsupp.mapDomain_apply_of_injective hs, Finsupp.mapDomain_notin_range] at h5
      · exact h5.symm
      · rintro ⟨i, hi⟩
        have := congrArg Prod.snd hi
        simp [t, s] at this
    rw [h4, map_zero]

end OneSmallMatrixGroupDecidesWordCellularAutomata
