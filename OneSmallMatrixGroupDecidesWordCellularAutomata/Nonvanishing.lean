/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Elimination
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The lowest components do not vanish

Section 5 of the written proof. `ell B h ω u` are the elements `l_u` of the free algebra on the
letters `0, 1, 2, ...`, where the letter `u` costs `B + u`: the letter `u` itself for `u < 2h + 1`,
and for larger `u` a signed sum of products of two earlier ones over the indices that attain the
minimum in the cost recurrence. `ell_ne_zero` shows that they are all different from zero. The index
here is the index `u` of the written proof for both parities of `p`, so for `p = 2` there is one
additional letter `0`, which no `ell u` with `u ≥ 1` contains.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset

variable {K : Type} [Field K]

/-- The index `i` attains the minimum in the cost recurrence for `u`. -/
def Crit (B h u i : ℕ) : Prop :=
  cost B (2 * h + 1) u = cost B (2 * h + 1) (u - i) + cost B (2 * h + 1) (u - (2 * h + 1) + i)

open Classical in
/-- The element `l_u` of the written proof, with products in place of commutators. -/
noncomputable def ell (B h : ℕ) (ω : ℕ → K) (u : ℕ) : FreeAlgebra K ℕ :=
  if hu : u < 2 * h + 1 then FreeAlgebra.ι K u
  else ω u • ∑ i : Fin (2 * h), if Crit B h u (i.1 + 1) then
    (-1 : K) ^ (i.1 + 1) • (ell B h ω (u - (2 * h + 1) + (i.1 + 1)) * ell B h ω (u - (i.1 + 1)))
    else 0
termination_by u
decreasing_by
  · have := i.2
    omega
  · omega

variable {B h : ℕ} {ω : ℕ → K}

theorem ell_of_lt {u : ℕ} (hu : u < 2 * h + 1) : ell B h ω u = FreeAlgebra.ι K u := by
  rw [ell, dite_eq_left hu]

open Classical in
theorem ell_of_ge {u : ℕ} (hu : 2 * h + 1 ≤ u) :
    ell B h ω u = ω u • ∑ i ∈ Ico 1 (2 * h + 1), if Crit B h u i then
      (-1 : K) ^ i • (ell B h ω (u - (2 * h + 1) + i) * ell B h ω (u - i)) else 0 := by
  rw [ell, dite_eq_right (by omega), Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm 1 i.1]

theorem crit_symm {u i : ℕ} (hu : 2 * h + 1 ≤ u) (h2 : i ≤ 2 * h + 1) :
    Crit B h u (2 * h + 1 - i) ↔ Crit B h u i := by
  unfold Crit
  rw [show u - (2 * h + 1 - i) = u - (2 * h + 1) + i by omega,
    show u - (2 * h + 1) + (2 * h + 1 - i) = u - i by omega,
    add_comm (cost B (2 * h + 1) (u - (2 * h + 1) + i))]

open Classical in
/-- The two products for `i` and `m - i` form a commutator, since `m` is odd. -/
theorem ell_commutators {u : ℕ} (hu : 2 * h + 1 ≤ u) :
    ell B h ω u = ω u • ∑ i ∈ Ico 1 (h + 1), if Crit B h u i then
      (-1 : K) ^ i • ad (K := K) (ell B h ω (u - (2 * h + 1) + i)) (ell B h ω (u - i)) else 0 := by
  rw [ell_of_ge hu]
  congr 1
  rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ h + 1 by omega) (show h + 1 ≤ 2 * h + 1 by omega)]
  have h1 := Finset.sum_Ico_reflect (fun i => if Crit B h u i then
      (-1 : K) ^ i • (ell B h ω (u - (2 * h + 1) + i) * ell B h ω (u - i)) else 0) 1
      (show h + 1 ≤ 2 * h + 1 + 1 by omega)
  rw [show 2 * h + 1 + 1 - (h + 1) = h + 1 by omega, show 2 * h + 1 + 1 - 1 = 2 * h + 1 by omega]
    at h1
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_Ico.1 hi
  simp only [crit_symm (B := B) hu (show i ≤ 2 * h + 1 by omega)]
  split_ifs with hc
  · have hs : (-1 : K) ^ (2 * h + 1 - i) = -(-1) ^ i := by
      have h2 : (-1 : K) ^ (2 * h + 1 - i) * (-1) ^ i = -1 := by
        rw [← pow_add, show 2 * h + 1 - i + i = 2 * h + 1 by omega, pow_succ, pow_mul]
        simp
      have h3 : (-1 : K) ^ i * (-1) ^ i = 1 := by
        rw [← mul_pow]
        simp
      calc (-1 : K) ^ (2 * h + 1 - i) = (-1) ^ (2 * h + 1 - i) * ((-1) ^ i * (-1) ^ i) := by
            rw [h3, mul_one]
        _ = _ := by rw [← mul_assoc, h2]; ring
    rw [hs, ad_apply, show u - (2 * h + 1) + (2 * h + 1 - i) = u - i by omega,
      show u - (2 * h + 1 - i) = u - (2 * h + 1) + i by omega]
    module
  · simp

/-- `ell u` is homogeneous of cost `cost B (2h + 1) u`. -/
theorem ell_homog (u : ℕ) :
    ell B h ω u ∈ Homog K (fun j => B + j) (cost B (2 * h + 1) u) := by
  classical
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases lt_or_ge u (2 * h + 1) with hu | hu
    · rw [ell_of_lt hu, cost_of_lt hu]
      exact homog_ι _ u
    · rw [ell_of_ge hu]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => ?_)
      have hi' := Finset.mem_Ico.1 hi
      split_ifs with hc
      · refine Submodule.smul_mem _ _ ?_
        rw [show cost B (2 * h + 1) u = _ from hc, add_comm]
        exact homog_mul (ih _ (by omega)) (ih _ (by omega))
      · exact zero_mem _

/-- The values of `ell u` for `u ≥ e` depend only on the letters from `e` on, for `e ≤ 1`. -/
theorem ell_lift_congr {A : Type*} [Ring A] [Algebra K A] {e : ℕ} (he : e ≤ 1) {g g' : ℕ → A}
    (hg : ∀ j, e ≤ j → j < 2 * h + 1 → g j = g' j) (u : ℕ) (hu : e ≤ u) :
    FreeAlgebra.lift K g (ell B h ω u) = FreeAlgebra.lift K g' (ell B h ω u) := by
  classical
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases lt_or_ge u (2 * h + 1) with hm | hm
    · rw [ell_of_lt hm, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, hg u hu hm]
    · rw [ell_of_ge hm, map_smul, map_smul, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ico.1 hi
      split_ifs with hc
      · rw [map_smul, map_smul, map_mul, map_mul, ih _ (by omega) (by omega),
          ih _ (by omega) (by omega)]
      · simp

/-! ## The free subspaces -/

open Classical in
/-- For a free homogeneous subspace `V` and a nonzero element `a` of `V` that is homogeneous of cost
`c`, a choice of two subspaces `V'` and `V''` with the properties that `elimination` provides and
`elim_spec` lists. If `V`, `a` and `c` are not of this kind, both are the zero subspace. -/
noncomputable def elim (γ : ℕ → ℕ) (V : Submodule K (FreeAlgebra K ℕ)) (a : FreeAlgebra K ℕ)
    (c : ℕ) : Submodule K (FreeAlgebra K ℕ) × Submodule K (FreeAlgebra K ℕ) :=
  if H : HFree γ V ∧ a ∈ V ∧ a ≠ 0 ∧ a ∈ Homog K γ c then
    ((elimination H.1 H.2.1 H.2.2.1 H.2.2.2).choose,
      (elimination H.1 H.2.1 H.2.2.1 H.2.2.2).choose_spec.choose)
  else (⊥, ⊥)

theorem elim_spec {γ : ℕ → ℕ} {V : Submodule K (FreeAlgebra K ℕ)} {a : FreeAlgebra K ℕ} {c : ℕ}
    (h1 : HFree γ V) (h2 : a ∈ V) (h3 : a ≠ 0) (h4 : a ∈ Homog K γ c) :
    (elim γ V a c).1 ≤ (elim γ V a c).2 ∧ HFree γ (elim γ V a c).2 ∧
      (∀ f ∈ V, ∀ c', f ∈ Homog K γ c' → c' ≠ c → f ∈ (elim γ V a c).1) ∧
      (∀ f ∈ (elim γ V a c).2, ad (K := K) a f ∈ (elim γ V a c).2) ∧
      (∀ f ∈ (elim γ V a c).2, ad (K := K) a f ∈ (elim γ V a c).1 → f = 0) := by
  have H : HFree γ V ∧ a ∈ V ∧ a ≠ 0 ∧ a ∈ Homog K γ c := ⟨h1, h2, h3, h4⟩
  rw [elim, dite_eq_left H]
  exact (elimination H.1 H.2.1 H.2.2.1 H.2.2.2).choose_spec.choose_spec

/-- The analogues of the subspaces `V_d` of the written proof. They start at `d = 0` with the span
of all letters `0, 1, 2, ...`, a larger space than the first one there, which is spanned by the `n`
difference letters. `Vs (d + 1)` is the second subspace that `elim` chooses for `Vs d` and `ell d`.
-/
noncomputable def Vs (B h : ℕ) (ω : ℕ → K) : ℕ → Submodule K (FreeAlgebra K ℕ)
  | 0 => Submodule.span K (Set.range (FreeAlgebra.ι K))
  | d + 1 => (elim (fun j => B + j) (Vs B h ω d) (ell B h ω d) (cost B (2 * h + 1) d)).2

/-- The first subspace that `elim` chooses for `Vs d` and `ell d`. It takes the place of the
complement `V'_d` of the written proof, but the properties in `elim_spec` do not say that it is a
complement. -/
noncomputable def Vc (B h : ℕ) (ω : ℕ → K) (d : ℕ) : Submodule K (FreeAlgebra K ℕ) :=
  (elim (fun j => B + j) (Vs B h ω d) (ell B h ω d) (cost B (2 * h + 1) d)).1

theorem hfree_letters (γ : ℕ → ℕ) :
    HFree γ (Submodule.span K (Set.range (FreeAlgebra.ι K : ℕ → FreeAlgebra K ℕ))) := by
  refine ⟨ℕ, FreeAlgebra.ι K, γ, ?_, rfl, fun i => homog_ι γ i⟩
  have : FreeAlgebra.lift K (FreeAlgebra.ι K : ℕ → FreeAlgebra K ℕ) = AlgHom.id K _ := by
    apply FreeAlgebra.hom_ext
    funext x
    simp
  rw [FreeFam, this]
  exact fun _ _ hxy => hxy

/-- The nonvanishing and membership parts (i) and (ii) of the Claim in Section 5 of the written
proof, with the subspaces `Vs d` in place of `V_d`. Part (iii) is not stated. The induction uses the
properties in `elim_spec` instead. -/
theorem ell_claim (hB : 2 * h + 1 ≤ B) (hh : 1 ≤ h) (hω : ∀ u, ω u ≠ 0) (u : ℕ) :
    ell B h ω u ≠ 0 ∧ ∀ d ≤ u,
      (2 * h + 1 ≤ u → ∀ i, 1 ≤ i → i ≤ h → Crit B h u i → u - (2 * h + 1) + i < d) →
      ell B h ω u ∈ Vs B h ω d := by
  classical
  have hM : 2 ≤ 2 * h + 1 := by omega
  have hmono := cost_strictMono hM hB
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    have hfree : ∀ d ≤ u, HFree (fun j => B + j) (Vs B h ω d) := by
      intro d
      induction d with
      | zero => exact fun _ => hfree_letters _
      | succ d ihd =>
        intro hd
        have h1 := ih d (by omega)
        exact (elim_spec (ihd (by omega)) (h1.2 d le_rfl fun hm i _ hih _ => by omega) h1.1
          (ell_homog d)).2.1
    have spec : ∀ d < u, Vc B h ω d ≤ Vs B h ω (d + 1) ∧
        (∀ f ∈ Vs B h ω d, ∀ c', f ∈ Homog K (fun j => B + j) c' → c' ≠ cost B (2 * h + 1) d →
          f ∈ Vc B h ω d) ∧
        (∀ f ∈ Vs B h ω (d + 1), ad (K := K) (ell B h ω d) f ∈ Vs B h ω (d + 1)) ∧
        (∀ f ∈ Vs B h ω (d + 1), ad (K := K) (ell B h ω d) f ∈ Vc B h ω d → f = 0) := by
      intro d hd
      have h1 := ih d hd
      have h2 := elim_spec (hfree d hd.le) (h1.2 d le_rfl fun hm i _ hih _ => by omega) h1.1
        (ell_homog d)
      exact ⟨h2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
    have factA : ∀ f, f ∈ Homog K (fun j => B + j) (cost B (2 * h + 1) u) → ∀ d d', d ≤ d' →
        d' ≤ u → f ∈ Vs B h ω d → f ∈ Vs B h ω d' := by
      intro f hf d d' hdd'
      induction d', hdd' using Nat.le_induction with
      | base => exact fun _ hd => hd
      | succ d' hdd' ihd' =>
        intro hd' hfd
        have h1 := ihd' (by omega) hfd
        have h2 := spec d' (by omega)
        exact h2.1 (h2.2.1 f h1 _ hf (hmono (by omega : d' < u)).ne')
    rcases lt_or_ge u (2 * h + 1) with hu | hu
    · refine ⟨?_, fun d hd _ => ?_⟩
      · rw [ell_of_lt hu]
        exact FreeAlgebra.ι_ne_zero u
      · refine factA _ (ell_homog u) 0 d (Nat.zero_le d) hd ?_
        rw [ell_of_lt hu]
        exact Submodule.subset_span ⟨u, rfl⟩
    · -- the commutators
      have hw : ∀ i, 1 ≤ i → i ≤ h → Crit B h u i →
          ell B h ω (u - i) ∈ Vs B h ω (u - (2 * h + 1) + i + 1) := by
        intro i h1 h2 hc
        refine (ih (u - i) (by omega)).2 _ (by omega) fun hm i' h1' h2' hc' => ?_
        have := second_children hB hu h1 h2 hc hm h2' hc'
        omega
      have hb : ∀ i, 1 ≤ i → i ≤ h → Crit B h u i →
          ad (K := K) (ell B h ω (u - (2 * h + 1) + i)) (ell B h ω (u - i)) ∈
            Vs B h ω (u - (2 * h + 1) + i + 1) := fun i h1 h2 hc =>
        (spec _ (by omega)).2.2.1 _ (hw i h1 h2 hc)
      have hbh : ∀ i, 1 ≤ i → i ≤ h → Crit B h u i →
          ad (K := K) (ell B h ω (u - (2 * h + 1) + i)) (ell B h ω (u - i)) ∈
            Homog K (fun j => B + j) (cost B (2 * h + 1) u) := by
        intro i h1 h2 hc
        rw [show cost B (2 * h + 1) u = _ from hc, add_comm]
        exact homog_ad (ell_homog _) (ell_homog _)
      constructor
      · -- the largest minimizing index
        obtain ⟨i, h1, h2, hc⟩ := cost_eq (B := B) hM hu
        have hex : ∃ i, i ≤ h ∧ (1 ≤ i ∧ Crit B h u i) := by
          rcases le_or_gt i h with hi | hi
          · exact ⟨i, hi, h1, hc⟩
          · exact ⟨2 * h + 1 - i, by omega, by omega, (crit_symm hu (by omega)).2 hc⟩
        obtain ⟨i₁, hi₁, hP⟩ := hex
        set j := Nat.findGreatest (fun i => 1 ≤ i ∧ Crit B h u i) h with hj
        have hjP : 1 ≤ j ∧ Crit B h u j :=
          Nat.findGreatest_spec (P := fun i => 1 ≤ i ∧ Crit B h u i) hi₁ hP
        have hjh : j ≤ h := Nat.findGreatest_le h
        have hmax : ∀ i, 1 ≤ i → i ≤ h → Crit B h u i → i ≤ j := fun i a1 a2 a3 =>
          Nat.le_findGreatest a2 ⟨a1, a3⟩
        intro h0
        rw [ell_commutators hu, smul_eq_zero] at h0
        have h0' := h0.resolve_left (hω u)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.2 ⟨hjP.1, by omega⟩ : j ∈ Ico 1 (h + 1)),
          ite_eq_left hjP.2] at h0'
        have hrest : ∑ i ∈ (Ico 1 (h + 1)).erase j, (if Crit B h u i then (-1 : K) ^ i •
            ad (K := K) (ell B h ω (u - (2 * h + 1) + i)) (ell B h ω (u - i)) else 0) ∈
            Vc B h ω (u - (2 * h + 1) + j) := by
          refine Submodule.sum_mem _ fun i hi => ?_
          have hi1 := Finset.mem_erase.1 hi
          have hi2 := Finset.mem_Ico.1 hi1.2
          split_ifs with hc
          · have hij := hmax i hi2.1 (by omega) hc
            have hij' : i < j := lt_of_le_of_ne hij hi1.1
            refine Submodule.smul_mem _ _ ?_
            have h3 := factA _ (hbh i hi2.1 (by omega) hc) _ (u - (2 * h + 1) + j) (by omega)
              (by omega) (hb i hi2.1 (by omega) hc)
            exact (spec _ (by omega)).2.1 _ h3 _ (hbh i hi2.1 (by omega) hc)
              (hmono (by omega : u - (2 * h + 1) + j < u)).ne'
          · exact zero_mem _
        have h4 : ad (K := K) (ell B h ω (u - (2 * h + 1) + j)) (ell B h ω (u - j)) ∈
            Vc B h ω (u - (2 * h + 1) + j) := by
          have h5 := neg_mem hrest
          rw [neg_eq_of_add_eq_zero_left h0'] at h5
          have h6 := Submodule.smul_mem _ ((-1 : K) ^ j) h5
          rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h6
        exact (ih (u - j) (by omega)).1
          ((spec _ (by omega)).2.2.2 _ (hw j hjP.1 hjh hjP.2) h4)
      · intro d hd hall
        rw [ell_commutators hu]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => ?_)
        have hi' := Finset.mem_Ico.1 hi
        split_ifs with hc
        · have h3 := hall hu i hi'.1 (by omega) hc
          exact Submodule.smul_mem _ _ (factA _ (hbh i hi'.1 (by omega) hc) _ d (by omega) hd
            (hb i hi'.1 (by omega) hc))
        · exact zero_mem _

/-- Proposition 8 of the written proof. -/
theorem ell_ne_zero (hB : 2 * h + 1 ≤ B) (hh : 1 ≤ h) (hω : ∀ u, ω u ≠ 0) (u : ℕ) :
    ell B h ω u ≠ 0 := (ell_claim hB hh hω u).1

end OneSmallMatrixGroupDecidesWordCellularAutomata
