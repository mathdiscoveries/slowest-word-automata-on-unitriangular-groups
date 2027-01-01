/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Upper
public import OneSmallMatrixGroupDecidesWordCellularAutomata.Nonvanishing

/-!
# The lowest terms of the iterates and the lower bound for full words

Section 4 of the written proof. Let `p` be prime, `n = p ^ k` with `k ≥ 1`, and let `W` be a full
word, with `9` dividing `s(W)` if `p = n = 3`. Modulo higher cost, each difference of the iterate at
time `t` is a nonzero multiple of a value of `ell`. With `ell_ne_zero` this gives, for every `t`
below `tau`, a path configuration that is not erased after `t` steps.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

/-- One statement for the difference of order `n - 1` that covers odd `p` and `p = 2`: up to terms
from lists that are not critical, it is a multiple of the alternating sum over the critical
pairs. -/
theorem step_top (hk : 1 ≤ k) {G B : Type*} [Group G] [Finite G] [Ring B] [Algebra (ZMod p) B]
    (f : G →* B) (W : Word) {a : ℕ} (ha : (4 ≤ p ^ a ∨ (3 ≤ p ^ a ∧ 5 ≤ p ^ k)) ∨ p = 2)
    (hs : (p = 2 ∧ exponentSum W % 4 = 2) ∨ (Odd p ∧ ((p ^ a : ℕ) : ℤ) ∣ exponentSum W))
    (x : ZMod (p ^ k) → G) (Φ : Fil p B) {κ : ℕ → ℕ} {c : ℕ}
    (hκ : ∀ j < p ^ k, (dl p _ B ^ j) (vl _ f x - 1) ∈ Φ.pt _ (κ j))
    (hc : ∀ L : List ℕ, (∀ b ∈ L, b < p ^ k) → (2 ≤ L.length ∧ p ^ k < L.sum + shift p ∨
      3 ≤ L.length ∧ p ^ k ≤ L.sum + shift p ∨
      p ^ a ≤ L.length ∧ p ^ k ≤ L.sum + 1 ∧ p ≠ 2) → c ≤ (L.map κ).sum) :
    (dl p _ B ^ (p ^ k - 1)) (vl _ f (wordMap _ W x) - 1) -
      (if p = 2 then 1 else (pairSum W : ZMod p)) • ∑ i ∈ Ico 1 (p ^ k + shift p),
        (-1 : ZMod p) ^ i • ((dl p _ B ^ (i - shift p)) (vl _ f x - 1) *
          (dl p _ B ^ (p ^ k + shift p - i - shift p)) (vl _ f x - 1)) ∈ Φ.pt _ c := by
  have hpos := hp.out.pos
  have hn := two_le_pow p hk
  rcases hs with ⟨rfl, hs⟩ | ⟨ho, hs⟩
  · obtain ⟨r₁, h1, r₂, h2, h3⟩ := step_top_two (k := k) f x W hs
    rw [h3, ite_eq_left rfl, one_smul, shift_two, add_assoc, add_sub_cancel_left]
    refine add_mem (Φ.T_le hκ ?_ h1) (Φ.T_le hκ ?_ h2)
    · intro L hL h4 h5
      exact hc L hL (Or.inl ⟨h4, by rw [shift_two]; omega⟩)
    · intro L hL h4 h5
      exact hc L hL (Or.inr (Or.inl ⟨h4, by rw [shift_two]; omega⟩))
  · have h2 : p ≠ 2 := by
      rintro rfl
      exact absurd ho (by decide)
    obtain ⟨r₁, h3, r₂, h4, r₃, h5, h6⟩ := step_top_odd (k := k) f x W (q := p ^ a)
      (pure_mem f x a hs)
    rw [h6, ite_eq_right h2, shift_odd ho]
    simp only [add_zero, Nat.sub_zero]
    rw [add_assoc, add_assoc, add_sub_cancel_left]
    refine add_mem (Φ.T_le hκ ?_ h3) (add_mem (Φ.T_le hκ ?_ h4) (Φ.T_le hκ ?_ h5))
    · intro L hL h7 h8
      exact hc L hL (Or.inl ⟨h7, by rw [shift_odd ho]; omega⟩)
    · intro L hL h7 h8
      exact hc L hL (Or.inr (Or.inl ⟨h7, by rw [shift_odd ho]; omega⟩))
    · intro L hL h7 h8
      exact hc L hL (Or.inr (Or.inr ⟨h7, by omega, h2⟩))

/-- Products of two congruences. -/
theorem Fil.mul_congr {n : ℕ} {B : Type*} [Ring B] [Algebra (ZMod p) B] (Φ : Fil p B) {a b : ℕ}
    {x y X Y : ZMod n → B} {α : ZMod p} (hx : x - α • X ∈ Φ.pt _ (a + 1))
    (hy : y - α • Y ∈ Φ.pt _ (b + 1)) (hx' : x ∈ Φ.pt _ a) (hY : Y ∈ Φ.pt _ b) :
    x * y - (α * α) • (X * Y) ∈ Φ.pt _ (a + b + 1) := by
  have h1 : x * y - (α * α) • (X * Y) = x * (y - α • Y) + (x - α • X) * (α • Y) := by
    rw [mul_sub, sub_mul, smul_mul_smul_comm]
    abel
  rw [h1]
  refine add_mem (fun i => ?_) (fun i => ?_)
  · exact Φ.anti (by omega) (Φ.mul (hx' i) (hy i))
  · exact Φ.anti (by omega) (Φ.mul (hx i) (Submodule.smul_mem _ α (hY i)))

/-- The values of `ell` have at least the expected cost. -/
theorem lift_ell_mem {n h e Bb : ℕ} (hm : n + e = 2 * h + 1) (he : e ≤ 1) {B : Type*} [Ring B]
    [Algebra (ZMod p) B] (Φ : Fil p B) (ω : ℕ → ZMod p) (ξ : ℕ → ZMod n → B)
    (hξ : ∀ j < n, ξ (e + j) ∈ Φ.pt _ (cost Bb (2 * h + 1) (e + j))) (u : ℕ) (hu : e ≤ u) :
    FreeAlgebra.lift (ZMod p) ξ (ell Bb h ω u) ∈ Φ.pt _ (cost Bb (2 * h + 1) u) := by
  classical
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases lt_or_ge u (2 * h + 1) with hu' | hu'
    · rw [ell_of_lt hu', FreeAlgebra.lift_ι_apply]
      have := hξ (u - e) (by omega)
      rwa [Nat.add_sub_cancel' hu] at this
    · rw [ell_of_ge hu', map_smul, map_sum]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => ?_)
      have hi' := Finset.mem_Ico.1 hi
      split_ifs with hc
      · rw [map_smul, map_mul]
        refine Submodule.smul_mem _ _ ?_
        rw [show cost Bb (2 * h + 1) u = _ from hc, add_comm]
        exact fun s => Φ.mul (ih _ (by omega) (by omega) s) (ih _ (by omega) (by omega) s)
      · rw [map_zero]
        exact zero_mem _

/-- Lemma 6 and Proposition 7 of the written proof. Here `c` is `indexSum W` and `ω` collects the constants
that the recurrence produces. -/
theorem lowest_terms (hk : 1 ≤ k) {G B : Type*} [Group G] [Finite G] [Ring B] [Algebra (ZMod p) B]
    (f : G →* B) (W : Word) {a : ℕ} (ha : (4 ≤ p ^ a ∨ (3 ≤ p ^ a ∧ 5 ≤ p ^ k)) ∨ p = 2)
    (hs : (p = 2 ∧ exponentSum W % 4 = 2) ∨ (Odd p ∧ ((p ^ a : ℕ) : ℤ) ∣ exponentSum W))
    (x : ZMod (p ^ k) → G) (Φ : Fil p B) {h Bb : ℕ} (hm : p ^ k + shift p = 2 * h + 1)
    (hB : 2 * h + 1 ≤ Bb) (hc0 : (indexSum W : ZMod p) ≠ 0) {ω : ℕ → ZMod p}
    (hω : ∀ u, ω u = (if p = 2 then 1 else (pairSum W : ZMod p)) *
      (indexSum W : ZMod p) ^ (u - (2 * h + 1)) * (indexSum W : ZMod p)⁻¹)
    (h0 : ∀ j < p ^ k, (dl p _ B ^ j) (vl _ f x - 1) ∈
      Φ.pt _ (cost Bb (2 * h + 1) (shift p + j))) (t : ℕ) :
    ∀ j < p ^ k, (dl p _ B ^ j) (vl _ f ((wordMap _ W)^[t] x) - 1) -
      (indexSum W : ZMod p) ^ t • FreeAlgebra.lift (ZMod p)
        (fun u => (dl p _ B ^ (u - shift p)) (vl _ f x - 1))
          (ell Bb h ω (t + (shift p + j))) ∈
      Φ.pt _ (cost Bb (2 * h + 1) (t + (shift p + j)) + 1) := by
  classical
  have he : shift p ≤ 1 := shift_le p
  have hn := two_le_pow p hk
  have hp2 : 2 ≤ p := hp.out.two_le
  have he2 : p ≠ 2 → shift p = 0 := fun h => by
    rcases hp.out.eq_two_or_odd' with h2 | h2
    · exact absurd h2 h
    · exact shift_odd h2
  have he3 : p = 2 → shift p = 1 := by
    rintro rfl
    rfl
  generalize shift p = e at *
  set c : ZMod p := (indexSum W : ZMod p) with hc
  set A : ZMod p := if p = 2 then 1 else (pairSum W : ZMod p) with hA
  set ξ : ℕ → ZMod (p ^ k) → B := fun u => (dl p _ B ^ (u - e)) (vl _ f x - 1) with hξ
  set P : ℕ → ZMod (p ^ k) → B := fun u => FreeAlgebra.lift (ZMod p) ξ (ell Bb h ω u) with hP
  have hPm : ∀ u, e ≤ u → P u ∈ Φ.pt _ (cost Bb (2 * h + 1) u) := by
    refine lift_ell_mem hm he Φ ω ξ fun j hj => ?_
    simp only [hξ, Nat.add_sub_cancel_left]
    exact h0 j hj
  obtain ⟨b, hb2, hb3, hbs⟩ : ∃ b, 2 ≤ p ^ b ∧ (3 ≤ p ^ b ∨ 1 ≤ e) ∧
      ((p ^ b : ℕ) : ℤ) ∣ exponentSum W := by
    rcases hs with ⟨h2, hs⟩ | ⟨ho, hs⟩
    · refine ⟨1, by rw [pow_one]; exact hp2, Or.inr (he3 h2).ge, ?_⟩
      rw [pow_one, h2]
      push_cast
      omega
    · have h2 : p ≠ 2 := by
        rintro rfl
        exact absurd ho (by decide)
      have : 3 ≤ p ^ a := by omega
      exact ⟨a, by omega, Or.inl this, hs⟩
  induction t with
  | zero =>
    intro j hj
    have h1 : e + j < 2 * h + 1 := by omega
    rw [pow_zero, one_smul, zero_add, ell_of_lt h1, FreeAlgebra.lift_ι_apply]
    simp only [hξ, Nat.add_sub_cancel_left, Function.iterate_zero, id_eq, sub_self]
    exact zero_mem _
  | succ t ih =>
    change ∀ j < p ^ k, _ - c ^ t • P (t + (e + j)) ∈ _ at ih
    change ∀ j < p ^ k, _ - c ^ (t + 1) • P (t + 1 + (e + j)) ∈ _
    set y := (wordMap _ W)^[t] x with hy
    have hz : ∀ j < p ^ k, (dl p _ B ^ j) (vl _ f y - 1) ∈
        Φ.pt _ (cost Bb (2 * h + 1) (t + (e + j))) := by
      intro j hj
      have h1 := add_mem (Φ.pt_anti (Nat.le_succ _) (ih j hj))
        (Submodule.smul_mem _ (c ^ t) (hPm (t + (e + j)) (by omega)))
      rwa [sub_add_cancel] at h1
    have hsub : Sub (p ^ k + e) (fun a => cost Bb (2 * h + 1) (t + a)) := by
      rw [hm]
      exact sub_cost (by omega) hB t
    intro j hj
    rw [Function.iterate_succ_apply', ← hy, show t + 1 + (e + j) = t + (e + (j + 1)) by omega]
    by_cases hj1 : j + 1 < p ^ k
    · obtain ⟨r₁, h1, r₂, h2, r₃, h3, h4⟩ := step_general f y W (pure_mem f y b hbs) j
      rw [h4, show c • (dl p _ B ^ (j + 1)) (vl _ f y - 1) + r₁ + r₂ + r₃ -
          c ^ (t + 1) • P (t + (e + (j + 1))) =
          c • ((dl p _ B ^ (j + 1)) (vl _ f y - 1) - c ^ t • P (t + (e + (j + 1)))) +
            (r₁ + r₂ + r₃) by
        rw [smul_sub, smul_smul, ← pow_succ']
        abel]
      refine add_mem (Submodule.smul_mem _ _ (ih (j + 1) hj1)) (add_mem (add_mem ?_ ?_) ?_)
      · exact Φ.T_le hz (fun L hL h5 h6 => list_lt_one hsub hj hL h5 h6) h1
      · exact Φ.T_le hz (fun L hL h5 h6 => (list_two hsub hj hL h5 h6).2 (Or.inl hj1)) h2
      · exact Φ.T_le hz (fun L hL h5 h6 => (list_pure hsub hj hL (by omega) (by omega) (by omega)
          h6).2 (Or.inl hj1)) h3
    · obtain rfl : j = p ^ k - 1 := by omega
      have hstep := step_top hk f W ha hs y Φ (c := cost Bb (2 * h + 1) (t + (2 * h + 1)) + 1) hz
        (by
          intro L hL hcase
          have hj2 : p ^ k - 1 + 1 = p ^ k := by omega
          have hgoal : cost Bb (2 * h + 1) (t + (2 * h + 1)) =
              cost Bb (2 * h + 1) (t + (e + (p ^ k - 1 + 1))) := by
            congr 1
            omega
          rw [hgoal]
          have hsh : shift p = e := by
            by_cases h2 : p = 2
            · rw [he3 h2, h2]; rfl
            · rw [he2 h2]
              rcases hp.out.eq_two_or_odd' with h3 | h3
              · exact absurd h3 h2
              · exact shift_odd h3
          rw [hsh] at hcase
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · exact (list_two hsub hj hL h1 (by omega)).2 (by omega)
          · by_cases h3 : 1 ≤ e
            · exact (list_pure hsub hj hL (by omega) (by omega) (by omega) (by omega)).2 (by omega)
            · exact (list_two hsub hj hL (by omega) (by omega)).2 (by omega)
          · have h4 : (4 ≤ p ^ a ∨ (3 ≤ p ^ a ∧ 5 ≤ p ^ k)) := by
              rcases ha with h4 | h4
              · exact h4
              · exact absurd h4 h3
            exact (list_pure hsub hj hL (by omega) (by omega) (by omega) (by omega)).2 (by omega))
      have hsh : shift p = e := by
        by_cases h2 : p = 2
        · rw [he3 h2, h2]; rfl
        · rw [he2 h2]
          rcases hp.out.eq_two_or_odd' with h3 | h3
          · exact absurd h3 h2
          · exact shift_odd h3
      rw [hsh, hm, ← hA] at hstep
      rw [show e + (p ^ k - 1 + 1) = 2 * h + 1 by omega]
      have hPu : c ^ (t + 1) • P (t + (2 * h + 1)) = A • ∑ i ∈ Ico 1 (2 * h + 1),
          (-1 : ZMod p) ^ i • (if Crit Bb h (t + (2 * h + 1)) i then
            (c ^ t * c ^ t) • (P (t + i) * P (t + (2 * h + 1 - i))) else 0) := by
        simp only [hP]
        rw [ell_of_ge (by omega), map_smul, map_sum, smul_smul, hω]
        rw [show c ^ (t + 1) * (A * c ^ (t + (2 * h + 1) - (2 * h + 1)) * c⁻¹) =
          A * (c ^ t * c ^ t) by
            rw [Nat.add_sub_cancel, pow_succ]
            field_simp]
        rw [← smul_smul, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Ico.1 hi
        split_ifs with hcr
        · rw [map_smul, map_mul, smul_comm, show t + (2 * h + 1) - (2 * h + 1) + i = t + i by omega,
            show t + (2 * h + 1) - i = t + (2 * h + 1 - i) by omega]
        · simp
      rw [hPu, ← sub_add_sub_cancel _ (A • ∑ i ∈ Ico 1 (2 * h + 1),
        (-1 : ZMod p) ^ i • ((dl p _ B ^ (i - e)) (vl _ f y - 1) *
          (dl p _ B ^ (2 * h + 1 - i - e)) (vl _ f y - 1)))]
      refine add_mem hstep ?_
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => ?_)
      have hi' := Finset.mem_Ico.1 hi
      rw [← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      have h1 := ih (i - e) (by omega)
      have h2 := ih (2 * h + 1 - i - e) (by omega)
      have h3 := hz (i - e) (by omega)
      have h4 := hz (2 * h + 1 - i - e) (by omega)
      rw [show e + (i - e) = i by omega] at h1 h3
      rw [show e + (2 * h + 1 - i - e) = 2 * h + 1 - i by omega] at h2 h4
      have hle := cost_le (B := Bb) (M := 2 * h + 1) (u := t + (2 * h + 1)) (i := i) (by omega)
        hi'.1 hi'.2
      rw [show t + (2 * h + 1) - (2 * h + 1) + i = t + i by omega,
        show t + (2 * h + 1) - i = t + (2 * h + 1 - i) by omega] at hle
      split_ifs with hcr
      · refine Φ.pt_anti ?_ (Φ.mul_congr h1 h2 h3 (hPm _ (by omega)))
        omega
      · have hlt : cost Bb (2 * h + 1) (t + (2 * h + 1)) <
            cost Bb (2 * h + 1) (t + (2 * h + 1 - i)) + cost Bb (2 * h + 1) (t + i) := by
          refine lt_of_le_of_ne hle fun h5 => hcr ?_
          rw [Crit, show t + (2 * h + 1) - (2 * h + 1) + i = t + i by omega,
            show t + (2 * h + 1) - i = t + (2 * h + 1 - i) by omega]
          exact h5
        rw [sub_zero]
        refine Φ.pt_anti ?_ (fun s => Φ.mul (h3 s) (h4 s))
        omega

/-- The configuration of path matrices whose difference of order `j` is the matrix of the letter
`s + j`, with all differences bounded by the costs of the letters. -/
theorem exists_path (r s : ℕ) (L : List ℕ) (Bb : ℕ) :
    ∃ x : ZMod (p ^ k) → unitriangularGroup p r,
      (∀ j < p ^ k, (dl p _ (Mat p r) ^ j) (vl _ (inc p r) x - 1) 0 = pm p r L (s + j)) ∧
      ∀ j < p ^ k, (dl p _ (Mat p r) ^ j) (vl _ (inc p r) x - 1) ∈
        (pathFil p r fun i => Bb + L.getD i 0).pt _ (Bb + (s + j)) := by
  set N : ℕ → Mat p r := fun j => if j < p ^ k then pm p r L (s + j) else 0 with hN
  have hN0 : ∀ j, p ^ k ≤ j → N j = 0 := fun j hj => ite_eq_right (not_lt.2 hj)
  have hN1 : ∀ j < p ^ k, N j = pm p r L (s + j) := fun j hj => ite_eq_left hj
  obtain ⟨x, hx⟩ := exists_cfg (p := p) (k := k) N (by
    intro j
    by_cases hj : j < p ^ k
    · rw [hN1 j hj]
      exact strict_pm L _
    · rw [hN0 j (not_lt.1 hj)]
      intro a b h
      exact absurd rfl h)
  refine ⟨x, fun j hj => ?_, fun j hj i => ?_⟩
  · rw [hx, dl_pow_newton j N hN0, newton_zero, zero_add, hN1 j hj]
  · rw [hx, dl_pow_newton j N hN0]
    refine Submodule.sum_mem _ fun j' _ => Submodule.smul_mem _ _ ?_
    change N (j' + j) ∈ _
    by_cases hj' : j' + j < p ^ k
    · rw [hN1 _ hj']
      exact (pathFil p r _).anti (by omega) (pm_mem L (fun u => Bb + u) (s + (j' + j)))
    · rw [hN0 _ (not_lt.1 hj')]
      exact zero_mem _

/-- The lower bound for full words. -/
theorem not_erases_of_full (hk : 1 ≤ k) (W : Word) (hf : IsFull p W)
    (h9 : p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W) {r t : ℕ}
    (ht : minPlus (oddSpan p (p ^ k)) (t + shift p) ≤ r) :
    ¬ ErasesAt (p ^ k) W (unitriangularGroup p r) t := by
  intro her
  obtain ⟨h, hh, hm⟩ := exists_half p hk
  have hn := two_le_pow p hk
  have he : shift p ≤ 1 := shift_le p
  -- the constants of the recurrence
  obtain ⟨a, ha, hs, hc, hA⟩ : ∃ a : ℕ, ((4 ≤ p ^ a ∨ (3 ≤ p ^ a ∧ 5 ≤ p ^ k)) ∨ p = 2) ∧
      ((p = 2 ∧ exponentSum W % 4 = 2) ∨ (Odd p ∧ ((p ^ a : ℕ) : ℤ) ∣ exponentSum W)) ∧
      (indexSum W : ZMod p) ≠ 0 ∧ (if p = 2 then 1 else (pairSum W : ZMod p)) ≠ 0 := by
    rcases hf with ⟨ho, hs, hcA⟩ | ⟨rfl, hs, hc⟩
    · have h2 : p ≠ 2 := by
        rintro rfl
        exact absurd ho (by decide)
      have hp2 := hp.out.two_le
      have h3 : (indexSum W : ZMod p) ≠ 0 ∧ (pairSum W : ZMod p) ≠ 0 := by
        rw [← mul_ne_zero_iff, ← Int.cast_mul, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hcA
      by_cases h33 : p = 3 ∧ p ^ k = 3
      · refine ⟨2, Or.inl (Or.inl ?_), Or.inr ⟨ho, ?_⟩, h3.1, by rw [ite_eq_right h2]; exact h3.2⟩
        · rw [h33.1]; norm_num
        · rw [h33.1]
          have := h9 h33
          norm_num
          exact this
      · refine ⟨1, Or.inl ?_, Or.inr ⟨ho, by simpa using hs⟩, h3.1,
          by rw [ite_eq_right h2]; exact h3.2⟩
        rw [pow_one]
        by_cases h4 : 4 ≤ p
        · exact Or.inl h4
        · right
          have h5 : p = 3 := by omega
          subst h5
          refine ⟨le_rfl, ?_⟩
          obtain ⟨c, hc⟩ := ho.pow (n := k)
          have : 3 ^ k ≠ 3 := fun h6 => h33 ⟨rfl, h6⟩
          omega
    · refine ⟨1, Or.inr rfl, Or.inl ⟨rfl, hs⟩, ?_, by rw [ite_eq_left rfl]; exact one_ne_zero⟩
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      obtain ⟨c, hc⟩ := hc
      push_cast
      omega
  set c : ZMod p := (indexSum W : ZMod p) with hcdef
  set A : ZMod p := if p = 2 then 1 else (pairSum W : ZMod p) with hAdef
  set ω : ℕ → ZMod p := fun u => A * c ^ (u - (2 * h + 1)) * c⁻¹ with hω
  have hω0 : ∀ u, ω u ≠ 0 := fun u => mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ hc))
    (inv_ne_zero hc)
  set D := minPlus (oddSpan p (p ^ k)) (t + shift p) with hD
  set Bb := (2 * h + 1) * D + (2 * h + 1) with hBb
  have hB : 2 * h + 1 ≤ Bb := by omega
  set u := t + shift p with hu
  have hne : ell Bb h ω u ≠ 0 := ell_ne_zero hB hh hω0 u
  obtain ⟨w, hw⟩ : ∃ w, cf (ell Bb h ω u) w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (cf_ext fun w => by rw [hall w]; simp [cf])
  set L := w.toList with hL
  have hcost : (L.map fun j => Bb + j).sum = cost Bb (2 * h + 1) u := ell_homog u w hw
  have hlen : L.length ≤ D := by
    have h1 := map_add_sum Bb L
    have h2 := (cost_minPlus (B := Bb) hh u).2
    have h3 : minPlus (2 * h + 1) u = D := by rw [hD, oddSpan, hm]
    rw [h3] at h2
    by_contra h4
    have h5 : Bb * (D + 1) ≤ Bb * L.length := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at h5
    rw [Nat.add_mul] at h2
    have h6 : 2 * h * D ≤ (2 * h + 1) * D := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpos : 1 ≤ L.length := by
    by_contra h4
    have h5 : L = [] := List.length_eq_zero_iff.1 (by omega)
    rw [h5] at hcost
    have := (cost_ge (B := Bb) (show 2 ≤ 2 * h + 1 by omega) u).1
    simp at hcost
    omega
  obtain ⟨x, hx0, hx1⟩ := exists_path (p := p) (k := k) r (shift p) L Bb
  have key := lowest_terms hk (inc p r) W ha hs x (pathFil p r fun i => Bb + L.getD i 0) hm hB hc
    (ω := ω) (fun u => rfl) (by
      intro j hj
      rw [cost_of_lt (by omega)]
      exact hx1 j hj) t 0 (by omega) 0
  rw [her x, Nat.add_zero (shift p), ← hu] at key
  simp only [map_one, sub_self, map_zero, zero_sub, Pi.neg_apply, Pi.smul_apply] at key
  have h1 : (FreeAlgebra.lift (ZMod p) (fun u => (dl p (p ^ k) (Mat p r) ^ (u - shift p))
      (vl _ (inc p r) x - 1)) (ell Bb h ω u)) 0 =
      FreeAlgebra.lift (ZMod p) (pm p r L) (ell Bb h ω u) := by
    have h2 := AlgHom.congr_fun (FreeAlgebra.hom_ext (R := ZMod p)
      (f := (Pi.evalAlgHom (ZMod p) (fun _ : ZMod (p ^ k) => Mat p r) 0).comp
        (FreeAlgebra.lift (ZMod p) (fun u => (dl p (p ^ k) (Mat p r) ^ (u - shift p))
          (vl _ (inc p r) x - 1))))
      (g := FreeAlgebra.lift (ZMod p) (fun u => (dl p (p ^ k) (Mat p r) ^ (u - shift p))
          (vl _ (inc p r) x - 1) 0)) (by
        funext u
        simp)) (ell Bb h ω u)
    refine Eq.trans h2 ?_
    refine ell_lift_congr he (fun j hj1 hj2 => ?_) u (by omega)
    rw [hx0 _ (by omega), Nat.add_sub_cancel' hj1]
  rw [h1] at key
  have h2 := key 0 ⟨L.length, by omega⟩ (by
    rw [Matrix.neg_apply, Matrix.smul_apply, lift_pm L (by omega)]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hc) hw))
  have h3 := h2.2
  simp only [Fin.val_zero] at h3
  rw [sum_getD L fun j => Bb + j, hcost] at h3
  omega

/-- For full words the extinction time is `tau`. -/
theorem extinctionTime_of_full (hk : 1 ≤ k) (W : Word) (hf : IsFull p W)
    (h9 : p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W) (r : ℕ) :
    extinctionTime p (p ^ k) W r = (tau p (p ^ k) r : ℕ∞) := by
  have hs : (p : ℤ) ∣ exponentSum W := by
    rcases hf with ⟨-, hs, -⟩ | ⟨rfl, hs, -⟩
    · exact hs
    · push_cast
      omega
  refine le_antisymm (extinctionTime_le (erases_unitriangular hk W hs r))
    (le_extinctionTime fun s hs' => not_erases_of_full hk W hf h9 (le_of_lt_tau hk hs'))

end OneSmallMatrixGroupDecidesWordCellularAutomata
