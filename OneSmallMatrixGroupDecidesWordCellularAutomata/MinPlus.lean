/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Min-plus lemmas

A cost function `cost B M` that refines the recurrence `D_M`: a single letter with offset `u < M`
costs `B + u`, and `cost B M u` is the least cost of two summands for `u ≥ M`. For large `B` the
order of these numbers is the lexicographic order of (degree, weight) in Section 2 of the written
proof. The lemmas on sums of costs are proved for any function with the properties in `Sub`, so that
they also apply to powers of a real number.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

/-! ## 1. Sums of values of a function on offsets -/

/-- The properties of a function `φ` on offsets that the lemmas on sums need: it is strictly
increasing and positive, `φ M ≤ φ a + φ b` whenever `a + b = M` with `a, b ≥ 1`, and
`φ (a + b + 1) ≤ φ a + φ b` whenever `a + b + 2 ≤ M`, strictly if `a + b + 2 < M`. -/
structure Sub {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] (M : ℕ) (φ : ℕ → Γ) : Prop where
  mono : StrictMono φ
  pos : 0 < φ 0
  top : ∀ a b, a + b = M → 1 ≤ a → 1 ≤ b → φ M ≤ φ a + φ b
  low : ∀ a b, a + b + 2 ≤ M → φ (a + b + 1) ≤ φ a + φ b
  low_lt : ∀ a b, a + b + 2 < M → φ (a + b + 1) < φ a + φ b

namespace Sub

variable {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  {M : ℕ} {φ : ℕ → Γ}

theorem pos' (h : Sub M φ) (a : ℕ) : 0 < φ a :=
  lt_of_lt_of_le h.pos (h.mono.monotone (Nat.zero_le a))

/-- Lemma 3(b) of the written proof. -/
theorem add_lt (h : Sub M φ) {a b : ℕ} (hab : a + b < M) : φ (a + b) < φ a + φ b := by
  rcases b with _ | b
  · simpa using lt_add_of_pos_right (φ a) (h.pos' 0)
  · calc φ (a + (b + 1)) = φ (a + b + 1) := rfl
      _ ≤ φ a + φ b := h.low a b (by omega)
      _ < φ a + φ (b + 1) := by
        have := h.mono (Nat.lt_succ_self b)
        exact add_lt_add_right this _

/-- Two summands, one of them below the top. -/
theorem pair_le (h : Sub M φ) {a b N : ℕ} (ha : a < M) (hb : b < N) (hN : N ≤ M)
    (hs : N ≤ a + b) : φ N ≤ φ a + φ b := by
  have h1 : φ (N - b) ≤ φ a := h.mono.monotone (by omega)
  refine le_trans ?_ (add_le_add_left h1 _)
  rcases lt_or_eq_of_le hN with hN' | hN'
  · have := h.add_lt (a := N - b) (b := b) (by omega)
    rw [show N - b + b = N by omega] at this
    exact this.le
  · subst hN'
    exact h.top _ _ (by omega) (by omega) (by omega)

theorem pair_lt (h : Sub M φ) {a b N : ℕ} (ha : a < M) (hb : b < N) (hN : N ≤ M)
    (hs : N ≤ a + b) (hlt : N < M ∨ M < a + b) : φ N < φ a + φ b := by
  rcases lt_or_eq_of_le hN with hN' | hN'
  · have h1 : φ (N - b) ≤ φ a := h.mono.monotone (by omega)
    refine lt_of_lt_of_le ?_ (add_le_add_left h1 _)
    have := h.add_lt (a := N - b) (b := b) (by omega)
    rwa [show N - b + b = N by omega] at this
  · subst hN'
    have h1 : φ (N - b) < φ a := h.mono (by omega)
    refine lt_of_le_of_lt ?_ (add_lt_add_left h1 _)
    exact h.top _ _ (by omega) (by omega) (by omega)

/-- Lemma 4(a) of the written proof, with the cases of strict inequality. -/
theorem sum_aux (h : Sub M φ) (L : List ℕ) :
    (∀ a ∈ L, a < M) → L ≠ [] → ∀ N ≤ M, N ≤ L.sum →
      φ N ≤ (L.map φ).sum ∧
      (2 ≤ L.length → (N < M ∨ 3 ≤ L.length ∨ M < L.sum) → φ N < (L.map φ).sum) := by
  induction L with
  | nil => intro _ h0; exact absurd rfl h0
  | cons a L ih =>
    intro hM _ N hN hs
    rcases L with _ | ⟨b, L⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero] at hs
      refine ⟨by simpa using h.mono.monotone hs, fun h2 => ?_⟩
      simp at h2
    · have hM' : ∀ x ∈ b :: L, x < M := fun x hx => hM x (List.mem_cons_of_mem _ hx)
      have ih' := ih hM' (List.cons_ne_nil _ _)
      have ha : a < M := hM a List.mem_cons_self
      set L' := b :: L with hL'
      have hlen : (a :: L').length = L'.length + 1 := rfl
      have hlen1 : 1 ≤ L'.length := by simp [hL']
      simp only [List.map_cons, List.sum_cons] at hs ⊢
      rcases le_or_gt N L'.sum with hc | hc
      · have h1 := (ih' N hN hc).1
        have : φ N < φ a + (L'.map φ).sum :=
          lt_of_le_of_lt h1 (lt_add_of_pos_left _ (h.pos' a))
        exact ⟨this.le, fun _ _ => this⟩
      · have h1 := ih' L'.sum (by omega) le_rfl
        refine ⟨(h.pair_le ha hc hN hs).trans (add_le_add_right h1.1 _), fun _ hcase => ?_⟩
        by_cases h3 : 3 ≤ (a :: L').length
        · refine lt_of_le_of_lt (h.pair_le ha hc hN hs) (add_lt_add_right ?_ _)
          exact h1.2 (by omega) (Or.inl (by omega))
        · refine lt_of_lt_of_le (h.pair_lt ha hc hN hs ?_) (add_le_add_right h1.1 _)
          rcases hcase with hh | hh | hh
          · exact Or.inl hh
          · exact absurd hh h3
          · exact Or.inr hh

theorem sum_le (h : Sub M φ) {L : List ℕ} (hM : ∀ a ∈ L, a < M) (hL : 2 ≤ L.length) {N : ℕ}
    (hN : N ≤ M) (hs : N ≤ L.sum) : φ N ≤ (L.map φ).sum :=
  (h.sum_aux L hM (by rintro rfl; simp at hL) N hN hs).1

theorem sum_lt (h : Sub M φ) {L : List ℕ} (hM : ∀ a ∈ L, a < M) (hL : 2 ≤ L.length) {N : ℕ}
    (hN : N ≤ M) (hs : N ≤ L.sum) (hc : N < M ∨ 3 ≤ L.length ∨ M < L.sum) :
    φ N < (L.map φ).sum :=
  (h.sum_aux L hM (by rintro rfl; simp at hL) N hN hs).2 hL hc

/-- One merging step in Lemma 4(b): the first two offsets are replaced by one. -/
theorem merge_first (h : Sub M φ) {a b : ℕ} {L : List ℕ} (hM : ∀ x ∈ L, x < M) (hL : L ≠ [])
    (hab : a + b + 2 ≤ M) {N : ℕ} (hN : N ≤ M) (hs : N ≤ a + b + 1 + L.sum) :
    φ N ≤ φ a + φ b + (L.map φ).sum ∧
      (N < M ∨ 2 ≤ L.length ∨ a + b + 2 < M → φ N < φ a + φ b + (L.map φ).sum) := by
  have hlen : 1 ≤ L.length := List.length_pos_iff.2 hL
  have hM' : ∀ x ∈ (a + b + 1) :: L, x < M := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact hM x hx
  have h1 := h.sum_aux ((a + b + 1) :: L) hM' (List.cons_ne_nil _ _) N hN (by simpa using hs)
  simp only [List.map_cons, List.sum_cons, List.length_cons] at h1
  refine ⟨h1.1.trans (add_le_add_left (h.low a b hab) _), fun hc => ?_⟩
  by_cases hab' : a + b + 2 < M
  · exact lt_of_le_of_lt h1.1 (add_lt_add_left (h.low_lt a b hab') _)
  · refine lt_of_lt_of_le (h1.2 (by omega) ?_) (add_le_add_left (h.low a b hab) _)
    rcases hc with hc | hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl (by omega))
    · exact absurd hc hab'

/-- Lemma 4(b) of the written proof, with cases of strict inequality. -/
theorem sum_pure (h : Sub M φ) {L : List ℕ} (hM : ∀ a ∈ L, a < M) (hL : 3 ≤ L.length) {N : ℕ}
    (hM2 : 2 ≤ M) (hN : N ≤ M) (hs : N ≤ L.sum + 1) :
    φ N ≤ (L.map φ).sum ∧
      (N < M ∨ 4 ≤ L.length ∨ 5 ≤ M → φ N < (L.map φ).sum) := by
  by_cases hs' : N ≤ L.sum
  · exact ⟨h.sum_le hM (by omega) hN hs',
      fun _ => h.sum_lt hM (by omega) hN hs' (Or.inr (Or.inl hL))⟩
  obtain ⟨a, b, c, L, rfl⟩ : ∃ a b c L', L = a :: b :: c :: L' := by
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, L⟩⟩⟩
    · simp at hL
    · simp at hL
    · simp at hL
    · exact ⟨a, b, c, L, rfl⟩
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hs hs' ⊢
  have ha : a < M := hM a (by simp)
  have hb : b < M := hM b (by simp)
  have hc : c < M := hM c (by simp)
  have hL' : ∀ x ∈ L, x < M := fun x hx => hM x (by simp [hx])
  have cons_lt : ∀ y < M, ∀ x ∈ y :: L, x < M := by
    intro y hy x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hy
    · exact hL' x hx
  have key : ∀ x y z : ℕ, z < M → x + y + z = a + b + c → x + y + 2 ≤ M →
      φ x + φ y + (φ z + (L.map φ).sum) = φ a + (φ b + (φ c + (L.map φ).sum)) →
      (5 ≤ M → L.length = 0 → N = M → x + y + 2 < M) →
      φ N ≤ φ a + (φ b + (φ c + (L.map φ).sum)) ∧
      (N < M ∨ 4 ≤ L.length + 1 + 1 + 1 ∨ 5 ≤ M →
        φ N < φ a + (φ b + (φ c + (L.map φ).sum))) := by
    intro x y z hz hxyz hxy heq hst
    have h1 := h.merge_first (a := x) (b := y) (L := z :: L) (cons_lt z hz)
      (List.cons_ne_nil _ _) hxy hN (by simp only [List.sum_cons]; omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h1
    rw [heq] at h1
    refine ⟨h1.1, fun hh => h1.2 ?_⟩
    by_cases h4 : 1 ≤ L.length
    · exact Or.inr (Or.inl (by omega))
    · by_cases h5 : N < M
      · exact Or.inl h5
      · exact Or.inr (Or.inr (hst (by omega) (by omega) (by omega)))
  by_cases c2 : 2 ≤ c
  · exact key a b c hc rfl (by omega) (by simp only [add_assoc]) (by omega)
  by_cases b2 : 2 ≤ b
  · exact key a c b hb (by omega) (by omega) (by
      rw [add_assoc, ← add_assoc (φ c), add_comm (φ c) (φ b), add_assoc]) (by omega)
  by_cases a2 : 2 ≤ a
  · exact key b c a ha (by omega) (by omega) (by
      rw [← add_assoc, add_comm (φ b + φ c) (φ a)]
      simp only [add_assoc]) (by omega)
  by_cases c1 : 1 ≤ c + L.sum
  · refine key a b c hc rfl (by omega) (by simp only [add_assoc]) fun h5 h0 hN' => ?_
    have : L = [] := List.length_eq_zero_iff.1 h0
    subst this
    simp only [List.sum_nil] at hs c1
    omega
  by_cases a1 : 1 ≤ a
  · refine key b c a ha (by omega) (by omega) (by
      rw [← add_assoc, add_comm (φ b + φ c) (φ a)]
      simp only [add_assoc]) (by omega)
  · refine key a c b hb (by omega) (by omega) (by
      rw [add_assoc, ← add_assoc (φ c), add_comm (φ c) (φ b), add_assoc]) (by omega)

end Sub

/-- Powers of a real number `ν > 1` with `ν ^ M ≤ ν ^ i + ν ^ (M - i)` for all `0 < i < M`. -/
theorem sub_pow {M : ℕ} {ν : ℝ} (hν : 1 < ν)
    (h : ∀ i j, i + j = M → 1 ≤ i → 1 ≤ j → ν ^ M ≤ ν ^ i + ν ^ j) :
    Sub M (fun a : ℕ => ν ^ a) := by
  have h0 : 0 < ν := by linarith
  have key : ∀ a b g : ℕ, a + b + 1 + g = M → 1 ≤ g →
      ν ^ g * ν ^ (a + b + 1) ≤ ν ^ (b + 1) + ν ^ g * ν ^ a := by
    intro a b g hg h1
    have := h (b + 1) (a + g) (by omega) (by omega) (by omega)
    rw [← pow_add, ← pow_add, show g + (a + b + 1) = M by omega, show g + a = a + g by omega]
    exact this
  refine ⟨pow_right_strictMono₀ hν, by simp, h, ?_, ?_⟩
  · intro a b hab
    obtain ⟨g, hg⟩ : ∃ g, a + b + 1 + g = M := ⟨M - (a + b + 1), by omega⟩
    have h1 := key a b g hg (by omega)
    have h2 : ν ^ (b + 1) ≤ ν ^ g * ν ^ b := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hν.le (by omega)
    have h3 : ν ^ g * ν ^ (a + b + 1) ≤ ν ^ g * (ν ^ a + ν ^ b) := by linarith
    exact le_of_mul_le_mul_left h3 (pow_pos h0 g)
  · intro a b hab
    obtain ⟨g, hg⟩ : ∃ g, a + b + 1 + g = M := ⟨M - (a + b + 1), by omega⟩
    have h1 := key a b g hg (by omega)
    have h2 : ν ^ (b + 1) < ν ^ g * ν ^ b := by
      rw [← pow_add]
      exact pow_lt_pow_right₀ hν (by omega)
    have h3 : ν ^ g * ν ^ (a + b + 1) < ν ^ g * (ν ^ a + ν ^ b) := by linarith
    exact lt_of_mul_lt_mul_left h3 (pow_pos h0 g).le

/-! ## 2. The cost function -/

/-- `cost B M u` is `B + u` for `u < M`, and for `u ≥ M` it is the least of the sums
`cost B M (u - i) + cost B M (u - M + i)` over `1 ≤ i < M`. -/
noncomputable def cost (B M u : ℕ) : ℕ :=
  if hu : u < M then B + u
  else sInf {v : ℕ | ∃ (i : ℕ) (hi : 1 ≤ i ∧ i < M), v = cost B M (u - i) + cost B M (u - M + i)}
termination_by u
decreasing_by
  · omega
  · omega

theorem cost_of_lt {B M u : ℕ} (h : u < M) : cost B M u = B + u := by
  rw [cost, dite_eq_left h]

/-- Inequality (2.1) of the written proof. -/
theorem cost_le {B M u i : ℕ} (hu : M ≤ u) (h1 : 1 ≤ i) (h2 : i < M) :
    cost B M u ≤ cost B M (u - i) + cost B M (u - M + i) := by
  rw [cost, dite_eq_right (by omega)]
  exact Nat.sInf_le ⟨i, ⟨h1, h2⟩, rfl⟩

theorem cost_eq {B M u : ℕ} (hM : 2 ≤ M) (hu : M ≤ u) :
    ∃ i, 1 ≤ i ∧ i < M ∧ cost B M u = cost B M (u - i) + cost B M (u - M + i) := by
  have hne : {v : ℕ | ∃ (i : ℕ) (_ : 1 ≤ i ∧ i < M),
      v = cost B M (u - i) + cost B M (u - M + i)}.Nonempty := ⟨_, 1, ⟨le_rfl, by omega⟩, rfl⟩
  obtain ⟨i, hi, h⟩ := Nat.sInf_mem hne
  refine ⟨i, hi.1, hi.2, ?_⟩
  rw [cost, dite_eq_right (by omega)]
  exact h

theorem cost_ge {B M : ℕ} (hM : 2 ≤ M) (u : ℕ) : B ≤ cost B M u ∧ (M ≤ u → 2 * B ≤ cost B M u) := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases lt_or_ge u M with hu | hu
    · rw [cost_of_lt hu]
      exact ⟨by omega, fun h => absurd h (by omega)⟩
    · obtain ⟨i, h1, h2, h⟩ := cost_eq (B := B) hM hu
      have a1 := (ih (u - i) (by omega)).1
      have a2 := (ih (u - M + i) (by omega)).1
      exact ⟨by omega, fun _ => by omega⟩

/-- Lemma 2 of the written proof. -/
theorem cost_strictMono {B M : ℕ} (hM : 2 ≤ M) (hB : M ≤ B) : StrictMono (cost B M) := by
  refine strictMono_nat_of_lt_succ fun u => ?_
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases lt_trichotomy (u + 1) M with hu | hu | hu
    · rw [cost_of_lt hu, cost_of_lt (by omega)]
      omega
    · have := (cost_ge (B := B) hM (u + 1)).2 hu.ge
      rw [cost_of_lt (show u < M by omega)]
      omega
    · obtain ⟨i, h1, h2, h⟩ := cost_eq (B := B) hM (show M ≤ u + 1 by omega)
      have a1 := ih (u - i) (by omega)
      have a2 := ih (u - M + i) (by omega)
      rw [show u - i + 1 = u + 1 - i by omega] at a1
      rw [show u - M + i + 1 = u + 1 - M + i by omega] at a2
      have := cost_le (B := B) (show M ≤ u by omega) h1 h2
      omega

theorem sub_cost {B M : ℕ} (hM : 2 ≤ M) (hB : M ≤ B) (s : ℕ) :
    Sub M (fun a => cost B M (s + a)) := by
  have hm := cost_strictMono hM hB
  have ge := fun u => (cost_ge (B := B) hM u).1
  have low : ∀ a b, a + b + 2 ≤ M →
      cost B M (s + (a + b + 1)) ≤ cost B M (s + a) + cost B M (s + b) ∧
      (a + b + 2 < M →
        cost B M (s + (a + b + 1)) < cost B M (s + a) + cost B M (s + b)) := by
    intro a b hab
    rcases lt_or_ge (s + (a + b + 1)) M with hw | hw
    · rw [cost_of_lt hw, cost_of_lt (show s + a < M by omega),
        cost_of_lt (show s + b < M by omega)]
      omega
    · have h1 := cost_le (B := B) (i := b + 1) hw (by omega) (by omega)
      rw [show s + (a + b + 1) - (b + 1) = s + a by omega] at h1
      have h2 : cost B M (s + (a + b + 1) - M + (b + 1)) ≤ cost B M (s + b) :=
        hm.monotone (by omega)
      refine ⟨by omega, fun h => ?_⟩
      have h3 : cost B M (s + (a + b + 1) - M + (b + 1)) < cost B M (s + b) := hm (by omega)
      omega
  refine ⟨fun a b h => hm (by omega), ?_, ?_, fun a b h => (low a b h).1,
    fun a b h => (low a b h.le).2 h⟩
  · have := ge (s + 0)
    show 0 < cost B M (s + 0)
    omega
  · intro a b hab ha hb
    have := cost_le (B := B) (M := M) (u := s + M) (i := a) (by omega) ha (by omega)
    rw [show s + M - a = s + b by omega, show s + M - M + a = s + a by omega] at this
    show cost B M (s + M) ≤ cost B M (s + a) + cost B M (s + b)
    omega

/-- Lemma 9 of the written proof. -/
theorem second_children {B h u i i' : ℕ} (hB : 2 * h + 1 ≤ B) (hu : 2 * h + 1 ≤ u)
    (hi1 : 1 ≤ i) (hih : i ≤ h)
    (hi : cost B (2 * h + 1) u = cost B (2 * h + 1) (u - i) + cost B (2 * h + 1) (u - (2 * h + 1) + i))
    (hu' : 2 * h + 1 ≤ u - i) (hih' : i' ≤ h)
    (hi' : cost B (2 * h + 1) (u - i) =
      cost B (2 * h + 1) (u - i - i') + cost B (2 * h + 1) (u - i - (2 * h + 1) + i')) :
    i' ≤ 2 * i := by
  by_contra hlt
  have hM : 2 ≤ 2 * h + 1 := by omega
  have hm := cost_strictMono hM hB
  set M := 2 * h + 1 with hMdef
  have h1 := cost_le (B := B) (i := i + i') hu (by omega) (by omega)
  rw [show u - (i + i') = u - i - i' by omega] at h1
  have h2 : cost B M (u - M + (i + i')) <
      cost B M (u - i - M + i') + cost B M (u - M + i) := by
    rcases lt_or_ge (u - M + (i + i')) M with hw | hw
    · rw [cost_of_lt hw]
      have a1 := (cost_ge (B := B) hM (u - i - M + i')).1
      have a2 := (cost_ge (B := B) hM (u - M + i)).1
      omega
    · have h3 := cost_le (B := B) (i := 2 * i) hw (by omega) (by omega)
      rw [show u - M + (i + i') - 2 * i = u - i - M + i' by omega] at h3
      have h4 : cost B M (u - M + (i + i') - M + 2 * i) < cost B M (u - M + i) := hm (by omega)
      omega
  omega

/-! ## 3. The recurrence of the statement -/

theorem minPlus_of_lt {m u : ℕ} (h : u < m) : minPlus m u = 1 := by
  rw [minPlus, dite_eq_left h]

theorem minPlus_isLeast {m u : ℕ} (hm : 3 ≤ m) (hu : m ≤ u) :
    IsLeast {v : ℕ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ (m - 1) / 2 ∧
      v = minPlus m (u - i) + minPlus m (u - m + i)} (minPlus m u) := by
  have hset : {v : ℕ | ∃ (i : ℕ) (_ : 1 ≤ i ∧ i ≤ (m - 1) / 2),
      v = minPlus m (u - i) + minPlus m (u - m + i)} =
      {v : ℕ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ (m - 1) / 2 ∧
        v = minPlus m (u - i) + minPlus m (u - m + i)} := by
    ext v
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, h⟩
      exact ⟨i, h1, h2, h⟩
    · rintro ⟨i, h1, h2, h⟩
      exact ⟨i, ⟨h1, h2⟩, h⟩
  have hv : minPlus m u = sInf {v : ℕ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ (m - 1) / 2 ∧
      v = minPlus m (u - i) + minPlus m (u - m + i)} := by
    rw [← hset]
    conv_lhs => rw [minPlus, dite_eq_right (by omega)]
  have hne : {v : ℕ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ (m - 1) / 2 ∧
      v = minPlus m (u - i) + minPlus m (u - m + i)}.Nonempty :=
    ⟨_, 1, le_rfl, by omega, rfl⟩
  rw [hv]
  exact ⟨Nat.sInf_mem hne, fun v hv => Nat.sInf_le hv⟩

/-- Symmetry of the recurrence under `i ↦ m - i`. -/
theorem minPlus_le {h u i : ℕ} (hu : 2 * h + 1 ≤ u) (h1 : 1 ≤ i) (h2 : i < 2 * h + 1) :
    minPlus (2 * h + 1) u ≤
      minPlus (2 * h + 1) (u - i) + minPlus (2 * h + 1) (u - (2 * h + 1) + i) := by
  have hl := (minPlus_isLeast (m := 2 * h + 1) (by omega) hu).2
  rcases le_or_gt i h with hi | hi
  · exact hl ⟨i, h1, by omega, rfl⟩
  · have := hl ⟨2 * h + 1 - i, by omega, by omega, rfl⟩
    rw [show u - (2 * h + 1 - i) = u - (2 * h + 1) + i by omega,
      show u - (2 * h + 1) + (2 * h + 1 - i) = u - i by omega] at this
    omega

theorem minPlus_eq {h u : ℕ} (hh : 1 ≤ h) (hu : 2 * h + 1 ≤ u) :
    ∃ i, 1 ≤ i ∧ i ≤ h ∧ minPlus (2 * h + 1) u =
      minPlus (2 * h + 1) (u - i) + minPlus (2 * h + 1) (u - (2 * h + 1) + i) := by
  obtain ⟨i, h1, h2, h⟩ := (minPlus_isLeast (m := 2 * h + 1) (by omega) hu).1
  exact ⟨i, h1, by omega, h⟩

/-- The recurrence is the leading part of the cost. -/
theorem cost_minPlus {B h : ℕ} (hh : 1 ≤ h) (u : ℕ) :
    B * minPlus (2 * h + 1) u ≤ cost B (2 * h + 1) u ∧
      cost B (2 * h + 1) u ≤ (B + 2 * h) * minPlus (2 * h + 1) u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases lt_or_ge u (2 * h + 1) with hu | hu
    · rw [cost_of_lt hu, minPlus_of_lt hu]
      omega
    · constructor
      · obtain ⟨i, h1, h2, h3⟩ := cost_eq (B := B) (by omega) hu
        have a1 := (ih (u - i) (by omega)).1
        have a2 := (ih (u - (2 * h + 1) + i) (by omega)).1
        have a3 := Nat.mul_le_mul_left B (minPlus_le hu h1 h2)
        rw [Nat.mul_add] at a3
        omega
      · obtain ⟨i, h1, h2, h3⟩ := minPlus_eq hh hu
        have a1 := (ih (u - i) (by omega)).2
        have a2 := (ih (u - (2 * h + 1) + i) (by omega)).2
        have a3 := cost_le (B := B) hu h1 (by omega)
        rw [h3, Nat.mul_add]
        omega

theorem minPlus_monotone {h : ℕ} (hh : 1 ≤ h) : Monotone (minPlus (2 * h + 1)) := by
  refine monotone_nat_of_le_succ fun u => ?_
  set d := minPlus (2 * h + 1) (u + 1) with hd
  set B := 2 * h * d + (2 * h + 1) with hB
  have h1 := (cost_minPlus (B := B) hh u).1
  have h2 := (cost_minPlus (B := B) hh (u + 1)).2
  have h3 := cost_strictMono (B := B) (M := 2 * h + 1) (by omega) (by omega) (Nat.lt_succ_self u)
  rw [← hd] at h2
  have h4 : B * minPlus (2 * h + 1) u < B * (d + 1) := by
    have : (B + 2 * h) * d ≤ B * (d + 1) := by nlinarith
    simp only [Nat.succ_eq_add_one] at h3
    omega
  have := Nat.lt_of_mul_lt_mul_left h4
  omega

end OneSmallMatrixGroupDecidesWordCellularAutomata
