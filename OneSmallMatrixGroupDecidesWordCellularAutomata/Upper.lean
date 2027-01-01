/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.MinPlus
public import OneSmallMatrixGroupDecidesWordCellularAutomata.Paths

/-!
# The bound for all words

Proposition 5(a) of the written proof and its use in Part 2. Let `p` be prime, `n = p ^ k` with
`k ≥ 1`, and let `p` divide `s(W)`. Then all the differences of the iterates satisfy the bounds given by
the recurrence, so the extinction time is at most `tau`, for unitriangular matrices and for every
finite `p`-group in which only the identity `g` has `g - 1` in the power `r + 1` of the augmentation
ideal. The bounds for lists of orders are stated for any function `φ` with the property `Sub`, so
that they also serve for the growth estimates of the rate gap.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset

/-! ## 1. Bounds for the lists that can occur -/

section Lists

variable {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  {n e : ℕ} {φ : ℕ → Γ}

theorem map_add_sum (e : ℕ) (L : List ℕ) :
    (L.map fun b => e + b).sum = L.sum + e * L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

/-- Terms whose orders add up to at least `j + 2`. -/
theorem list_lt_one (h : Sub (n + e) φ) {j : ℕ} (hj : j < n) {L : List ℕ} (hL : ∀ b ∈ L, b < n)
    (h1 : 1 ≤ L.length) (h2 : j + 2 ≤ L.sum) :
    φ (e + (j + 1)) < (L.map fun b => φ (e + b)).sum := by
  rcases Nat.lt_or_ge L.length 2 with h3 | h3
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (show L.length = 1 by omega)
    simp only [List.sum_cons, List.sum_nil, add_zero] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact h.mono (by omega)
  · have h4 := map_add_sum e L
    have h5 := h.sum_lt (L := L.map fun b => e + b) (N := e + (j + 1)) (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      have := hL b hb
      omega) (by simpa using h3) (by omega) (by rw [h4]; nlinarith) (by
        rw [h4]
        by_cases hh : e + (j + 1) < n + e
        · exact Or.inl hh
        · right; right
          nlinarith)
    simpa [List.map_map, Function.comp_def] using h5

/-- Terms with at least two factors, of orders that add up to at least `j + 1`. -/
theorem list_two (h : Sub (n + e) φ) {j : ℕ} (hj : j < n) {L : List ℕ} (hL : ∀ b ∈ L, b < n)
    (h1 : 2 ≤ L.length) (h2 : j + 1 ≤ L.sum) :
    φ (e + (j + 1)) ≤ (L.map fun b => φ (e + b)).sum ∧
      (j + 1 < n ∨ 3 ≤ L.length ∨ n < L.sum ∨ 1 ≤ e →
        φ (e + (j + 1)) < (L.map fun b => φ (e + b)).sum) := by
  have h4 := map_add_sum e L
  have hM : ∀ a ∈ L.map fun b => e + b, a < n + e := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have := hL b hb
    omega
  constructor
  · have h5 := h.sum_le (N := e + (j + 1)) hM (by simpa using h1) (by omega) (by rw [h4]; nlinarith)
    simpa [List.map_map, Function.comp_def] using h5
  · intro hc
    have h5 := h.sum_lt (N := e + (j + 1)) hM (by simpa using h1) (by omega) (by rw [h4]; nlinarith)
      (by
        rw [h4, List.length_map]
        rcases hc with hc | hc | hc | hc
        · left; omega
        · right; left; exact hc
        · right; right; nlinarith
        · by_cases hh : j + 1 < n
          · left; omega
          · right; right
            nlinarith)
    simpa [List.map_map, Function.comp_def] using h5

/-- Terms that come from a pure power, whose orders add up to at least `j`. -/
theorem list_pure (h : Sub (n + e) φ) {j : ℕ} (hj : j < n) {L : List ℕ} (hL : ∀ b ∈ L, b < n)
    (h0 : 2 ≤ n + e) (h1 : 2 ≤ L.length) (he : 3 ≤ L.length ∨ 1 ≤ e) (h2 : j ≤ L.sum) :
    φ (e + (j + 1)) ≤ (L.map fun b => φ (e + b)).sum ∧
      (j + 1 < n ∨ 4 ≤ L.length ∨ (3 ≤ L.length ∧ (5 ≤ n ∨ 1 ≤ e)) →
        φ (e + (j + 1)) < (L.map fun b => φ (e + b)).sum) := by
  have h4 := map_add_sum e L
  have hM : ∀ a ∈ L.map fun b => e + b, a < n + e := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have := hL b hb
    omega
  rcases Nat.eq_zero_or_pos e with h3 | h3
  · subst h3
    have h5 := h.sum_pure (N := 0 + (j + 1)) hM (by rw [List.length_map]; omega) h0 (by omega)
      (by rw [h4]; omega)
    rw [List.map_map, List.length_map] at h5
    refine ⟨h5.1, fun hc => h5.2 ?_⟩
    omega
  · have hs : e + (j + 1) ≤ (L.map fun b => e + b).sum := by
      rw [h4]
      nlinarith
    constructor
    · have h5 := h.sum_le (N := e + (j + 1)) hM (by simpa using h1) (by omega) hs
      simpa [List.map_map, Function.comp_def] using h5
    · intro hc
      have h5 := h.sum_lt (N := e + (j + 1)) hM (by simpa using h1) (by omega) hs (by
        rw [List.length_map]
        omega)
      simpa [List.map_map, Function.comp_def] using h5

/-- The bound for every list that can occur. -/
theorem list_adm (h : Sub (n + e) φ) {j : ℕ} (hj : j < n) {L : List ℕ} (hL : ∀ b ∈ L, b < n)
    (h0 : 2 ≤ n + e) {q : ℕ} (hq : 2 ≤ q) (he : 3 ≤ q ∨ 1 ≤ e) {exc : Prop}
    (ha : Adm n q exc j L) :
    φ (e + (j + 1)) ≤ (L.map fun b => φ (e + b)).sum := by
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩
  · exact (list_lt_one h hj hL h1 h2).le
  · exact (list_two h hj hL h1 h2).1
  · exact (list_pure h hj hL h0 (by omega) (by omega) h2).1

/-- The strict bound for every list that can occur, apart from the critical pairs. -/
theorem list_adm_lt (h : Sub (n + e) φ) {j : ℕ} (hj : j < n) {L : List ℕ} (hL : ∀ b ∈ L, b < n)
    (h0 : 2 ≤ n + e) {q : ℕ} (hq : (4 ≤ q ∨ (3 ≤ q ∧ 5 ≤ n)) ∨ (2 ≤ q ∧ e = 1)) {exc : Prop}
    (ha : Adm n q exc j L)
    (hc : j + 1 < n ∨ ¬ (L.length = 2 ∧ L.sum + 2 * e = n + e)) :
    φ (e + (j + 1)) < (L.map fun b => φ (e + b)).sum := by
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩
  · exact list_lt_one h hj hL h1 h2
  · exact (list_two h hj hL h1 h2).2 (by omega)
  · by_cases h3 : 3 ≤ L.length
    · exact (list_pure h hj hL h0 (by omega) (by omega) h2).2 (by omega)
    · by_cases h4 : j + 1 < n
      · exact (list_pure h hj hL h0 (by omega) (by omega) h2).2 (Or.inl h4)
      · exact (list_two h hj hL (by omega) (by omega)).2 (by omega)

end Lists

/-! ## 2. Spans -/

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem two_le_pow (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) : p ≤ p ^ k :=
  Nat.le_self_pow (by omega) p

theorem shift_two : shift 2 = 1 := rfl

theorem shift_odd {p : ℕ} (h : Odd p) : shift p = 0 := by
  rw [shift, ite_eq_right]
  rintro rfl
  exact absurd h (by decide)

theorem shift_le (p : ℕ) : shift p ≤ 1 := by
  rw [shift]
  split_ifs <;> omega

theorem exists_half (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    ∃ h, 1 ≤ h ∧ p ^ k + shift p = 2 * h + 1 := by
  have h2 := two_le_pow p hk
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | ho
  · refine ⟨2 ^ (k - 1), Nat.one_le_two_pow, ?_⟩
    rw [shift_two, ← pow_succ', Nat.sub_add_cancel hk]
  · obtain ⟨h, hh⟩ := ho.pow (n := k)
    have : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h3 : p ≠ 2 := by
      rintro rfl
      exact absurd ho (by decide)
    exact ⟨h, by omega, by rw [shift_odd ho, hh]⟩

/-! ## 3. A coarser scale -/

/-- The filtration `Φ` with all degrees multiplied by `N`. -/
def Fil.scale {B : Type*} [Ring B] [Algebra (ZMod p) B] (Φ : Fil p B) (N : ℕ) (hN : 0 < N) :
    Fil p B where
  F c := Φ.F ((c + (N - 1)) / N)
  anti := fun _ _ h => Φ.anti (Nat.div_le_div_right (by omega))
  one := by
    rw [zero_add, Nat.div_eq_of_lt (by omega)]
    exact Φ.one
  mul := by
    intro a b x y hx hy
    refine Φ.anti ?_ (Φ.mul hx hy)
    have h1 := Nat.div_add_mod (a + (N - 1)) N
    have h2 := Nat.div_add_mod (b + (N - 1)) N
    have h3 := Nat.mod_lt (a + (N - 1)) hN
    have h4 := Nat.mod_lt (b + (N - 1)) hN
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hN, Nat.succ_mul, Nat.add_mul]
    have h5 := Nat.mul_comm N ((a + (N - 1)) / N)
    have h6 := Nat.mul_comm N ((b + (N - 1)) / N)
    omega

theorem Fil.mem_scale {B : Type*} [Ring B] [Algebra (ZMod p) B] {Φ : Fil p B} {N : ℕ}
    {hN : 0 < N} {c d : ℕ} {x : B} (hx : x ∈ (Φ.scale N hN).F c) (hd : N * d < c + N) :
    x ∈ Φ.F d := by
  refine Φ.anti ?_ hx
  rw [Nat.le_div_iff_mul_le hN, Nat.mul_comm]
  omega

theorem Fil.scale_mem {B : Type*} [Ring B] [Algebra (ZMod p) B] {Φ : Fil p B} {N : ℕ}
    {hN : 0 < N} {c : ℕ} {x : B} (hx : x ∈ Φ.F 1) (hc : c ≤ N) : x ∈ (Φ.scale N hN).F c := by
  refine Φ.anti ?_ hx
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hN]
  omega

/-- Differences of a configuration with entries in a subspace have entries in this subspace. -/
theorem dl_pow_pt {n : ℕ} {B : Type*} [Ring B] [Algebra (ZMod p) B] (V : Submodule (ZMod p) B)
    {z : ZMod n → B} (hz : ∀ i, z i ∈ V) (j : ℕ) (i : ZMod n) : (dl p n B ^ j) z i ∈ V := by
  induction j generalizing i with
  | zero => exact hz i
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact sub_mem (ih _) (ih _)

/-! ## 4. The bound -/

/-- Proposition 5(a) for `j = 0`, in a filtered algebra. If the entries of a configuration are congruent to `1`
modulo degree `1`, then after `t` steps they are congruent to `1` modulo degree `D_m(t + e)`. -/
theorem universal_mem (hk : 1 ≤ k) {G B : Type*} [Group G] [Finite G] [Ring B] [Algebra (ZMod p) B]
    (Φ : Fil p B) (f : G →* B) (x : ZMod (p ^ k) → G) (hx : ∀ i, f (x i) - 1 ∈ Φ.F 1) (W : Word)
    (hs : (p : ℤ) ∣ exponentSum W) (t : ℕ) (i : ZMod (p ^ k)) :
    f ((wordMap _ W)^[t] x i) - 1 ∈ Φ.F (minPlus (oddSpan p (p ^ k)) (t + shift p)) := by
  obtain ⟨h, hh, hm⟩ := exists_half p hk
  have hp2 : 2 ≤ p := hp.out.two_le
  have hn := two_le_pow p hk
  set D := minPlus (oddSpan p (p ^ k)) (t + shift p) with hD
  set e := shift p with he
  have he1 : e ≤ 1 := shift_le p
  set M := p ^ k + e with hM
  set Bb := M * D + M with hBb
  have hMB : M ≤ Bb := by omega
  have hN : 0 < Bb + M := by omega
  have key := engine (p := p) (k := k) hk (Φ.scale (Bb + M) hN) f x W (a := 1)
    (by simpa using hs) (exc := False) (fun h => h.elim) (fun t j => cost Bb M (t + (e + j)))
    (by
      intro j hj i
      rw [cost_of_lt (by omega)]
      refine Fil.scale_mem ?_ (by omega)
      exact dl_pow_pt _ hx j i)
    (by
      intro _ t j _
      rw [show t + 1 + (e + j) = t + (e + (j + 1)) by omega])
    (by
      intro t j L hj hL ha
      have h1 := list_adm (e := e) (sub_cost (by omega) hMB t) hj hL (by omega)
        (by rw [pow_one]; exact hp2) (by
          rw [pow_one]
          rcases hp.out.eq_two_or_odd' with h2 | ho
          · right
            rw [he, h2, shift_two]
          · left
            obtain ⟨c, hc⟩ := ho
            omega) ha
      rw [show t + 1 + (e + j) = t + (e + (j + 1)) by omega]
      exact h1) t 0 (by omega)
  have h1 : f ((wordMap _ W)^[t] x i) - 1 ∈ (Φ.scale (Bb + M) hN).F (cost Bb M (t + (e + 0))) :=
    key i
  refine Fil.mem_scale h1 ?_
  have h2 := (cost_minPlus (B := Bb) hh (t + e)).1
  rw [← hm] at h2
  have h3 : minPlus M (t + e) = D := rfl
  rw [h3] at h2
  rw [add_zero, Nat.add_mul]
  omega

/-- The set that defines `tau` is nonempty. -/
theorem minPlus_unbounded {h : ℕ} (hh : 1 ≤ h) (r : ℕ) : r < minPlus (2 * h + 1) (r * (2 * h + 1)) := by
  induction r with
  | zero =>
    rw [zero_mul, minPlus_of_lt (by omega)]
    exact one_pos
  | succ r ih =>
    have h1 : 2 * h + 1 ≤ (r + 1) * (2 * h + 1) := by nlinarith
    obtain ⟨i, hi1, hi2, hi3⟩ := minPlus_eq hh h1
    rw [hi3]
    have h2 : (r + 1) * (2 * h + 1) = r * (2 * h + 1) + (2 * h + 1) := by ring
    have h3 := minPlus_monotone hh (show r * (2 * h + 1) ≤ (r + 1) * (2 * h + 1) - i by omega)
    have h4 := minPlus_monotone hh (Nat.zero_le ((r + 1) * (2 * h + 1) - (2 * h + 1) + i))
    rw [minPlus_of_lt (show 0 < 2 * h + 1 by omega)] at h4
    omega

theorem tau_isLeast (hk : 1 ≤ k) (r : ℕ) :
    IsLeast {t : ℕ | r < minPlus (oddSpan p (p ^ k)) (t + shift p)} (tau p (p ^ k) r) := by
  obtain ⟨h, hh, hm⟩ := exists_half p hk
  have hne : {t : ℕ | r < minPlus (oddSpan p (p ^ k)) (t + shift p)}.Nonempty := by
    refine ⟨r * (2 * h + 1), ?_⟩
    rw [Set.mem_setOf_eq, oddSpan, hm]
    exact (minPlus_unbounded hh r).trans_le (minPlus_monotone hh (by omega))
  exact ⟨Nat.sInf_mem hne, fun t ht => Nat.sInf_le ht⟩

theorem lt_of_tau_le (hk : 1 ≤ k) {r t : ℕ} (ht : tau p (p ^ k) r ≤ t) :
    r < minPlus (oddSpan p (p ^ k)) (t + shift p) := by
  obtain ⟨h, hh, hm⟩ := exists_half p hk
  have h1 := (tau_isLeast (p := p) hk r).1
  rw [Set.mem_setOf_eq] at h1
  refine h1.trans_le ?_
  rw [oddSpan, hm]
  exact minPlus_monotone hh (by omega)

theorem le_of_lt_tau (hk : 1 ≤ k) {r t : ℕ} (ht : t < tau p (p ^ k) r) :
    minPlus (oddSpan p (p ^ k)) (t + shift p) ≤ r := by
  by_contra h
  exact absurd ((tau_isLeast (p := p) hk r).2 (not_le.1 h)) (not_le.2 ht)

/-- The powers of a two-sided ideal as a filtration, with the whole algebra in degree `0`. -/
def idealFil {B : Type*} [Ring B] [Algebra (ZMod p) B] (I : Submodule (ZMod p) B)
    (hl : ∀ a x : B, x ∈ I → a * x ∈ I) (hr : ∀ a x : B, x ∈ I → x * a ∈ I) : Fil p B where
  F c := if c = 0 then ⊤ else I ^ c
  anti := by
    refine antitone_nat_of_succ_le fun c => ?_
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · rw [ite_eq_right hc.ne', ite_eq_right (Nat.succ_ne_zero c)]
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      rw [pow_succ I (d + 1), pow_succ I d, mul_assoc]
      refine mul_le_mul' le_rfl ?_
      exact Submodule.mul_le.2 fun a _ b hb => hl a b hb
  one := by simp
  mul := by
    have hl' : ∀ (c : ℕ) (a x : B), x ∈ I ^ (c + 1) → a * x ∈ I ^ (c + 1) := by
      intro c a x hx
      rw [pow_succ'] at hx ⊢
      refine Submodule.mul_induction_on hx (fun m hm n hn => ?_) fun x y hx hy => ?_
      · rw [← mul_assoc]
        exact Submodule.mul_mem_mul (hl a m hm) hn
      · rw [mul_add]
        exact add_mem hx hy
    have hr' : ∀ (c : ℕ) (a x : B), x ∈ I ^ (c + 1) → x * a ∈ I ^ (c + 1) := by
      intro c a x hx
      rw [pow_succ] at hx ⊢
      refine Submodule.mul_induction_on hx (fun m hm n hn => ?_) fun x y hx hy => ?_
      · rw [mul_assoc]
        exact Submodule.mul_mem_mul hm (hr a n hn)
      · rw [add_mul]
        exact add_mem hx hy
    intro a b x y hx hy
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
        rw [ite_eq_right (Nat.succ_ne_zero d)] at hy
        rw [zero_add, ite_eq_right (Nat.succ_ne_zero d)]
        exact hl' d x y hy
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · obtain ⟨d, rfl⟩ : ∃ d, a = d + 1 := ⟨a - 1, by omega⟩
        rw [ite_eq_right (Nat.succ_ne_zero d)] at hx
        rw [add_zero, ite_eq_right (Nat.succ_ne_zero d)]
        exact hr' d y x hx
      · rw [ite_eq_right ha.ne'] at hx
        rw [ite_eq_right hb.ne'] at hy
        rw [ite_eq_right (by omega), pow_add]
        exact Submodule.mul_mem_mul hx hy

/-- The bound for finite `p`-groups, in the general form of Part 2. -/
theorem erases_of_tau.{u} (hk : 1 ≤ k) (W : Word) (hs : (p : ℤ) ∣ exponentSum W) (G : Type u)
    [Group G] [Finite G] (r : ℕ)
    (hI : ∀ g : G, MonoidAlgebra.of (ZMod p) G g - 1 ∈ augmentationIdeal p G ^ (r + 1) → g = 1)
    (t : ℕ) (ht : tau p (p ^ k) r ≤ t) : ErasesAt (p ^ k) W G t := by
  intro x
  funext i
  have hmem : ∀ a : MonoidAlgebra (ZMod p) G,
      a ∈ augmentationIdeal p G ↔ MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 a = 0 := fun a => Iff.rfl
  set Φ := idealFil (p := p) (augmentationIdeal p G)
    (fun a x hx => by rw [hmem] at hx ⊢; rw [map_mul, hx, mul_zero])
    (fun a x hx => by rw [hmem] at hx ⊢; rw [map_mul, hx, zero_mul]) with hΦ
  have h1 := universal_mem hk Φ (MonoidAlgebra.of (ZMod p) G) x (fun i => by
    change _ ∈ if 1 = 0 then ⊤ else augmentationIdeal p G ^ 1
    rw [ite_eq_right one_ne_zero, pow_one, hmem]
    simp) W hs t i
  have h2 := Φ.anti (show r + 1 ≤ _ from lt_of_tau_le hk ht) h1
  change _ ∈ if r + 1 = 0 then ⊤ else augmentationIdeal p G ^ (r + 1) at h2
  rw [ite_eq_right (Nat.succ_ne_zero r)] at h2
  exact hI _ h2

/-- The filtration by the distance from the diagonal. -/
abbrev degFil (p r : ℕ) [Fact p.Prime] : Fil p (Mat p r) := pathFil p r fun _ => 1

theorem inc_mem_deg {r : ℕ} (g : unitriangularGroup p r) : inc p r g - 1 ∈ (degFil p r).F 1 := by
  intro i j h
  have h1 := strict_inc g i j h
  refine ⟨h1.le, ?_⟩
  have := Fin.lt_def.1 h1
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

theorem eq_one_of_mem_deg {r c : ℕ} {g : unitriangularGroup p r} (hc : r < c)
    (h : inc p r g - 1 ∈ (degFil p r).F c) : g = 1 := by
  refine inc_injective ?_
  rw [map_one, ← sub_eq_zero]
  ext i j
  by_contra h1
  have h2 := (h i j h1).2
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h2
  omega

/-- The bound for unitriangular matrices. -/
theorem erases_unitriangular (hk : 1 ≤ k) (W : Word) (hs : (p : ℤ) ∣ exponentSum W) (r : ℕ) :
    ErasesAt (p ^ k) W (unitriangularGroup p r) (tau p (p ^ k) r) := by
  intro x
  funext i
  exact eq_one_of_mem_deg (lt_of_tau_le hk le_rfl)
    (universal_mem hk (degFil p r) (inc p r) x (fun i => inc_mem_deg _) W hs _ i)

end OneSmallMatrixGroupDecidesWordCellularAutomata
