/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Lower
public import OneSmallMatrixGroupDecidesWordCellularAutomata.Growth
public import OneSmallMatrixGroupDecidesWordCellularAutomata.Powers

/-!
# Words that are not full

Section 6 of the written proof. Let `p` be prime, `n = p ^ k` with `k ≥ 1`, and let `p` divide
`s(W)`, with `9` dividing `s(W)` if `p = n = 3`. If `W` is not full, then all configurations over
`U_(r_0+1)(F_p)` are erased one step before the time `tau`, where `r_0 = 2` for odd `p` and
`r_0 = 3` for `p = 2`. In three of the four cases an improved cost bound leaves only the path whose letters
are all `n - 1`, and for this path the configuration consists of powers of one element. In the
fourth case, `p = 2` and `c(W)` even, a bound for the degree is enough.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem list_all_top {N : ℕ} (L : List ℕ) (h1 : ∀ a ∈ L, a ≤ N) (h2 : N * L.length ≤ L.sum) :
    L = List.replicate L.length N := by
  refine List.eq_replicate_length.2 ?_
  induction L with
  | nil => simp
  | cons a L ih =>
    have h3 : L.sum ≤ L.length * N := by
      have := List.sum_le_card_nsmul L N fun x hx => h1 x (List.mem_cons_of_mem _ hx)
      simpa using this
    have h4 := h1 a List.mem_cons_self
    rw [List.sum_cons, List.length_cons] at h2
    have h5 : N * (L.length + 1) = N * L.length + N := by ring
    have h6 := Nat.mul_comm N L.length
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · omega
    · exact ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (by omega) b hb

/-- If the cost at the site `0` is at least the cost of the path `(n - 1, ..., n - 1)` of length
`r`, and the powers of one element are erased, then all configurations are erased. -/
theorem erases_of_cost (W : Word) {r b t Bb : ℕ} (hr : 1 ≤ r) (hq : r < p ^ b)
    (hB : p ^ k ≤ Bb)
    (hcyc : ∀ g : unitriangularGroup p r, g ^ p ^ b = 1 → ∀ a : ZMod (p ^ k) → ℤ,
      (wordMap _ W)^[t] (fun i => g ^ a i) = 1)
    (hcost : ∀ (Φ : Fil p (Mat p r)) (x : ZMod (p ^ k) → unitriangularGroup p r),
      (∀ j < p ^ k, (dl p _ _ ^ j) (vl _ (inc p r) x - 1) ∈ Φ.pt _ (Bb + j)) →
      inc p r ((wordMap _ W)^[t] x 0) - 1 ∈ Φ.F (r * (Bb + (p ^ k - 1)))) :
    ErasesAt (p ^ k) W (unitriangularGroup p r) t := by
  have hpos : 0 < p ^ k := pow_pos hp.out.pos k
  haveI : NeZero (p ^ k) := ⟨hpos.ne'⟩
  refine erases_of_paths W t fun L hL1 hL2 hL3 x hx => ?_
  by_contra hne
  have hN0 : ∀ j, p ^ k ≤ j → pm p r L j = 0 := by
    intro j hj
    ext a b
    rw [pm_apply, ite_eq_right]
    · rfl
    · rintro ⟨-, h5⟩
      have := hL3 j (List.mem_of_getElem? h5)
      omega
  have h1 := hcost (pathFil p r fun i => Bb + L.getD i 0) x (by
    intro j hj i
    rw [hx, dl_pow_newton j _ hN0]
    refine Submodule.sum_mem _ fun j' _ => Submodule.smul_mem _ _ ?_
    exact (pathFil p r _).anti (by omega) (pm_mem L (fun u => Bb + u) (j' + j)))
  have h2 := (h1 0 ⟨L.length, by omega⟩ (by
    rw [Matrix.sub_apply, Matrix.one_apply_ne, sub_zero]
    · exact hne
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_zero] at this
      omega)).2
  simp only [Fin.val_zero] at h2
  rw [sum_getD L fun j => Bb + j, map_add_sum] at h2
  have h3 : L.sum ≤ L.length * (p ^ k - 1) := by
    have := List.sum_le_card_nsmul L (p ^ k - 1) fun x hx => by
      have := hL3 x hx
      omega
    simpa using this
  have hlen : L.length = r := by
    by_contra h4
    have h5 : (L.length + 1) * (Bb + (p ^ k - 1)) ≤ r * (Bb + (p ^ k - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h6 : (L.length + 1) * (Bb + (p ^ k - 1)) =
        Bb * L.length + L.length * (p ^ k - 1) + (Bb + (p ^ k - 1)) := by ring
    omega
  have hall := list_all_top (N := p ^ k - 1) L (fun a ha => by
    have := hL3 a ha
    omega) (by
      have h6 : r * (Bb + (p ^ k - 1)) = Bb * r + (p ^ k - 1) * r := by ring
      rw [hlen] at h2 ⊢
      omega)
  -- the configuration consists of powers of one element
  obtain ⟨g, hg⟩ := exists_unit (pm p r L (p ^ k - 1)) (strict_pm L _)
  have hgq : g ^ p ^ b = 1 := by
    refine inc_injective ?_
    rw [map_pow, hg, one_add_pow, map_one, add_eq_left]
    have h4 := prod_strict (p := p) (r := r) (pm p r L) (strict_pm L)
      (List.replicate (p ^ b) (p ^ k - 1)) (by rwa [List.length_replicate])
    rwa [List.map_replicate, List.prod_replicate] at h4
  have hxg : x = fun i : ZMod (p ^ k) => g ^ (if i.val = p ^ k - 1 then (1 : ℤ) else 0) := by
    funext i
    refine inc_injective ?_
    have h4 : inc p r (x i) - 1 = newton (p := p) k (pm p r L) i := by
      rw [← hx]
      rfl
    rw [sub_eq_iff_eq_add.1 h4]
    have h5 : ∀ j ≠ p ^ k - 1, pm p r L j = 0 := by
      intro j hj
      ext a b
      rw [pm_apply, ite_eq_right]
      · rfl
      · rintro ⟨-, h5⟩
        have h6 := List.mem_of_getElem? h5
        rw [hall] at h6
        exact hj (List.eq_of_mem_replicate h6)
    have h6 : newton (p := p) k (pm p r L) i =
        (i.val.choose (p ^ k - 1) : ZMod p) • pm p r L (p ^ k - 1) := by
      rw [newton, Finset.sum_eq_single (p ^ k - 1)]
      · intro j _ hj
        rw [h5 j hj, smul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    rw [h6]
    have hv := ZMod.val_lt i
    by_cases h7 : i.val = p ^ k - 1
    · rw [ite_eq_left h7, zpow_one, hg, h7, Nat.choose_self, Nat.cast_one, one_smul, add_comm]
    · rw [ite_eq_right h7, zpow_zero, map_one, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
        zero_smul, zero_add]
  refine hne ?_
  rw [hxg, hcyc g hgq]
  simp only [Pi.one_apply, map_one]
  refine Matrix.one_apply_ne fun h => ?_
  have := congrArg Fin.val h
  simp only [Fin.val_zero] at this
  omega

/-! ## 1. Costs just below `tau` -/

theorem cost_two {B M u : ℕ} (hM : 2 ≤ M) (hu : M ≤ u) (h : cost B M u < 3 * B) :
    cost B M u + M = 2 * B + 2 * u ∧ 2 * u + 2 ≤ 3 * M := by
  obtain ⟨i, hi1, hi2, hi⟩ := cost_eq (B := B) hM hu
  have h1 := cost_ge (B := B) hM (u - i)
  have h2 := cost_ge (B := B) hM (u - M + i)
  have h3 : u - i < M := by
    by_contra h4
    have := h1.2 (by omega)
    omega
  have h4 : u - M + i < M := by
    by_contra h4
    have := h2.2 (by omega)
    omega
  rw [hi, cost_of_lt h3, cost_of_lt h4]
  omega

/-- The cost for odd `n = 2h + 1` at the time `3h`. -/
theorem cost_odd {B h : ℕ} (hh : 1 ≤ h) (hB : 4 * h ≤ B) :
    2 * (B + 2 * h) ≤ cost B (2 * h + 1) (3 * h) + 1 := by
  by_cases h1 : cost B (2 * h + 1) (3 * h) < 3 * B
  · have := (cost_two (by omega) (by omega) h1).1
    omega
  · omega

/-- The cost for even `n = 2 N` at the time `7 n / 4 - 1`, and at the time `3` for `n = 2`. -/
theorem cost_even {B n t : ℕ} (hn : 2 ≤ n) (hB : 3 * n ≤ B)
    (ht : 4 * t + 4 = 7 * n ∨ (n = 2 ∧ t = 3)) : 3 * (B + (n - 1)) ≤ cost B n t := by
  obtain ⟨i, hi1, hi2, hi⟩ := cost_eq (B := B) (M := n) (u := t) hn (by omega)
  have key : ∀ v w, n ≤ v → v + w + n = 2 * t →
      3 * (B + (n - 1)) ≤ cost B n v + cost B n w := by
    intro v w hv hvw
    have h1 := cost_ge (B := B) hn v
    have h2 := cost_ge (B := B) hn w
    have h3 := h1.2 hv
    by_cases hw : n ≤ w
    · have := h2.2 hw
      omega
    · by_cases h4 : cost B n v < 3 * B
      · have h5 := cost_two hn hv h4
        rw [cost_of_lt (show w < n by omega)]
        omega
      · omega
  rw [hi]
  by_cases h1 : n ≤ t - i
  · exact key _ _ h1 (by omega)
  · rw [add_comm (cost B n (t - i))]
    exact key (t - n + i) (t - i) (by omega) (by omega)

/-! ## 2. The four cases -/

/-- Odd `p`: if `p` divides `c(W)` or `A(W)`, the bound for the cost improves by `1`. -/
theorem cost_improved (hk : 1 ≤ k) {G B : Type*} [Group G] [Finite G] [Ring B] [Algebra (ZMod p) B]
    (Φ : Fil p B) (f : G →* B) (W : Word) {a : ℕ} (ho : Odd p)
    (ha : 4 ≤ p ^ a ∨ (3 ≤ p ^ a ∧ 5 ≤ p ^ k)) (hs : ((p ^ a : ℕ) : ℤ) ∣ exponentSum W)
    (hcA : (indexSum W : ZMod p) = 0 ∨ (pairSum W : ZMod p) = 0) {h Bb : ℕ} (hh : 1 ≤ h)
    (hm : p ^ k = 2 * h + 1) (hB : 2 * h + 1 ≤ Bb) (x : ZMod (p ^ k) → G)
    (hx : ∀ j < p ^ k, (dl p _ B ^ j) (vl _ f x - 1) ∈ Φ.pt _ (Bb + j)) (i : ZMod (p ^ k)) :
    f ((wordMap _ W)^[3 * h] x i) - 1 ∈ Φ.F (cost Bb (2 * h + 1) (3 * h) + 1) := by
  have hsub : ∀ t, Sub (p ^ k + 0) (fun a => cost Bb (2 * h + 1) (t + a)) := fun t => by
    rw [add_zero, hm]
    exact sub_cost (by omega) hB t
  have hnn : ∀ (L : List ℕ) (g g' : ℕ → ℕ), (L.map g).sum ≤ (L.map fun b => g b + g' b).sum :=
    fun L g g' => List.sum_le_sum fun b _ => Nat.le_add_right _ _
  by_cases hc : (indexSum W : ZMod p) = 0
  · have key := engine (p := p) (k := k) hk Φ f x W (a := a) hs (exc := False) (fun h => h.elim)
      (fun t j => cost Bb (2 * h + 1) (t + j) + if 1 ≤ t ∧ j + 1 < p ^ k then 1 else 0)
      (by
        intro j hj
        rw [ite_eq_right (by omega), add_zero, zero_add, cost_of_lt (by omega)]
        exact hx j hj)
      (fun h => absurd hc h)
      (by
        intro t j L hj hL hadm
        refine le_trans ?_ (hnn L _ _)
        have h1 := list_adm (hsub t) hj hL (by omega) (q := p ^ a) (by omega) (by omega) hadm
        have h2 := list_adm_lt (hsub t) hj hL (by omega) (q := p ^ a) (Or.inl ha) hadm
        simp only [zero_add] at h1 h2
        rw [show t + 1 + j = t + (j + 1) by omega]
        split_ifs with h3
        · exact h2 (Or.inl h3.2)
        · exact h1) (3 * h) 0 (by omega) i
    rw [ite_eq_left (by omega), add_zero] at key
    exact key
  · have hA := hcA.resolve_left hc
    have key := engine (p := p) (k := k) hk Φ f x W (a := a) hs (exc := True) (fun _ => hA)
      (fun t j => cost Bb (2 * h + 1) (t + j) + if p ^ k ≤ t + j then 1 else 0)
      (by
        intro j hj
        rw [ite_eq_right (by omega), add_zero, zero_add, cost_of_lt (by omega)]
        exact hx j hj)
      (by
        intro _ t j _
        rw [show t + 1 + j = t + (j + 1) by omega])
      (by
        intro t j L hj hL hadm
        refine le_trans ?_ (hnn L _ _)
        have h2 := list_adm_lt (hsub t) hj hL (by omega) (q := p ^ a) (Or.inl ha) hadm
        simp only [zero_add] at h2
        rw [show t + 1 + j = t + (j + 1) by omega]
        have h3 : cost Bb (2 * h + 1) (t + (j + 1)) <
            (L.map fun b => cost Bb (2 * h + 1) (t + b)).sum := by
          refine h2 ?_
          by_cases h4 : j + 1 < p ^ k
          · exact Or.inl h4
          · right
            rintro ⟨h5, h6⟩
            rcases hadm with ⟨h7, h8⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8⟩
            · omega
            · exact h9 ⟨trivial, by omega, h5, by omega⟩
            · omega
        split_ifs
        · exact h3
        · exact h3.le) (3 * h) 0 (by omega) i
    rw [ite_eq_left (by omega), add_zero] at key
    exact key

/-- Case of odd `p`. -/
theorem erases_odd (hk : 1 ≤ k) (W : Word) (ho : Odd p) (hs : (p : ℤ) ∣ exponentSum W)
    (h9 : p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W) (hf : ¬ IsFull p W) {h : ℕ} (hh : 1 ≤ h)
    (hm : p ^ k = 2 * h + 1) : ErasesAt (p ^ k) W (unitriangularGroup p 2) (3 * h) := by
  have h2 : p ≠ 2 := by
    rintro rfl
    exact absurd ho (by decide)
  have hp2 := hp.out.two_le
  have hcA : (indexSum W : ZMod p) = 0 ∨ (pairSum W : ZMod p) = 0 := by
    rw [← mul_eq_zero, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra h3
    exact hf (Or.inl ⟨ho, hs, h3⟩)
  obtain ⟨a, ha, hs'⟩ : ∃ a : ℕ, (4 ≤ p ^ a ∨ (3 ≤ p ^ a ∧ 5 ≤ p ^ k)) ∧
      ((p ^ a : ℕ) : ℤ) ∣ exponentSum W := by
    by_cases h33 : p = 3 ∧ p ^ k = 3
    · refine ⟨2, Or.inl ?_, ?_⟩
      · rw [h33.1]; norm_num
      · rw [h33.1]
        have := h9 h33
        norm_num
        exact this
    · refine ⟨1, ?_, by simpa using hs⟩
      rw [pow_one]
      by_cases h4 : 4 ≤ p
      · exact Or.inl h4
      · right
        have h5 : p = 3 := by omega
        subst h5
        refine ⟨le_rfl, ?_⟩
        have : 3 ^ k ≠ 3 := fun h6 => h33 ⟨rfl, h6⟩
        omega
  refine erases_of_cost (b := 1) (Bb := 4 * h + 1) W (by norm_num) (by rw [pow_one]; omega)
    (by omega) (fun g hg a => ?_) fun Φ x hx => ?_
  · rw [pow_one] at hg
    exact powers_erased hg (ideal_odd p k h2 W hs (by omega)) a
  · refine Φ.anti ?_ (cost_improved hk Φ (inc p 2) W ho ha hs' hcA hh hm (by omega) x hx 0)
    have := cost_odd (B := 4 * h + 1) hh (by omega)
    rw [show p ^ k - 1 = 2 * h by omega]
    exact this

/-- The bound for the cost with even span, for `p = 2` and exponent sum divisible by `4`. -/
theorem cost_four (hk : 1 ≤ k) (hp2 : p = 2) {G B : Type*} [Group G] [Finite G] [Ring B]
    [Algebra (ZMod p) B] (Φ : Fil p B) (f : G →* B) (W : Word) (hs : (4 : ℤ) ∣ exponentSum W)
    {Bb : ℕ} (hB : p ^ k ≤ Bb) (x : ZMod (p ^ k) → G)
    (hx : ∀ j < p ^ k, (dl p _ B ^ j) (vl _ f x - 1) ∈ Φ.pt _ (Bb + j)) (t : ℕ)
    (i : ZMod (p ^ k)) :
    f ((wordMap _ W)^[t] x i) - 1 ∈ Φ.F (cost Bb (p ^ k) t) := by
  have hn := two_le_pow p hk
  have key := engine (p := p) (k := k) hk Φ f x W (a := 2) (by rw [hp2]; exact_mod_cast hs)
    (exc := False) (fun h => h.elim) (fun t j => cost Bb (p ^ k) (t + j))
    (by
      intro j hj
      rw [zero_add, cost_of_lt hj]
      exact hx j hj)
    (by
      intro _ t j _
      rw [show t + 1 + j = t + (j + 1) by omega])
    (by
      intro t j L hj hL hadm
      have h1 := list_adm (e := 0) (φ := fun a => cost Bb (p ^ k) (t + a))
        (by rw [add_zero]; exact sub_cost (by omega) hB t) hj hL (by omega) (q := p ^ 2)
        (by rw [hp2]; norm_num) (by rw [hp2]; norm_num) hadm
      simp only [zero_add] at h1
      rw [show t + 1 + j = t + (j + 1) by omega]
      exact h1) t 0 (by omega) i
  exact key

/-- Case `p = 2` and exponent sum divisible by `4`. -/
theorem erases_four (hk : 1 ≤ k) (hp2 : p = 2) (W : Word) (hs : (4 : ℤ) ∣ exponentSum W) {t : ℕ}
    (ht : 4 * t + 4 = 7 * p ^ k ∨ (p ^ k = 2 ∧ t = 3)) :
    ErasesAt (p ^ k) W (unitriangularGroup p 3) t := by
  have hn := two_le_pow p hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine erases_of_cost (b := 2) (Bb := 3 * p ^ (j + 1)) W (by norm_num) (by rw [hp2]; norm_num)
    (by omega) (fun g hg a => ?_) fun Φ x hx => ?_
  · subst hp2
    refine powers_erased (q := 4) (by simpa using hg) (ideal_four j W hs ?_) a
    have h1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [h1] at ht
    have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  · exact Φ.anti (cost_even (by omega) le_rfl ht)
      (cost_four hk hp2 Φ (inc p 3) W hs (by omega) x hx t 0)

/-- Case `p = 2` and `c(W)` even: the degree is at least `4` after `n` steps. -/
theorem erases_even (hk : 1 ≤ k) (hp2 : p = 2) (W : Word) (hs : (2 : ℤ) ∣ exponentSum W)
    (hc : (indexSum W : ZMod p) = 0) : ErasesAt (p ^ k) W (unitriangularGroup p 3) (p ^ k) := by
  have hn := two_le_pow p hk
  have hev : p ^ k % 2 = 0 := by
    rw [hp2]
    exact Nat.even_iff.1 ((Nat.even_pow' (by omega)).2 even_two)
  generalize hN : p ^ k = n at *
  set g : ℕ → ℕ := fun u => if u < n then 1 else if u < 2 * n then 2 else 4 with hg
  have hg1 : ∀ u, 1 ≤ g u := fun u => by
    simp only [hg]
    split_ifs <;> omega
  have hg2 : ∀ u, n ≤ u → 2 ≤ g u := fun u hu => by
    simp only [hg]
    split_ifs <;> omega
  have hgm : Monotone g := by
    intro u v huv
    simp only [hg]
    split_ifs <;> omega
  have hg4 : ∀ u, g u ≤ 4 := fun u => by
    simp only [hg]
    split_ifs <;> omega
  have hg3 : ∀ u < 2 * n, g u ≤ 2 := fun u hu => by
    simp only [hg]
    split_ifs <;> omega
  intro x
  funext i
  subst hN
  have key := engine (p := p) (k := k) hk (degFil p 3) (inc p 3) x W (a := 1)
    (by rw [hp2]; simpa using hs) (exc := False) (fun h => h.elim) (fun t j => g (2 * t + j))
    (by
      intro j hj i
      refine (degFil p 3).anti ?_ (dl_pow_pt _ (fun i => inc_mem_deg (x i)) j i)
      simp only [hg]
      rw [ite_eq_left (by omega)])
    (fun h => absurd hc h)
    (by
      intro t j L hj hL hadm
      have hlen : 2 ≤ L.length ∧ j ≤ L.sum ∨ ∃ b, L = [b] ∧ j + 2 ≤ b := by
        rcases hadm with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩
        · rcases Nat.lt_or_ge L.length 2 with h3 | h3
          · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (show L.length = 1 by omega)
            right
            exact ⟨b, rfl, by simpa using h2⟩
          · left; omega
        · left; omega
        · left
          rw [pow_one] at h1
          omega
      rcases hlen with ⟨h1, h2⟩ | ⟨b, rfl, h2⟩
      · obtain ⟨b₁, b₂, L', rfl⟩ : ∃ b₁ b₂ L', L = b₁ :: b₂ :: L' := by
          match L, h1 with
          | b₁ :: b₂ :: L', _ => exact ⟨b₁, b₂, L', rfl⟩
        simp only [List.map_cons, List.sum_cons]
        have h3 := hg1 (2 * t + b₁)
        have h4 := hg1 (2 * t + b₂)
        by_cases h5 : 2 * (t + 1) + j < 2 * p ^ k
        · have := hg3 _ h5
          omega
        · have := hg4 (2 * (t + 1) + j)
          have h6 := hg2 (2 * t + b₁) (by omega)
          have h7 := hg2 (2 * t + b₂) (by omega)
          omega
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact hgm (by omega)) (p ^ k) 0 (by omega) i
  refine eq_one_of_mem_deg (c := 4) (by norm_num) ?_
  have h1 : g (2 * p ^ k + 0) = 4 := by
    simp only [hg]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h1] at key
  exact key

/-- Words that are not full are erased over the small group before the time `tau`. -/
theorem early_of_not_full (hk : 1 ≤ k) (W : Word) (hs : (p : ℤ) ∣ exponentSum W)
    (h9 : p = 3 ∧ p ^ k = 3 → (9 : ℤ) ∣ exponentSum W) (hf : ¬ IsFull p W) :
    ∃ t < tau p (p ^ k) (if p = 2 then 3 else 2),
      ErasesAt (p ^ k) W (unitriangularGroup p (if p = 2 then 3 else 2)) t := by
  have hn := two_le_pow p hk
  rcases hp.out.eq_two_or_odd' with h2 | ho
  · rw [ite_eq_left h2]
    obtain ⟨t, ht, hlt, hnt⟩ : ∃ t, (4 * t + 4 = 7 * p ^ k ∨ (p ^ k = 2 ∧ t = 3)) ∧
        t < tau p (p ^ k) 3 ∧ p ^ k ≤ t := by
      by_cases hn2 : p ^ k = 2
      · exact ⟨3, Or.inr ⟨hn2, rfl⟩, by rw [tau_two hk h2 hn2]; norm_num, by omega⟩
      · obtain ⟨g, hg⟩ : ∃ g, p ^ k = 4 * g := by
          have hk2 : 2 ≤ k := by
            by_contra h3
            obtain rfl : k = 1 := by omega
            rw [pow_one] at hn2
            exact hn2 h2
          refine ⟨p ^ (k - 2), ?_⟩
          have h4 : p ^ k = p ^ 2 * p ^ (k - 2) := by
            rw [← pow_add]
            congr 1
            omega
          rw [h4, h2]
          norm_num
        have hg1 : 1 ≤ g := by omega
        exact ⟨7 * g - 1, Or.inl (by omega), by rw [tau_even hk h2 hg1 hg]; omega, by omega⟩
    refine ⟨t, hlt, ?_⟩
    have hs2 : (2 : ℤ) ∣ exponentSum W := by
      rw [h2] at hs
      exact_mod_cast hs
    by_cases h4 : (4 : ℤ) ∣ exponentSum W
    · exact erases_four hk h2 W h4 ht
    · refine erasesAt_mono (erases_even hk h2 W hs2 ?_) hnt
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, h2]
      by_contra h5
      refine hf (Or.inr ⟨h2, by omega, ?_⟩)
      rw [← Int.not_even_iff_odd, even_iff_two_dvd]
      exact_mod_cast h5
  · have h2 : p ≠ 2 := by
      rintro rfl
      exact absurd ho (by decide)
    rw [ite_eq_right h2]
    obtain ⟨h, hh⟩ := ho.pow (n := k)
    have hp2 := hp.out.two_le
    have hh1 : 1 ≤ h := by omega
    exact ⟨3 * h, by rw [tau_odd hk ho hh1 hh]; omega, erases_odd hk W ho hs h9 hf hh1 hh⟩

end OneSmallMatrixGroupDecidesWordCellularAutomata
