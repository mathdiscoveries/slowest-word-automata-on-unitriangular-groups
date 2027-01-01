/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.NotFull
public import Mathlib.Data.Nat.Prime.Int

/-!
# The two-site power words

The Corollary in Section 9 of the written proof: the three integers of the words `y_0^a y_1^b`, the condition for
such a word to be full, and the update rule it defines.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

theorem exponentSum_append (U V : Word) :
    exponentSum (U ++ V) = exponentSum U + exponentSum V := by
  simp [exponentSum]

theorem indexSum_append (U V : Word) : indexSum (U ++ V) = indexSum U + indexSum V := by
  simp [indexSum]

theorem pairSum_append (U V : Word) : pairSum (U ++ V) =
    pairSum U + pairSum V + (exponentSum U * indexSum V - indexSum U * exponentSum V) := by
  induction U with
  | nil => simp [pairSum, exponentSum, indexSum]
  | cons l U ih =>
    rw [List.cons_append, pairSum_cons, pairSum_cons, ih, exponentSum_append, indexSum_append,
      exponentSum_cons, indexSum_cons]
    ring

theorem replicate_sums (m : ℕ) (l : ℕ × ℤˣ) :
    exponentSum (List.replicate m l) = m * l.2 ∧
      indexSum (List.replicate m l) = m * l.2 * l.1 ∧ pairSum (List.replicate m l) = 0 := by
  induction m with
  | zero => simp [exponentSum, indexSum, pairSum]
  | succ m ih =>
    rw [List.replicate_succ, exponentSum_cons, indexSum_cons, pairSum_cons, ih.1, ih.2.1, ih.2.2]
    push_cast
    refine ⟨by ring, by ring, by ring⟩

theorem natAbs_sign (a : ℤ) : (a.natAbs : ℤ) * ((if 0 < a then 1 else -1 : ℤˣ) : ℤ) = a := by
  split_ifs with h
  · simp only [Units.val_one, mul_one]
    omega
  · simp only [Units.val_neg, Units.val_one, mul_neg, mul_one]
    omega

theorem powerWord_sums (a b : ℤ) : exponentSum (powerWord a b) = a + b ∧
    indexSum (powerWord a b) = b ∧ pairSum (powerWord a b) = a * b := by
  obtain ⟨h1, h2, h3⟩ := replicate_sums a.natAbs (0, if 0 < a then 1 else -1)
  obtain ⟨h4, h5, h6⟩ := replicate_sums b.natAbs (1, if 0 < b then 1 else -1)
  simp only [natAbs_sign, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] at h1 h2 h4 h5
  rw [powerWord, exponentSum_append, indexSum_append, pairSum_append, h1, h2, h3, h4, h5, h6]
  refine ⟨rfl, by ring, by ring⟩

theorem zpow_natAbs_sign {G : Type*} [Group G] (g : G) (a : ℤ) :
    (g ^ ((if 0 < a then 1 else -1 : ℤˣ) : ℤ)) ^ a.natAbs = g ^ a := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, natAbs_sign]

/-- The rule of the word `y_0^a y_1^b`. -/
theorem wordMap_powerWord {G : Type*} [Group G] (n : ℕ) (a b : ℤ) (x : ZMod n → G) (i : ZMod n) :
    wordMap n (powerWord a b) x i = x i ^ a * x (i + 1) ^ b := by
  simp only [wordMap, powerWord, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate, zpow_natAbs_sign, Nat.cast_zero, Nat.cast_one, add_zero]

/-- For odd `p` dividing `a + b` the word `y_0^a y_1^b` is full if and only if `p` does not divide
`a`. -/
theorem isFull_powerWord_odd {p : ℕ} [hp : Fact p.Prime] (ho : Odd p) {a b : ℤ}
    (hs : (p : ℤ) ∣ a + b) : IsFull p (powerWord a b) ↔ ¬ (p : ℤ) ∣ a := by
  obtain ⟨h1, h2, h3⟩ := powerWord_sums a b
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hab : (p : ℤ) ∣ b ↔ (p : ℤ) ∣ a := by
    constructor
    · intro h
      simpa using dvd_sub hs h
    · intro h
      simpa using dvd_sub hs h
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd ho (by decide)
  rw [IsFull, h1, h2, h3, hprime.dvd_mul, hprime.dvd_mul, hab]
  constructor
  · rintro (h | h)
    · exact fun h4 => h.2.2 (Or.inl h4)
    · exact absurd h.1 hp2
  · intro h
    exact Or.inl ⟨ho, hs, by tauto⟩

/-- For `p = 2` the word `y_0^a y_1^b` is full if and only if `a` and `b` are odd and `a + b` leaves
the remainder `2` on division by `4`. -/
theorem isFull_powerWord_two (a b : ℤ) :
    IsFull 2 (powerWord a b) ↔ Odd a ∧ Odd b ∧ (a + b) % 4 = 2 := by
  obtain ⟨h1, h2, h3⟩ := powerWord_sums a b
  rw [IsFull, h1, h2, h3]
  constructor
  · rintro (h | ⟨-, h4, h5⟩)
    · exact absurd h.1 (by decide)
    · refine ⟨?_, h5, h4⟩
      rw [Int.odd_iff] at h5 ⊢
      omega
  · rintro ⟨-, h5, h4⟩
    exact Or.inr ⟨rfl, h4, h5⟩

end OneSmallMatrixGroupDecidesWordCellularAutomata
