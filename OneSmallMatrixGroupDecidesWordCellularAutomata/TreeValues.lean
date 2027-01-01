/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OneSmallMatrixGroupDecidesWordCellularAutomata.Trees
public import OneSmallMatrixGroupDecidesWordCellularAutomata.Upper

/-!
# Values of truncated polynomials at matrices

The truncated product computes the product of values up to a high power of the ideal of strictly
upper triangular matrices. So the computation in `Trees` settles the first example for all
configurations over `U_6(F_3)`.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

open Finset

variable {r : ℕ}

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The value of a truncated polynomial at three matrices. -/
def Tree.ev (N : Fin 3 → Mat 3 r) : {d : ℕ} → Tree d → Mat 3 r
  | _, .leaf a => (a : ZMod 3) • (1 : Mat 3 r)
  | _, .node a x y z => (a : ZMod 3) • (1 : Mat 3 r) + N 0 * x.ev N + N 1 * y.ev N + N 2 * z.ev N

variable {N : Fin 3 → Mat 3 r}

theorem cast_mod (a : ℕ) : ((a % 3 : ℕ) : ZMod 3) = a := by simp

theorem Tree.ev_add {d : ℕ} (x y : Tree d) : (x.add y).ev N = x.ev N + y.ev N := by
  induction x with
  | leaf a =>
    cases y
    simp only [Tree.add, Tree.ev, cast_mod, Nat.cast_add, add_smul]
  | node a x y z h1 h2 h3 =>
    cases ‹Tree (_ + 1)›
    simp only [Tree.add, Tree.ev, cast_mod, Nat.cast_add, add_smul, h1, h2, h3, mul_add]
    abel

theorem Tree.ev_smul {d : ℕ} (c : ℕ) (x : Tree d) : (x.smul c).ev N = (c : ZMod 3) • x.ev N := by
  induction x with
  | leaf a => simp only [Tree.smul, Tree.ev, cast_mod, Nat.cast_mul, mul_smul]
  | node a x y z h1 h2 h3 =>
    simp only [Tree.smul, Tree.ev, cast_mod, Nat.cast_mul, mul_smul, h1, h2, h3, smul_add,
      mul_smul_comm]

theorem Tree.ev_const (a d : ℕ) : (Tree.const a d).ev N = (a : ZMod 3) • (1 : Mat 3 r) := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp only [Tree.const, Tree.ev, ih, Nat.cast_zero, zero_smul, mul_zero, add_zero]

theorem Tree.ev_isZero {d : ℕ} (x : Tree d) (h : x.isZero = true) : x.ev N = 0 := by
  have h0 : ∀ a : ℕ, (a % 3 == 0) = true → (a : ZMod 3) = 0 := fun a ha => by
    rw [← cast_mod, beq_iff_eq.1 ha, Nat.cast_zero]
  induction x with
  | leaf a =>
    simp only [Tree.isZero] at h
    rw [Tree.ev, h0 a h, zero_smul]
  | node a x y z h1 h2 h3 =>
    simp only [Tree.isZero, Bool.and_eq_true] at h
    rw [Tree.ev, h0 a h.1.1.1, h1 h.1.1.2, h2 h.1.2, h3 h.2]
    simp

theorem Tree.ev_isOne {d : ℕ} (x : Tree d) (h : x.isOne = true) : x.ev N = 1 := by
  have h0 : ∀ a : ℕ, (a % 3 == 1) = true → (a : ZMod 3) = 1 := fun a ha => by
    rw [← cast_mod, beq_iff_eq.1 ha, Nat.cast_one]
  cases x with
  | leaf a =>
    simp only [Tree.isOne] at h
    rw [Tree.ev, h0 a h, one_smul]
  | node a x y z =>
    simp only [Tree.isOne, Bool.and_eq_true] at h
    rw [Tree.ev, h0 a h.1.1.1, Tree.ev_isZero x h.1.1.2, Tree.ev_isZero y h.1.2,
      Tree.ev_isZero z h.2]
    simp

variable (hN : ∀ i, N i ∈ (degFil 3 r).F 1)
include hN

theorem mul_deg {i : Fin 3} {c : ℕ} {M : Mat 3 r} (hM : M ∈ (degFil 3 r).F c) :
    N i * M ∈ (degFil 3 r).F (c + 1) := by
  rw [Nat.add_comm c 1]
  exact (degFil 3 r).mul (hN i) hM

theorem Tree.ev_mem {d : ℕ} (x : Tree d) : x.ev N ∈ (degFil 3 r).F 0 := by
  have h0 : ∀ a : ℕ, (a : ZMod 3) • (1 : Mat 3 r) ∈ (degFil 3 r).F 0 := fun a =>
    Submodule.smul_mem _ _ (degFil 3 r).one
  have h1 : ∀ (i : Fin 3) (M : Mat 3 r), M ∈ (degFil 3 r).F 0 → N i * M ∈ (degFil 3 r).F 0 :=
    fun i M hM => (degFil 3 r).anti (Nat.zero_le _) (mul_deg hN hM)
  induction x with
  | leaf a => exact h0 a
  | node a x y z hx hy hz =>
    exact add_mem (add_mem (add_mem (h0 a) (h1 0 _ hx)) (h1 1 _ hy)) (h1 2 _ hz)

/-- Truncation changes the value only in high degree. -/
theorem Tree.ev_trunc {d : ℕ} (x : Tree (d + 1)) :
    x.ev N - x.trunc.ev N ∈ (degFil 3 r).F (d + 1) := by
  induction d with
  | zero =>
    cases x with
    | node a x y z =>
      simp only [Tree.trunc, Tree.ev]
      rw [show ∀ A B C D : Mat 3 r, A + B + C + D - A = B + C + D by intros; abel]
      exact add_mem (add_mem (mul_deg hN (x.ev_mem hN)) (mul_deg hN (y.ev_mem hN)))
        (mul_deg hN (z.ev_mem hN))
  | succ d ih =>
    cases x with
    | node a x y z =>
      simp only [Tree.trunc, Tree.ev]
      rw [show ∀ A B C D B' C' D' : Mat 3 r, A + N 0 * B + N 1 * C + N 2 * D -
        (A + N 0 * B' + N 1 * C' + N 2 * D') =
          N 0 * (B - B') + N 1 * (C - C') + N 2 * (D - D') by
        intros
        simp only [mul_sub]
        abel]
      exact add_mem (add_mem (mul_deg hN (ih x)) (mul_deg hN (ih y))) (mul_deg hN (ih z))

/-- The truncated product has the value of the product, up to high degree. -/
theorem Tree.ev_mul {d : ℕ} (x y : Tree d) :
    (x.mul y).ev N - x.ev N * y.ev N ∈ (degFil 3 r).F (d + 1) := by
  induction d with
  | zero =>
    cases x with
    | leaf a =>
      cases y with
      | leaf b =>
        have : ((Tree.leaf a).mul (Tree.leaf b)).ev N -
            (Tree.leaf a).ev N * (Tree.leaf b).ev N = 0 := by
          simp only [Tree.mul, Tree.ev, cast_mod, Nat.cast_mul, smul_mul_smul_comm, mul_one,
            sub_self]
        rw [this]
        exact zero_mem _
  | succ d ih =>
    cases x with
    | node a x y z =>
      cases hY : ‹Tree (d + 1)› with
      | node b x' y' z' =>
        have hstep : ∀ w w' : Tree d, ∀ i : Fin 3,
            N i * ((w'.smul a).add (w.mul (Tree.node b x' y' z').trunc)).ev N -
              ((a : ZMod 3) • (N i * w'.ev N) + N i * w.ev N * (Tree.node b x' y' z').ev N) ∈
                (degFil 3 r).F (d + 1 + 1) := by
          intro w w' i
          rw [Tree.ev_add, Tree.ev_smul, mul_add, mul_smul_comm, add_sub_add_left_eq_sub, mul_assoc,
            ← mul_sub]
          refine mul_deg hN ?_
          rw [← sub_add_sub_cancel _ (w.ev N * (Tree.node b x' y' z').trunc.ev N)]
          refine add_mem (ih _ _) ?_
          rw [← mul_sub, ← neg_sub, mul_neg]
          refine neg_mem ?_
          have h1 := (degFil 3 r).mul (w.ev_mem hN) ((Tree.node b x' y' z').ev_trunc hN)
          rwa [Nat.zero_add] at h1
        have h1 := add_mem (add_mem (hstep x x' 0) (hstep y y' 1)) (hstep z z' 2)
        have h2 : (Tree.node a x y z).ev N * (Tree.node b x' y' z').ev N =
            (a : ZMod 3) • (Tree.node b x' y' z').ev N +
              N 0 * x.ev N * (Tree.node b x' y' z').ev N +
              N 1 * y.ev N * (Tree.node b x' y' z').ev N +
              N 2 * z.ev N * (Tree.node b x' y' z').ev N := by
          rw [Tree.ev, add_mul, add_mul, add_mul, smul_mul_assoc, one_mul]
        have h3 : (a : ZMod 3) • (Tree.node b x' y' z').ev N = ((a * b : ℕ) : ZMod 3) • (1 : Mat 3 r) +
            (a : ZMod 3) • (N 0 * x'.ev N) + (a : ZMod 3) • (N 1 * y'.ev N) +
              (a : ZMod 3) • (N 2 * z'.ev N) := by
          rw [Tree.ev, smul_add, smul_add, smul_add, smul_smul, Nat.cast_mul]
        rw [h2, h3]
        refine (congrArg (· ∈ (degFil 3 r).F (d + 1 + 1)) ?_).mp h1
        simp only [Tree.mul, Tree.ev, cast_mod]
        abel

omit hN in
/-- The value of `1` plus a letter. -/
theorem Tree.ev_gen (i : Fin 3) (d : ℕ) : (Tree.gen i d).ev N = 1 + N i := by
  simp only [Tree.gen, Tree.ev, Tree.ev_const]
  fin_cases i <;> simp

/-- Products of values computed by the tree. -/
theorem Tree.mul_congr {d : ℕ} {x y : Tree d} {A B : Mat 3 r}
    (hA : x.ev N - A ∈ (degFil 3 r).F (d + 1)) (hB : y.ev N - B ∈ (degFil 3 r).F (d + 1)) :
    (x.mul y).ev N - A * B ∈ (degFil 3 r).F (d + 1) := by
  have h1 : (x.mul y).ev N - A * B = ((x.mul y).ev N - x.ev N * y.ev N) +
      (x.ev N * (y.ev N - B) + (x.ev N - A) * y.ev N - (x.ev N - A) * (y.ev N - B)) := by
    noncomm_ring
  have h2 := (degFil 3 r).mul (x.ev_mem hN) hB
  have h3 := (degFil 3 r).mul hA (y.ev_mem hN)
  have h4 := (degFil 3 r).mul hA hB
  rw [Nat.zero_add] at h2
  rw [Nat.add_zero (d + 1)] at h3
  rw [h1]
  exact add_mem (x.ev_mul hN y)
    (sub_mem (add_mem h2 h3) ((degFil 3 r).anti (Nat.le_add_left _ _) h4))

end OneSmallMatrixGroupDecidesWordCellularAutomata
