/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# The first example: a computation in a truncated free algebra

For `p = n = 3` and `W = y_0 y_1 y_1` the rule erases `U_6(F_3)` after `5` steps. The iterate is
computed as a noncommutative polynomial with coefficients in `ZMod 3`, modulo words of length
greater than `5`. Such a polynomial is stored as a tree, and the kernel evaluates the computation.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata

/-- Noncommutative polynomials in three letters, truncated after the words of length `d`: the
constant coefficient, and for each first letter the polynomial of the remaining letters. The
coefficients are natural numbers, to be read modulo `3`. -/
inductive Tree : ℕ → Type
  | leaf : ℕ → Tree 0
  | node {d : ℕ} : ℕ → Tree d → Tree d → Tree d → Tree (d + 1)

namespace Tree

/-- The polynomial with the constant coefficient `a` only. -/
def const (a : ℕ) : (d : ℕ) → Tree d
  | 0 => leaf a
  | d + 1 => node a (const 0 d) (const 0 d) (const 0 d)

/-- The constant coefficient. -/
def head : {d : ℕ} → Tree d → ℕ
  | _, leaf a => a
  | _, node a _ _ _ => a

/-- The sum, with coefficients reduced modulo `3`. -/
def add : {d : ℕ} → Tree d → Tree d → Tree d
  | _, leaf a, leaf b => leaf ((a + b) % 3)
  | _, node a x y z, node b x' y' z' => node ((a + b) % 3) (add x x') (add y y') (add z z')

/-- The multiple by a coefficient. -/
def smul (c : ℕ) : {d : ℕ} → Tree d → Tree d
  | _, leaf a => leaf ((c * a) % 3)
  | _, node a x y z => node ((c * a) % 3) (smul c x) (smul c y) (smul c z)

/-- The truncation by one more degree. -/
def trunc : {d : ℕ} → Tree (d + 1) → Tree d
  | 0, node a _ _ _ => leaf a
  | _ + 1, node a x y z => node a (trunc x) (trunc y) (trunc z)

/-- The truncated product. -/
def mul : {d : ℕ} → Tree d → Tree d → Tree d
  | 0, leaf a, leaf b => leaf ((a * b) % 3)
  | _ + 1, node a x y z, node b x' y' z' =>
    node ((a * b) % 3) (add (smul a x') (mul x (trunc (node b x' y' z'))))
      (add (smul a y') (mul y (trunc (node b x' y' z'))))
      (add (smul a z') (mul z (trunc (node b x' y' z'))))

/-- `1` plus the letter `i`. -/
def gen (i : Fin 3) (d : ℕ) : Tree (d + 1) :=
  node 1 (const (if i = 0 then 1 else 0) d) (const (if i = 1 then 1 else 0) d)
    (const (if i = 2 then 1 else 0) d)

/-- All coefficients, the constant one included, vanish modulo `3`. -/
def isZero : {d : ℕ} → Tree d → Bool
  | _, leaf a => a % 3 == 0
  | _, node a x y z => a % 3 == 0 && isZero x && isZero y && isZero z

/-- The polynomial is `1`. -/
def isOne : {d : ℕ} → Tree d → Bool
  | _, leaf a => a % 3 == 1
  | _, node a x y z => a % 3 == 1 && isZero x && isZero y && isZero z

end Tree

/-- One step of the rule `y_0 y_1 y_1` on configurations of three truncated polynomials. -/
def treeStep {d : ℕ} (x : Tree d × Tree d × Tree d) : Tree d × Tree d × Tree d :=
  (x.1.mul (x.2.1.mul x.2.1), x.2.1.mul (x.2.2.mul x.2.2), x.2.2.mul (x.1.mul x.1))

/-- The result of the computation: after five steps the polynomial at each site is `1`, modulo
words of length greater than `5`. -/
theorem tree_five : (fun x : Tree 5 × Tree 5 × Tree 5 =>
    x.1.isOne && x.2.1.isOne && x.2.2.isOne)
      (treeStep (treeStep (treeStep (treeStep (treeStep
        (Tree.gen 0 4, Tree.gen 1 4, Tree.gen 2 4)))))) = true := by
  decide +kernel

end OneSmallMatrixGroupDecidesWordCellularAutomata
