/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Data.ZMod.Basic

/-!
# The group of order two

The cyclic group of order two in any universe, with the facts that `Sanity` uses to give a witness
for the hypotheses of `part2_finite_p_groups`.
-/

@[expose] public section

namespace OneSmallMatrixGroupDecidesWordCellularAutomata.Sanity

/-- The cyclic group of order two in any universe. -/
abbrev CyclicTwo.{u} : Type u := ULift.{u} (Multiplicative (ZMod 2))

theorem cyclicTwo_mul_self.{u} (g : CyclicTwo.{u}) : g * g = 1 := by
  apply ULift.ext
  have h : ∀ a : Multiplicative (ZMod 2), a * a = 1 := by decide
  exact h g.down

theorem isPGroup_cyclicTwo.{u} : IsPGroup 2 CyclicTwo.{u} := fun g =>
  ⟨1, by rw [pow_one, pow_two]; exact cyclicTwo_mul_self g⟩

/-- The generator of `CyclicTwo`. -/
def cyclicGen.{u} : CyclicTwo.{u} := ⟨Multiplicative.ofAdd 1⟩

theorem eq_one_or_cyclicGen.{u} (g : CyclicTwo.{u}) : g = 1 ∨ g = cyclicGen := by
  have h : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  rcases h g.down with h | h
  · exact Or.inl (ULift.ext h)
  · exact Or.inr (ULift.ext h)

end OneSmallMatrixGroupDecidesWordCellularAutomata.Sanity
