import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PrimeNumbers

/--
One weighted deletion step: multiplying the layer excess by the downstream
weight converts the local recurrence into a telescoping difference.
-/
theorem weighted_deletion_step
    {α : Type*} [CommRing α]
    (aValue oldPopulation newPopulation downstreamWeight upstreamWeight excess : α)
    (excessDefinition : excess = aValue * oldPopulation - newPopulation)
    (weightStep : aValue * downstreamWeight = upstreamWeight) :
    downstreamWeight * excess = upstreamWeight * oldPopulation - downstreamWeight * newPopulation := by
  rw [excessDefinition]
  calc
    downstreamWeight * (aValue * oldPopulation - newPopulation) =
        downstreamWeight * (aValue * oldPopulation) - downstreamWeight * newPopulation := by
      rw [mul_sub]
    _ = (aValue * downstreamWeight) * oldPopulation - downstreamWeight * newPopulation := by
      rw [mul_assoc, mul_left_comm]
    _ = upstreamWeight * oldPopulation - downstreamWeight * newPopulation := by
      rw [weightStep]

/--
Finite weighted deletion conservation (article Section 5.1, algebraic form).
For a chain of m filters, the weighted sum of layer excesses telescopes to the
initial weighted population minus the final weighted population.
-/
theorem weighted_deletion_telescopes
    {α : Type*} [CommRing α]
    (m : Nat) (aValue weight population : Nat → α)
    (weightStep : ∀ i, aValue i * weight (i + 1) = weight i) :
    (Finset.range m).sum
      (fun i => weight (i + 1) * (aValue i * population i - population (i + 1))) =
      weight 0 * population 0 - weight m * population m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have stepIdentity := weighted_deletion_step
        (aValue m) (population m) (population (m + 1))
        (weight (m + 1)) (weight m)
        (aValue m * population m - population (m + 1)) rfl (weightStep m)
      rw [stepIdentity]
      exact sub_add_sub_cancel
        (weight 0 * population 0) (weight m * population m) (weight (m + 1) * population (m + 1))

/--
Boundary-normalized conservation law (article Section 5.1): when the terminal
weight is one, the weighted excess sum is initial weighted population minus the
realized final population.
-/
theorem weighted_deletion_telescopes_with_terminal_weight_one
    {α : Type*} [CommRing α]
    (m : Nat) (aValue weight population : Nat → α)
    (weightStep : ∀ i, aValue i * weight (i + 1) = weight i)
    (terminalWeightIsOne : weight m = 1) :
    (Finset.range m).sum
      (fun i => weight (i + 1) * (aValue i * population i - population (i + 1))) =
      weight 0 * population 0 - population m := by
  rw [weighted_deletion_telescopes m aValue weight population weightStep, terminalWeightIsOne]
  simp

end PrimeNumbers
