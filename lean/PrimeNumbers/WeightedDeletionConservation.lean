import Mathlib.Algebra.Ring.Basic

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

end PrimeNumbers
