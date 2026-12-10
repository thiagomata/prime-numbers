import PrimeNumbers.GlobalGapCount

/-!
# Global `(2,4,2)` cluster counts

Gap Dynamics §3.4 counts cyclic occurrences of the cluster
`a, a+2, a+6, a+8`. The first proof step is arithmetic: for a prime filter at
least five, the four endpoint offsets differ by `2`, `4`, `6` or `8`, and none
of those differences is divisible by the filter. Hence the four endpoint
strike classes stay distinct.

Code conventions: English descriptive names, one declaration per checked
change, and the article derivation as the mathematical authority.
-/

namespace PrimeNumbers

/-- A prime filter at least five divides none of the cluster offset
differences `2`, `4`, `6`, `8`.

The pairwise differences of the offsets `0, 2, 6, 8` are exactly these four
values, so this is the arithmetic core of "four distinct endpoint classes". -/
theorem prime_filter_at_least_five_does_not_divide_cluster_offset_differences
    (filter : Nat) (filterIsPrime : filter.Prime) (filterIsAtLeastFive : 5 ≤ filter) :
    ¬ filter ∣ 2 ∧ ¬ filter ∣ 4 ∧ ¬ filter ∣ 6 ∧ ¬ filter ∣ 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dividesTwo
    have filterIsAtMostTwo := Nat.le_of_dvd (by decide : 0 < 2) dividesTwo
    omega
  · intro dividesFour
    have filterIsAtMostFour := Nat.le_of_dvd (by decide : 0 < 4) dividesFour
    omega
  · intro dividesSix
    have filterIsAtMostSix := Nat.le_of_dvd (by decide : 0 < 6) dividesSix
    have filterIsFiveOrSix : filter = 5 ∨ filter = 6 := by omega
    rcases filterIsFiveOrSix with filterIsFive | filterIsSix
    · subst filterIsFive
      exact absurd dividesSix (by decide)
    · subst filterIsSix
      exact absurd filterIsPrime (by decide)
  · intro dividesEight
    have filterIsAtMostEight := Nat.le_of_dvd (by decide : 0 < 8) dividesEight
    have filterIsBetweenFiveAndEight :
        filter = 5 ∨ filter = 6 ∨ filter = 7 ∨ filter = 8 := by omega
    rcases filterIsBetweenFiveAndEight with rfl | rfl | rfl | rfl
    · exact absurd dividesEight (by decide)
    · exact absurd dividesEight (by decide)
    · exact absurd dividesEight (by decide)
    · exact absurd filterIsPrime (by decide)

theorem cluster_endpoint_strike_phases_are_distinct
    (clusterStart oldPeriod nextFilter firstOffset secondOffset : Nat)
    (firstOffsetIsAnOffset : firstOffset ∈ ({0, 2, 6, 8} : Finset Nat))
    (secondOffsetIsAnOffset : secondOffset ∈ ({0, 2, 6, 8} : Finset Nat))
    (firstOffsetIsBeforeSecond : firstOffset < secondOffset)
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsPrime : nextFilter.Prime) (filterIsAtLeastFive : 5 ≤ nextFilter) :
    -((clusterStart + firstOffset : Nat) : ZMod nextFilter) *
        (oldPeriod : ZMod nextFilter)⁻¹ ≠
      -((clusterStart + secondOffset : Nat) : ZMod nextFilter) *
        (oldPeriod : ZMod nextFilter)⁻¹ := by
  letI : NeZero nextFilter := ⟨by omega⟩
  let firstStrikePhase : ZMod nextFilter :=
    -((clusterStart + firstOffset : Nat) : ZMod nextFilter) *
      (oldPeriod : ZMod nextFilter)⁻¹
  intro phasesAreEqual
  have firstEndpointIsStruck :
      nextFilter ∣ clusterStart + firstOffset + firstStrikePhase.val * oldPeriod :=
    (copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
      (clusterStart + firstOffset) oldPeriod nextFilter firstStrikePhase.val
      periodIsCoprimeToFilter).mpr (ZMod.natCast_zmod_val firstStrikePhase)
  have secondEndpointIsStruck :
      nextFilter ∣ clusterStart + secondOffset + firstStrikePhase.val * oldPeriod := by
    apply (copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
      (clusterStart + secondOffset) oldPeriod nextFilter firstStrikePhase.val
      periodIsCoprimeToFilter).mpr
    calc
      (firstStrikePhase.val : ZMod nextFilter) = firstStrikePhase :=
        ZMod.natCast_zmod_val firstStrikePhase
      _ = -((clusterStart + secondOffset : Nat) : ZMod nextFilter) *
            (oldPeriod : ZMod nextFilter)⁻¹ := phasesAreEqual
  have offsetDifferenceIsStruck : nextFilter ∣ secondOffset - firstOffset := by
    have sumIsStruck : nextFilter ∣
        (clusterStart + firstOffset + firstStrikePhase.val * oldPeriod) +
          (secondOffset - firstOffset) := by
      have sumEqualsSecondEndpoint :
          (clusterStart + firstOffset + firstStrikePhase.val * oldPeriod) +
              (secondOffset - firstOffset) =
            clusterStart + secondOffset + firstStrikePhase.val * oldPeriod := by
        omega
      rwa [sumEqualsSecondEndpoint]
    exact (Nat.dvd_add_iff_right firstEndpointIsStruck).mpr sumIsStruck
  have offsetDifferenceIsSmall :
      secondOffset - firstOffset = 2 ∨ secondOffset - firstOffset = 4 ∨
        secondOffset - firstOffset = 6 ∨ secondOffset - firstOffset = 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at firstOffsetIsAnOffset secondOffsetIsAnOffset
    rcases firstOffsetIsAnOffset with rfl | rfl | rfl | rfl <;>
      rcases secondOffsetIsAnOffset with rfl | rfl | rfl | rfl <;>
      omega
  have noSmallDifferenceIsStruck :=
    prime_filter_at_least_five_does_not_divide_cluster_offset_differences
      nextFilter filterIsPrime filterIsAtLeastFive
  rcases offsetDifferenceIsSmall with h2 | h4 | h6 | h8
  · rw [h2] at offsetDifferenceIsStruck
    exact noSmallDifferenceIsStruck.1 offsetDifferenceIsStruck
  · rw [h4] at offsetDifferenceIsStruck
    exact noSmallDifferenceIsStruck.2.1 offsetDifferenceIsStruck
  · rw [h6] at offsetDifferenceIsStruck
    exact noSmallDifferenceIsStruck.2.2.1 offsetDifferenceIsStruck
  · rw [h8] at offsetDifferenceIsStruck
    exact noSmallDifferenceIsStruck.2.2.2 offsetDifferenceIsStruck

end PrimeNumbers
