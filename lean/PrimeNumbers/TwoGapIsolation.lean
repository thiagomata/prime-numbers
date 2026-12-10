import PrimeNumbers.FiniteCounting

namespace PrimeNumbers

/--
Eligibility after filtering two and three. This is a necessary condition for
acceptance in any later sieve stage, not a definition of its entire accepted set.
-/
def SurvivesFiltersTwoAndThree (value : Nat) : Prop :=
  ¬ (2 ∣ value) ∧ ¬ (3 ∣ value)

/-- Two eligible two-gaps cannot overlap as (x,x+2) and (x+2,x+4). -/
theorem two_gaps_surviving_filters_two_and_three_cannot_overlap (gapStart : Nat)
    (firstEndpointSurvives : SurvivesFiltersTwoAndThree gapStart)
    (sharedEndpointSurvives : SurvivesFiltersTwoAndThree (gapStart + 2))
    (lastEndpointSurvives : SurvivesFiltersTwoAndThree (gapStart + 4)) : False := by
  simp only [SurvivesFiltersTwoAndThree, Nat.dvd_iff_mod_eq_zero] at firstEndpointSurvives sharedEndpointSurvives lastEndpointSurvives
  by_cases gapStartHasRemainderOneModuloThree : (HMod.hMod gapStart (3 : Nat) : Nat) = 1
  · omega
  · omega

/-- An eligible value can be an endpoint of at most one eligible two-gap. -/
theorem surviving_two_gaps_with_shared_endpoint_have_equal_starts
    {firstGapStart secondGapStart sharedEndpoint : Nat}
    (firstGapStartSurvives : SurvivesFiltersTwoAndThree firstGapStart)
    (firstGapEndSurvives : SurvivesFiltersTwoAndThree (firstGapStart + 2))
    (secondGapStartSurvives : SurvivesFiltersTwoAndThree secondGapStart)
    (secondGapEndSurvives : SurvivesFiltersTwoAndThree (secondGapStart + 2))
    (sharedEndpointBelongsToFirstGap :
      sharedEndpoint = firstGapStart ∨ sharedEndpoint = firstGapStart + 2)
    (sharedEndpointBelongsToSecondGap :
      sharedEndpoint = secondGapStart ∨ sharedEndpoint = secondGapStart + 2) :
    firstGapStart = secondGapStart := by
  rcases sharedEndpointBelongsToFirstGap with endpointEqualsFirstStart | endpointEqualsFirstEnd
  · rcases sharedEndpointBelongsToSecondGap with endpointEqualsSecondStart | endpointEqualsSecondEnd
    · omega
    · have firstGapStartsAtSecondGapEnd : firstGapStart = secondGapStart + 2 := by omega
      exact False.elim
        (two_gaps_surviving_filters_two_and_three_cannot_overlap
          secondGapStart secondGapStartSurvives secondGapEndSurvives
          (by simpa [firstGapStartsAtSecondGapEnd, Nat.add_assoc] using firstGapEndSurvives))
  · rcases sharedEndpointBelongsToSecondGap with endpointEqualsSecondStart | endpointEqualsSecondEnd
    · have secondGapStartsAtFirstGapEnd : secondGapStart = firstGapStart + 2 := by omega
      exact False.elim
        (two_gaps_surviving_filters_two_and_three_cannot_overlap
          firstGapStart firstGapStartSurvives firstGapEndSurvives
          (by simpa [secondGapStartsAtFirstGapEnd, Nat.add_assoc] using secondGapEndSurvives))
    · omega

/-- Distinct ordered eligible two-gap starts are separated by at least six. -/
theorem surviving_two_gap_starts_are_at_least_six_apart
    {firstGapStart secondGapStart : Nat}
    (firstGapStartSurvives : SurvivesFiltersTwoAndThree firstGapStart)
    (firstGapEndSurvives : SurvivesFiltersTwoAndThree (firstGapStart + 2))
    (secondGapStartSurvives : SurvivesFiltersTwoAndThree secondGapStart)
    (secondGapEndSurvives : SurvivesFiltersTwoAndThree (secondGapStart + 2))
    (firstStartPrecedesSecondStart : firstGapStart < secondGapStart) :
    firstGapStart + 6 ≤ secondGapStart := by
  apply Nat.le_of_not_gt
  intro secondStartIsLessThanSixAfterFirst
  have firstGapStartIsOdd := firstGapStartSurvives.1
  have secondGapStartIsOdd := secondGapStartSurvives.1
  simp only [Nat.dvd_iff_mod_eq_zero] at firstGapStartIsOdd secondGapStartIsOdd
  have closeStartsDifferByTwoOrFour :
      secondGapStart = firstGapStart + 2 ∨ secondGapStart = firstGapStart + 4 := by
    omega
  rcases closeStartsDifferByTwoOrFour with secondStartIsFirstEnd | secondStartIsFourAfterFirst
  · exact two_gaps_surviving_filters_two_and_three_cannot_overlap
      firstGapStart firstGapStartSurvives firstGapEndSurvives
      (by simpa [secondStartIsFirstEnd, Nat.add_assoc] using secondGapEndSurvives)
  · exact two_gaps_surviving_filters_two_and_three_cannot_overlap
      firstGapStart firstGapStartSurvives firstGapEndSurvives
      (by simpa [secondStartIsFourAfterFirst] using secondGapStartSurvives)

/--
The number of distinct destroyed eligible two-gaps is at most the number of
removed values. Each listed gap must have an actually removed endpoint.
Duplicates in removed conservatively overcount; with Nodup it is a set count.
Property: properties/sieve-sequence/two-gap-isolation-after-filter-three.md.
-/
theorem destroyed_two_gap_count_is_at_most_removed_value_count
    (destroyedGapStarts removedValues : List Nat)
    (destroyedGapStartsAreDistinct : destroyedGapStarts.Nodup)
    (everyDestroyedGapHasSurvivingEndpoints : ∀ gapStart ∈ destroyedGapStarts,
      SurvivesFiltersTwoAndThree gapStart ∧ SurvivesFiltersTwoAndThree (gapStart + 2))
    (everyDestroyedGapHasRemovedEndpoint :
      ∀ gapStart ∈ destroyedGapStarts, gapStart ∈ removedValues ∨ gapStart + 2 ∈ removedValues) :
    destroyedGapStarts.length ≤ removedValues.length := by
  let chooseRemovedEndpoint : Nat → Nat := fun gapStart =>
    if gapStart ∈ removedValues then gapStart else gapStart + 2
  have chosenEndpointBelongsToGap : ∀ gapStart,
      chooseRemovedEndpoint gapStart = gapStart ∨
        chooseRemovedEndpoint gapStart = gapStart + 2 := by
    intro gapStart
    by_cases gapStartWasRemoved : gapStart ∈ removedValues
    · simp [chooseRemovedEndpoint, gapStartWasRemoved]
    · simp [chooseRemovedEndpoint, gapStartWasRemoved]
  have chosenEndpointWasRemoved :
      ∀ gapStart ∈ destroyedGapStarts, chooseRemovedEndpoint gapStart ∈ removedValues := by
    intro gapStart gapStartOccursInDestroyedList
    by_cases gapStartWasRemoved : gapStart ∈ removedValues
    · simpa only [chooseRemovedEndpoint, if_pos gapStartWasRemoved] using gapStartWasRemoved
    · have gapEndWasRemoved : gapStart + 2 ∈ removedValues :=
        (everyDestroyedGapHasRemovedEndpoint gapStart gapStartOccursInDestroyedList).resolve_left
          gapStartWasRemoved
      simpa only [chooseRemovedEndpoint, if_neg gapStartWasRemoved] using gapEndWasRemoved
  have endpointChoiceIsInjectiveOnDestroyedStarts :
      ∀ firstGapStart ∈ destroyedGapStarts, ∀ secondGapStart ∈ destroyedGapStarts,
        chooseRemovedEndpoint firstGapStart = chooseRemovedEndpoint secondGapStart →
          firstGapStart = secondGapStart := by
    intro firstGapStart firstGapWasDestroyed secondGapStart secondGapWasDestroyed sameChosenEndpoint
    have sharedEndpointBelongsToSecondGap :
        chooseRemovedEndpoint firstGapStart = secondGapStart ∨
          chooseRemovedEndpoint firstGapStart = secondGapStart + 2 := by
      rw [sameChosenEndpoint]
      exact chosenEndpointBelongsToGap secondGapStart
    exact surviving_two_gaps_with_shared_endpoint_have_equal_starts
      (everyDestroyedGapHasSurvivingEndpoints firstGapStart firstGapWasDestroyed).1
      (everyDestroyedGapHasSurvivingEndpoints firstGapStart firstGapWasDestroyed).2
      (everyDestroyedGapHasSurvivingEndpoints secondGapStart secondGapWasDestroyed).1
      (everyDestroyedGapHasSurvivingEndpoints secondGapStart secondGapWasDestroyed).2
      (chosenEndpointBelongsToGap firstGapStart) sharedEndpointBelongsToSecondGap
  exact distinct_source_length_is_at_most_target_length_of_injective_mapping
    destroyedGapStarts removedValues chooseRemovedEndpoint destroyedGapStartsAreDistinct
    chosenEndpointWasRemoved endpointChoiceIsInjectiveOnDestroyedStarts

/-- Every eligible two-gap starts in residue class five modulo six. -/
theorem surviving_two_gap_start_has_remainder_five_modulo_six (gapStart : Nat)
    (gapStartSurvives : SurvivesFiltersTwoAndThree gapStart)
    (gapEndSurvives : SurvivesFiltersTwoAndThree (gapStart + 2)) :
    (HMod.hMod gapStart (6 : Nat) : Nat) = 5 := by
  simp only [SurvivesFiltersTwoAndThree, Nat.dvd_iff_mod_eq_zero] at gapStartSurvives gapEndSurvives
  by_cases gapStartHasRemainderZeroModuloSix : (HMod.hMod gapStart (6 : Nat) : Nat) = 0
  · omega
  by_cases gapStartHasRemainderOneModuloSix : (HMod.hMod gapStart (6 : Nat) : Nat) = 1
  · omega
  by_cases gapStartHasRemainderTwoModuloSix : (HMod.hMod gapStart (6 : Nat) : Nat) = 2
  · omega
  by_cases gapStartHasRemainderThreeModuloSix : (HMod.hMod gapStart (6 : Nat) : Nat) = 3
  · omega
  by_cases gapStartHasRemainderFourModuloSix : (HMod.hMod gapStart (6 : Nat) : Nat) = 4
  · omega
  omega

end PrimeNumbers
