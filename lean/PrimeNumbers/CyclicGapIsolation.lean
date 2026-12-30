import PrimeNumbers.GlobalGapCount
import PrimeNumbers.TwoGapIsolation

namespace PrimeNumbers

theorem coprime_value_survives_filters_two_and_three
    (period value : Nat) (sixDividesPeriod : 6 ∣ period)
    (valueIsCoprime : value.Coprime period) : SurvivesFiltersTwoAndThree value := by
  have twoDividesPeriod : 2 ∣ period := dvd_trans (by decide : 2 ∣ 6) sixDividesPeriod
  have threeDividesPeriod : 3 ∣ period := dvd_trans (by decide : 3 ∣ 6) sixDividesPeriod
  constructor
  · intro twoDividesValue
    have twoWouldEqualOne :=
      Nat.eq_one_of_dvd_coprimes valueIsCoprime twoDividesValue twoDividesPeriod
    omega
  · intro threeDividesValue
    have threeWouldEqualOne :=
      Nat.eq_one_of_dvd_coprimes valueIsCoprime threeDividesValue threeDividesPeriod
    omega

theorem cyclic_two_gap_endpoints_survive_filters_two_and_three
    (period gapStart : Nat) (periodIsAtLeastTwo : 2 ≤ period)
    (sixDividesPeriod : 6 ∣ period)
    (gapOccurs : gapStart ∈ cyclicTwoGapStartsCoprimeToPeriod period) :
    SurvivesFiltersTwoAndThree gapStart ∧ SurvivesFiltersTwoAndThree (gapStart + 2) := by
  have periodIsEven : 2 ∣ period := dvd_trans (by decide : 2 ∣ 6) sixDividesPeriod
  have endpointCoprimality :=
    (cyclic_two_gap_start_membership_iff_coprime_endpoints
      period gapStart periodIsAtLeastTwo periodIsEven).mp gapOccurs
  exact ⟨coprime_value_survives_filters_two_and_three
      period gapStart sixDividesPeriod endpointCoprimality.2.1,
    coprime_value_survives_filters_two_and_three
      period (gapStart + 2) sixDividesPeriod endpointCoprimality.2.2⟩

theorem cyclic_two_gaps_with_shared_endpoint_have_equal_starts
    (period firstGapStart secondGapStart sharedEndpoint : Nat)
    (periodIsAtLeastTwo : 2 ≤ period) (sixDividesPeriod : 6 ∣ period)
    (firstGapOccurs : firstGapStart ∈ cyclicTwoGapStartsCoprimeToPeriod period)
    (secondGapOccurs : secondGapStart ∈ cyclicTwoGapStartsCoprimeToPeriod period)
    (sharedEndpointBelongsToFirstGap :
      sharedEndpoint = firstGapStart ∨ sharedEndpoint = firstGapStart + 2)
    (sharedEndpointBelongsToSecondGap :
      sharedEndpoint = secondGapStart ∨ sharedEndpoint = secondGapStart + 2) :
    firstGapStart = secondGapStart := by
  have firstGapEndpointsAreEligible := cyclic_two_gap_endpoints_survive_filters_two_and_three
    period firstGapStart periodIsAtLeastTwo sixDividesPeriod firstGapOccurs
  have secondGapEndpointsAreEligible := cyclic_two_gap_endpoints_survive_filters_two_and_three
    period secondGapStart periodIsAtLeastTwo sixDividesPeriod secondGapOccurs
  exact surviving_two_gaps_with_shared_endpoint_have_equal_starts
    firstGapEndpointsAreEligible.1 firstGapEndpointsAreEligible.2
    secondGapEndpointsAreEligible.1 secondGapEndpointsAreEligible.2
    sharedEndpointBelongsToFirstGap sharedEndpointBelongsToSecondGap

theorem cyclic_two_gaps_with_shared_endpoint_residue_have_equal_starts
    (period firstGapStart secondGapStart firstOffset secondOffset : Nat)
    (periodIsAtLeastTwo : 2 ≤ period) (sixDividesPeriod : 6 ∣ period)
    (firstGapOccurs : firstGapStart ∈ cyclicTwoGapStartsCoprimeToPeriod period)
    (secondGapOccurs : secondGapStart ∈ cyclicTwoGapStartsCoprimeToPeriod period)
    (firstOffsetIsAnEndpoint : firstOffset ∈ ({0, 2} : Finset Nat))
    (secondOffsetIsAnEndpoint : secondOffset ∈ ({0, 2} : Finset Nat))
    (endpointsHaveSameResidue :
      firstGapStart + firstOffset ≡ secondGapStart + secondOffset [MOD period]) :
    firstGapStart = secondGapStart := by
  have firstEndpointsAreEligible := cyclic_two_gap_endpoints_survive_filters_two_and_three
    period firstGapStart periodIsAtLeastTwo sixDividesPeriod firstGapOccurs
  have secondEndpointsAreEligible := cyclic_two_gap_endpoints_survive_filters_two_and_three
    period secondGapStart periodIsAtLeastTwo sixDividesPeriod secondGapOccurs
  have firstStartHasRemainderFive := surviving_two_gap_start_has_remainder_five_modulo_six
    firstGapStart firstEndpointsAreEligible.1 firstEndpointsAreEligible.2
  have secondStartHasRemainderFive := surviving_two_gap_start_has_remainder_five_modulo_six
    secondGapStart secondEndpointsAreEligible.1 secondEndpointsAreEligible.2
  have endpointsAgreeModuloSix := Nat.ModEq.of_dvd sixDividesPeriod endpointsHaveSameResidue
  -- Omega recognizes the HMod.hMod remainder head, not a named Nat.mod atom.
  change (HMod.hMod (firstGapStart + firstOffset) (6 : Nat) : Nat) =
    (HMod.hMod (secondGapStart + secondOffset) (6 : Nat) : Nat) at endpointsAgreeModuloSix
  have endpointOffsetsAreEqual : firstOffset = secondOffset := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at firstOffsetIsAnEndpoint secondOffsetIsAnEndpoint
    rcases firstOffsetIsAnEndpoint with rfl | rfl <;>
      rcases secondOffsetIsAnEndpoint with rfl | rfl
    · rfl
    · simp only [Nat.add_zero, Nat.add_mod, firstStartHasRemainderFive,
        secondStartHasRemainderFive, Nat.reduceAdd, Nat.reduceMod] at endpointsAgreeModuloSix
      omega
    · simp only [Nat.add_zero, Nat.add_mod, firstStartHasRemainderFive,
        secondStartHasRemainderFive, Nat.reduceAdd, Nat.reduceMod] at endpointsAgreeModuloSix
      omega
    · rfl
  rw [← endpointOffsetsAreEqual] at endpointsHaveSameResidue
  have startsHaveSameResidue := Nat.ModEq.add_right_cancel' firstOffset endpointsHaveSameResidue
  have periodIsEven : 2 ∣ period := dvd_trans (by decide : 2 ∣ 6) sixDividesPeriod
  have firstStartIsBelowPeriod :=
    ((cyclic_two_gap_start_membership_iff_coprime_endpoints
      period firstGapStart periodIsAtLeastTwo periodIsEven).mp firstGapOccurs).1
  have secondStartIsBelowPeriod :=
    ((cyclic_two_gap_start_membership_iff_coprime_endpoints
      period secondGapStart periodIsAtLeastTwo periodIsEven).mp secondGapOccurs).1
  exact Nat.ModEq.eq_of_lt_of_lt startsHaveSameResidue firstStartIsBelowPeriod secondStartIsBelowPeriod

theorem struck_cyclic_two_gap_count_is_at_most_removed_residue_count
    (period : Nat) (removedResidues : List Nat)
    (periodIsAtLeastTwo : 2 ≤ period) (sixDividesPeriod : 6 ∣ period) :
    ((cyclicTwoGapStartsCoprimeToPeriod period).filter (fun start => decide (
      Nat.mod start period ∈ removedResidues ∨
        Nat.mod (start + 2) period ∈ removedResidues))).length ≤ removedResidues.length := by
  let struckStarts := (cyclicTwoGapStartsCoprimeToPeriod period).filter (fun start => decide (
    Nat.mod start period ∈ removedResidues ∨ Nat.mod (start + 2) period ∈ removedResidues))
  let chooseRemovedResidue := fun start : Nat =>
    if Nat.mod start period ∈ removedResidues then Nat.mod start period
    else Nat.mod (start + 2) period
  have struckStartsAreDistinct : struckStarts.Nodup :=
    List.Nodup.filter _ (cyclic_two_gap_starts_have_no_duplicates period)
  have chosenResidueWasRemoved : ∀ start ∈ struckStarts,
      chooseRemovedResidue start ∈ removedResidues := by
    intro start startWasStruck
    have endpointWasRemoved : Nat.mod start period ∈ removedResidues ∨
        Nat.mod (start + 2) period ∈ removedResidues := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp startWasStruck).2
    by_cases leftEndpointWasRemoved : Nat.mod start period ∈ removedResidues
    · simpa only [chooseRemovedResidue, if_pos leftEndpointWasRemoved] using leftEndpointWasRemoved
    · simpa only [chooseRemovedResidue, if_neg leftEndpointWasRemoved] using
        endpointWasRemoved.resolve_left leftEndpointWasRemoved
  have choiceIsAnEndpointResidue (start : Nat) :
      ∃ offset ∈ ({0, 2} : Finset Nat),
        chooseRemovedResidue start = Nat.mod (start + offset) period := by
    by_cases leftEndpointWasRemoved : Nat.mod start period ∈ removedResidues
    · refine ⟨0, by decide, ?_⟩
      simp only [chooseRemovedResidue, if_pos leftEndpointWasRemoved, Nat.add_zero]
    · refine ⟨2, by decide, ?_⟩
      simp only [chooseRemovedResidue, if_neg leftEndpointWasRemoved]
  have endpointChoiceIsInjective :
      ∀ firstStart ∈ struckStarts, ∀ secondStart ∈ struckStarts,
        chooseRemovedResidue firstStart = chooseRemovedResidue secondStart →
          firstStart = secondStart := by
    intro firstStart firstStartWasStruck secondStart secondStartWasStruck choicesAreEqual
    obtain ⟨firstOffset, firstOffsetIsAnEndpoint, firstChoiceEquation⟩ :=
      choiceIsAnEndpointResidue firstStart
    obtain ⟨secondOffset, secondOffsetIsAnEndpoint, secondChoiceEquation⟩ :=
      choiceIsAnEndpointResidue secondStart
    have endpointsHaveSameResidue :
        firstStart + firstOffset ≡ secondStart + secondOffset [MOD period] := by
      change Nat.mod (firstStart + firstOffset) period = Nat.mod (secondStart + secondOffset) period
      exact firstChoiceEquation.symm.trans (choicesAreEqual.trans secondChoiceEquation)
    exact cyclic_two_gaps_with_shared_endpoint_residue_have_equal_starts
      period firstStart secondStart firstOffset secondOffset periodIsAtLeastTwo sixDividesPeriod
      (List.mem_filter.mp firstStartWasStruck).1 (List.mem_filter.mp secondStartWasStruck).1
      firstOffsetIsAnEndpoint secondOffsetIsAnEndpoint endpointsHaveSameResidue
  exact distinct_source_length_is_at_most_target_length_of_injective_mapping
    struckStarts removedResidues chooseRemovedResidue struckStartsAreDistinct
    chosenResidueWasRemoved endpointChoiceIsInjective

theorem cyclic_two_gap_occurs_after_periodic_removal_iff_endpoints_survive
    (period gapStart : Nat) (removedResidues : List Nat) (periodIsEven : 2 ∣ period) :
    gapStart ∈ (linearTwoGapStarts
      ((acceptedCoprimeValuesInTwoPeriods period).filter
        (fun value => decide (Nat.mod value period ∉ removedResidues)))).filter
          (fun start => decide (start < period)) ↔
      gapStart ∈ cyclicTwoGapStartsCoprimeToPeriod period ∧
        Nat.mod gapStart period ∉ removedResidues ∧
        Nat.mod (gapStart + 2) period ∉ removedResidues := by
  let acceptedValues := acceptedCoprimeValuesInTwoPeriods period
  let keep := fun value : Nat => decide (Nat.mod value period ∉ removedResidues)
  have acceptedValuesAreSeparated :=
    accepted_coprime_values_in_two_periods_are_separated period periodIsEven
  have filteredScannerCriterion :
      gapStart ∈ linearTwoGapStarts (acceptedValues.filter keep) ↔
        gapStart ∈ linearTwoGapStarts acceptedValues ∧
          Nat.mod gapStart period ∉ removedResidues ∧
          Nat.mod (gapStart + 2) period ∉ removedResidues := by
    rw [linear_two_gap_start_membership_iff_adjacent_source_occurrence,
      two_gap_occurs_after_filtering_iff_original_gap_and_endpoints_survive
        acceptedValues gapStart keep acceptedValuesAreSeparated,
      ← linear_two_gap_start_membership_iff_adjacent_source_occurrence]
    simp only [keep, decide_eq_true_eq]
  have firstPeriodRestrictionCommutesWithEndpointSurvival :
      (gapStart ∈ linearTwoGapStarts (acceptedValues.filter keep) ∧
          gapStart < period) ↔
        (gapStart ∈ linearTwoGapStarts acceptedValues ∧ gapStart < period) ∧
          Nat.mod gapStart period ∉ removedResidues ∧
          Nat.mod (gapStart + 2) period ∉ removedResidues := by
    rw [filteredScannerCriterion]
    constructor
    · rintro ⟨⟨oldGapOccurs, leftEndpointSurvives, rightEndpointSurvives⟩, startIsInPeriod⟩
      exact ⟨⟨oldGapOccurs, startIsInPeriod⟩, leftEndpointSurvives, rightEndpointSurvives⟩
    · rintro ⟨⟨oldGapOccurs, startIsInPeriod⟩, leftEndpointSurvives, rightEndpointSurvives⟩
      exact ⟨⟨oldGapOccurs, leftEndpointSurvives, rightEndpointSurvives⟩, startIsInPeriod⟩
  change gapStart ∈ (linearTwoGapStarts (acceptedValues.filter keep)).filter
      (fun start => decide (start < period)) ↔
    gapStart ∈ (linearTwoGapStarts acceptedValues).filter
      (fun start => decide (start < period)) ∧
        Nat.mod gapStart period ∉ removedResidues ∧
        Nat.mod (gapStart + 2) period ∉ removedResidues
  simpa only [List.mem_filter, decide_eq_true_eq] using
    firstPeriodRestrictionCommutesWithEndpointSurvival

theorem cyclic_two_gap_disappearance_count_after_periodic_removal_is_bounded
    (period : Nat) (removedResidues : List Nat)
    (periodIsAtLeastTwo : 2 ≤ period) (sixDividesPeriod : 6 ∣ period) :
    let remainingStarts := (linearTwoGapStarts
      ((acceptedCoprimeValuesInTwoPeriods period).filter
        (fun value => decide (Nat.mod value period ∉ removedResidues)))).filter
          (fun start => decide (start < period))
    ((cyclicTwoGapStartsCoprimeToPeriod period).filter
      (fun start => decide (start ∉ remainingStarts))).length ≤ removedResidues.length := by
  let remainingStarts := (linearTwoGapStarts
    ((acceptedCoprimeValuesInTwoPeriods period).filter
      (fun value => decide (Nat.mod value period ∉ removedResidues)))).filter
        (fun start => decide (start < period))
  have periodIsEven : 2 ∣ period := dvd_trans (by decide : 2 ∣ 6) sixDividesPeriod
  have disappearanceIffEndpointWasRemoved (start : Nat)
      (oldGapOccurs : start ∈ cyclicTwoGapStartsCoprimeToPeriod period) :
      start ∉ remainingStarts ↔ Nat.mod start period ∈ removedResidues ∨
        Nat.mod (start + 2) period ∈ removedResidues := by
    have survivalCriterion := cyclic_two_gap_occurs_after_periodic_removal_iff_endpoints_survive
      period start removedResidues periodIsEven
    constructor
    · intro gapDisappeared
      by_cases leftEndpointWasRemoved : Nat.mod start period ∈ removedResidues
      · exact Or.inl leftEndpointWasRemoved
      · by_cases rightEndpointWasRemoved : Nat.mod (start + 2) period ∈ removedResidues
        · exact Or.inr rightEndpointWasRemoved
        · exact False.elim (gapDisappeared
            (survivalCriterion.mpr ⟨oldGapOccurs, leftEndpointWasRemoved, rightEndpointWasRemoved⟩))
    · intro endpointWasRemoved gapStillOccurs
      have survivingEndpoints := (survivalCriterion.mp gapStillOccurs).2
      rcases endpointWasRemoved with leftEndpointWasRemoved | rightEndpointWasRemoved
      · exact survivingEndpoints.1 leftEndpointWasRemoved
      · exact survivingEndpoints.2 rightEndpointWasRemoved
  have disappearedStartsAreExactlyEndpointHits :
      (cyclicTwoGapStartsCoprimeToPeriod period).filter
          (fun start => decide (start ∉ remainingStarts)) =
        (cyclicTwoGapStartsCoprimeToPeriod period).filter (fun start => decide (
          Nat.mod start period ∈ removedResidues ∨
            Nat.mod (start + 2) period ∈ removedResidues)) := by
    apply List.filter_congr
    intro start oldGapOccurs
    exact decide_eq_decide.mpr (disappearanceIffEndpointWasRemoved start oldGapOccurs)
  change ((cyclicTwoGapStartsCoprimeToPeriod period).filter
    (fun start => decide (start ∉ remainingStarts))).length ≤ removedResidues.length
  rw [disappearedStartsAreExactlyEndpointHits]
  exact struck_cyclic_two_gap_count_is_at_most_removed_residue_count
    period removedResidues periodIsAtLeastTwo sixDividesPeriod

end PrimeNumbers
