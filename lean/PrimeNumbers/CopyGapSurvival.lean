import PrimeNumbers.GapFilterAdjacency
import PrimeNumbers.TwoGapCopyFilters

namespace PrimeNumbers

def expandAcceptedValuesByPeriod
    (acceptedValues : List Nat) (oldPeriod numberOfCopies : Nat) : List Nat :=
  ((List.range numberOfCopies).map (fun copyIndex =>
    acceptedValues.map (fun value => value + copyIndex * oldPeriod))).flatten

theorem surviving_copied_two_gap_indices_in_complete_run_number_filter_minus_two
    (expandedValues : List Nat) (gapStart oldPeriod nextFilter firstCopyIndex : Nat)
    [NeZero nextFilter]
    (expandedValuesAreSeparated : expandedValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue))
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsGreaterThanTwo : 2 < nextFilter)
    (everyCopiedGapOccurs : ∀ copyIndex ∈
      Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter),
        gapStart + copyIndex * oldPeriod ∈ linearTwoGapStarts expandedValues) :
    ((Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter)).filter
      (fun (copyIndex : Nat) => gapStart + copyIndex * oldPeriod ∈
        linearTwoGapStarts
          (expandedValues.filter (fun value => decide (¬ nextFilter ∣ value))))).card =
            nextFilter - 2 := by
  have survivingCopiesAreExactlyEndpointSurvivors :
      (Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter)).filter
        (fun (copyIndex : Nat) => gapStart + copyIndex * oldPeriod ∈
          linearTwoGapStarts
            (expandedValues.filter (fun value => decide (¬ nextFilter ∣ value)))) =
      (Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter)).filter
        (fun (copyIndex : Nat) => ¬ nextFilter ∣ gapStart + copyIndex * oldPeriod ∧
          ¬ nextFilter ∣ gapStart + 2 + copyIndex * oldPeriod) := by
    apply Finset.filter_congr
    intro copyIndex copyIndexIsInRun
    rw [linear_two_gap_start_survives_divisibility_filter_iff
      expandedValues (gapStart + copyIndex * oldPeriod) nextFilter expandedValuesAreSeparated]
    simp only [everyCopiedGapOccurs copyIndex copyIndexIsInRun, true_and]
    rw [Nat.add_right_comm gapStart (copyIndex * oldPeriod) 2]
  rw [survivingCopiesAreExactlyEndpointSurvivors]
  exact surviving_copy_count_in_every_complete_run_is_filter_minus_two
    gapStart oldPeriod nextFilter firstCopyIndex periodIsCoprimeToFilter filterIsGreaterThanTwo

theorem distinct_surviving_copied_two_gap_starts_in_complete_run_number_filter_minus_two
    (expandedValues : List Nat) (gapStart oldPeriod nextFilter firstCopyIndex : Nat)
    [NeZero nextFilter]
    (expandedValuesAreSeparated : expandedValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue))
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsGreaterThanTwo : 2 < nextFilter)
    (everyCopiedGapOccurs : ∀ copyIndex ∈
      Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter),
        gapStart + copyIndex * oldPeriod ∈ linearTwoGapStarts expandedValues) :
    (((Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter)).filter
      (fun (copyIndex : Nat) => gapStart + copyIndex * oldPeriod ∈
        linearTwoGapStarts
          (expandedValues.filter (fun value => decide (¬ nextFilter ∣ value))))).image
            (fun (copyIndex : Nat) => gapStart + copyIndex * oldPeriod)).card = nextFilter - 2 := by
  have periodIsPositive : 0 < oldPeriod := by
    cases oldPeriod with
    | zero =>
      have filterEqualsOne : nextFilter = 1 :=
        (Nat.coprime_zero_left nextFilter).mp periodIsCoprimeToFilter
      omega
    | succ previousPeriod => exact Nat.succ_pos previousPeriod
  have copyIndexToGapStartIsInjective : Function.Injective
      (fun (copyIndex : Nat) => gapStart + copyIndex * oldPeriod) := by
    intro firstCopyIndex secondCopyIndex copiedStartsAreEqual
    exact Nat.mul_right_cancel periodIsPositive (Nat.add_left_cancel copiedStartsAreEqual)
  rw [Finset.card_image_of_injective _ copyIndexToGapStartIsInjective]
  exact surviving_copied_two_gap_indices_in_complete_run_number_filter_minus_two
    expandedValues gapStart oldPeriod nextFilter firstCopyIndex expandedValuesAreSeparated
    periodIsCoprimeToFilter filterIsGreaterThanTwo everyCopiedGapOccurs

theorem internal_two_gap_copy_occurs_in_concrete_expansion
    (originalValues : List Nat) (gapStart oldPeriod numberOfCopies copyIndex : Nat)
    (originalGapOccurs : gapStart ∈ linearTwoGapStarts originalValues)
    (copyIndexIsInRange : copyIndex < numberOfCopies) :
    gapStart + copyIndex * oldPeriod ∈
      linearTwoGapStarts (expandAcceptedValuesByPeriod originalValues oldPeriod numberOfCopies) := by
  let copiedValues := originalValues.map (fun value => value + copyIndex * oldPeriod)
  have copiedGapOccurs : gapStart + copyIndex * oldPeriod ∈ linearTwoGapStarts copiedValues :=
    translating_values_preserves_linear_two_gap_occurrence
      originalValues gapStart (copyIndex * oldPeriod) originalGapOccurs
  obtain ⟨valuesBeforeCopiedGap, valuesAfterCopiedGap, copiedBlockDecomposition⟩ :=
    linear_two_gap_start_has_adjacent_source_occurrence
      copiedValues (gapStart + copyIndex * oldPeriod) copiedGapOccurs
  have copiedPairOccursInBlock :
      [gapStart + copyIndex * oldPeriod, gapStart + copyIndex * oldPeriod + 2].IsInfix
        copiedValues := by
    refine ⟨valuesBeforeCopiedGap, valuesAfterCopiedGap, ?_⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using copiedBlockDecomposition.symm
  have copiedBlockOccursInBlockList : copiedValues ∈
      (List.range numberOfCopies).map (fun index =>
        originalValues.map (fun value => value + index * oldPeriod)) :=
    List.mem_map.mpr ⟨copyIndex, List.mem_range.mpr copyIndexIsInRange, rfl⟩
  have copiedBlockOccursInExpansion : copiedValues.IsInfix
      (expandAcceptedValuesByPeriod originalValues oldPeriod numberOfCopies) :=
    List.infix_of_mem_flatten copiedBlockOccursInBlockList
  have copiedPairOccursInExpansion := copiedPairOccursInBlock.trans copiedBlockOccursInExpansion
  obtain ⟨valuesBeforeCopiedPair, valuesAfterCopiedPair, expandedSourceDecomposition⟩ :=
    copiedPairOccursInExpansion
  apply (linear_two_gap_start_membership_iff_adjacent_source_occurrence
    (expandAcceptedValuesByPeriod originalValues oldPeriod numberOfCopies)
    (gapStart + copyIndex * oldPeriod)).mpr
  refine ⟨valuesBeforeCopiedPair, valuesAfterCopiedPair, ?_⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using expandedSourceDecomposition.symm

theorem expanding_strictly_increasing_values_below_period_preserves_strict_order
    (originalValues : List Nat) (oldPeriod numberOfCopies : Nat)
    (originalValuesStrictlyIncrease : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue < laterValue))
    (everyValueIsBelowPeriod : ∀ value ∈ originalValues, value < oldPeriod) :
    (expandAcceptedValuesByPeriod originalValues oldPeriod numberOfCopies).Pairwise
      (fun earlierValue laterValue => earlierValue < laterValue) := by
  unfold expandAcceptedValuesByPeriod
  apply List.pairwise_flatten.mpr
  constructor
  · intro copiedValues copiedValuesOccur
    obtain ⟨copyIndex, _, copiedValuesEqualTranslation⟩ := List.mem_map.mp copiedValuesOccur
    rw [← copiedValuesEqualTranslation]
    apply List.Pairwise.map (fun value => value + copyIndex * oldPeriod) ?_
      originalValuesStrictlyIncrease
    intro earlierValue laterValue earlierPrecedesLater
    change earlierValue + copyIndex * oldPeriod < laterValue + copyIndex * oldPeriod
    exact Nat.add_lt_add_right earlierPrecedesLater (copyIndex * oldPeriod)
  · apply List.Pairwise.map
      (fun copyIndex => originalValues.map (fun value => value + copyIndex * oldPeriod)) ?_
      List.pairwise_lt_range
    intro earlierCopyIndex laterCopyIndex earlierCopyPrecedesLater
    intro earlierCopiedValue earlierCopiedValueOccurs laterCopiedValue laterCopiedValueOccurs
    obtain ⟨earlierValue, earlierValueOccurs, earlierCopiedValueIsTranslation⟩ :=
      List.mem_map.mp earlierCopiedValueOccurs
    obtain ⟨laterValue, _, laterCopiedValueIsTranslation⟩ :=
      List.mem_map.mp laterCopiedValueOccurs
    rw [← earlierCopiedValueIsTranslation, ← laterCopiedValueIsTranslation]
    have earlierValueIsBelowPeriod := everyValueIsBelowPeriod earlierValue earlierValueOccurs
    have successivePeriodStartIsAtMostLaterStart :
        (earlierCopyIndex + 1) * oldPeriod ≤ laterCopyIndex * oldPeriod :=
      Nat.mul_le_mul_right oldPeriod (Nat.succ_le_of_lt earlierCopyPrecedesLater)
    rw [Nat.add_mul, Nat.one_mul] at successivePeriodStartIsAtMostLaterStart
    omega

theorem expanding_values_surviving_filter_two_by_even_period_preserves_filter_two_eligibility
    (originalValues : List Nat) (oldPeriod numberOfCopies : Nat)
    (everyOriginalValueSurvivesFilterTwo : ∀ value ∈ originalValues, ¬ 2 ∣ value)
    (periodIsEven : 2 ∣ oldPeriod) :
    ∀ value ∈ expandAcceptedValuesByPeriod originalValues oldPeriod numberOfCopies,
      ¬ 2 ∣ value := by
  intro expandedValue expandedValueOccurs
  obtain ⟨copiedValues, copiedValuesOccur, expandedValueOccursInCopy⟩ :=
    List.mem_flatten.mp expandedValueOccurs
  obtain ⟨copyIndex, _, copiedValuesAreTranslation⟩ := List.mem_map.mp copiedValuesOccur
  rw [← copiedValuesAreTranslation] at expandedValueOccursInCopy
  obtain ⟨originalValue, originalValueOccurs, expandedValueIsTranslation⟩ :=
    List.mem_map.mp expandedValueOccursInCopy
  rw [← expandedValueIsTranslation]
  intro expandedValueIsDivisibleByTwo
  have copyOffsetIsDivisibleByTwo : 2 ∣ copyIndex * oldPeriod :=
    Nat.dvd_mul_left_of_dvd periodIsEven copyIndex
  have originalValueIsDivisibleByTwo : 2 ∣ originalValue :=
    (Nat.dvd_add_iff_left copyOffsetIsDivisibleByTwo).mpr expandedValueIsDivisibleByTwo
  exact everyOriginalValueSurvivesFilterTwo originalValue originalValueOccurs
    originalValueIsDivisibleByTwo

theorem expanded_canonical_values_surviving_filter_two_are_separated
    (originalValues : List Nat) (oldPeriod numberOfCopies : Nat)
    (originalValuesStrictlyIncrease : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue < laterValue))
    (everyValueIsBelowPeriod : ∀ value ∈ originalValues, value < oldPeriod)
    (everyOriginalValueSurvivesFilterTwo : ∀ value ∈ originalValues, ¬ 2 ∣ value)
    (periodIsEven : 2 ∣ oldPeriod) :
    (expandAcceptedValuesByPeriod originalValues oldPeriod numberOfCopies).Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue) := by
  exact strictly_increasing_values_surviving_filter_two_are_separated
    (expandAcceptedValuesByPeriod originalValues oldPeriod numberOfCopies)
    (expanding_strictly_increasing_values_below_period_preserves_strict_order
      originalValues oldPeriod numberOfCopies originalValuesStrictlyIncrease everyValueIsBelowPeriod)
    (expanding_values_surviving_filter_two_by_even_period_preserves_filter_two_eligibility
      originalValues oldPeriod numberOfCopies everyOriginalValueSurvivesFilterTwo periodIsEven)

theorem concrete_expansion_of_internal_two_gap_has_filter_minus_two_surviving_starts
    (originalValues : List Nat) (gapStart oldPeriod nextFilter : Nat) [NeZero nextFilter]
    (originalValuesStrictlyIncrease : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue < laterValue))
    (everyValueIsBelowPeriod : ∀ value ∈ originalValues, value < oldPeriod)
    (everyOriginalValueSurvivesFilterTwo : ∀ value ∈ originalValues, ¬ 2 ∣ value)
    (periodIsEven : 2 ∣ oldPeriod)
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsGreaterThanTwo : 2 < nextFilter)
    (originalGapOccurs : gapStart ∈ linearTwoGapStarts originalValues) :
    (((Finset.range nextFilter).filter (fun (copyIndex : Nat) =>
      gapStart + copyIndex * oldPeriod ∈ linearTwoGapStarts
        ((expandAcceptedValuesByPeriod originalValues oldPeriod nextFilter).filter
          (fun value => decide (¬ nextFilter ∣ value))))).image
            (fun (copyIndex : Nat) => gapStart + copyIndex * oldPeriod)).card = nextFilter - 2 := by
  have expandedValuesAreSeparated := expanded_canonical_values_surviving_filter_two_are_separated
    originalValues oldPeriod nextFilter originalValuesStrictlyIncrease everyValueIsBelowPeriod
    everyOriginalValueSurvivesFilterTwo periodIsEven
  have everyCopiedGapOccurs : ∀ copyIndex ∈ Finset.Ico 0 (0 + nextFilter),
      gapStart + copyIndex * oldPeriod ∈
        linearTwoGapStarts (expandAcceptedValuesByPeriod originalValues oldPeriod nextFilter) := by
    intro copyIndex copyIndexIsInRun
    have copyIndexIsInRange : copyIndex < nextFilter := by
      simpa only [Nat.zero_add] using (Finset.mem_Ico.mp copyIndexIsInRun).2
    exact internal_two_gap_copy_occurs_in_concrete_expansion
      originalValues gapStart oldPeriod nextFilter copyIndex originalGapOccurs copyIndexIsInRange
  have survivingStartCount :=
    distinct_surviving_copied_two_gap_starts_in_complete_run_number_filter_minus_two
      (expandAcceptedValuesByPeriod originalValues oldPeriod nextFilter)
      gapStart oldPeriod nextFilter 0 expandedValuesAreSeparated
      periodIsCoprimeToFilter filterIsGreaterThanTwo everyCopiedGapOccurs
  simpa only [Nat.zero_add, Nat.Ico_zero_eq_range] using survivingStartCount

end PrimeNumbers
