import Init
import Mathlib.Data.List.Sort

namespace PrimeNumbers

def linearTwoGapStarts (acceptedValues : List Nat) : List Nat :=
  match acceptedValues with
  | [] => []
  | [_] => []
  | firstValue :: secondValue :: remainingValues =>
    if secondValue = firstValue + 2 then
      firstValue :: linearTwoGapStarts (secondValue :: remainingValues)
    else
      linearTwoGapStarts (secondValue :: remainingValues)

theorem filtering_preserves_two_gap_with_surviving_endpoints
    (valuesBeforeGap valuesAfterGap : List Nat) (gapStart : Nat) (keep : Nat → Bool)
    (leftEndpointSurvives : keep gapStart = true)
    (rightEndpointSurvives : keep (gapStart + 2) = true) :
    (valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap).filter keep =
      valuesBeforeGap.filter keep ++ gapStart :: (gapStart + 2) :: valuesAfterGap.filter keep := by
  simp only [List.filter_append, List.filter_cons_of_pos leftEndpointSurvives,
    List.filter_cons_of_pos rightEndpointSurvives]

theorem separated_values_between_two_gap_endpoints_are_empty
    (gapStart : Nat) (valuesBetweenEndpoints valuesAfterGap : List Nat)
    (valuesAreSeparated :
      (gapStart :: (valuesBetweenEndpoints ++ (gapStart + 2) :: valuesAfterGap)).Pairwise
        (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue)) :
    valuesBetweenEndpoints = [] := by
  cases valuesBetweenEndpoints with
  | nil => rfl
  | cons middleValue remainingValues =>
    have leftEndpointPrecedesMiddle : gapStart + 2 ≤ middleValue :=
      List.rel_of_pairwise_cons valuesAreSeparated (by simp)
    have middlePrecedesRightEndpoint : middleValue + 2 ≤ gapStart + 2 :=
      List.rel_of_pairwise_cons valuesAreSeparated.of_cons (by simp)
    omega

theorem two_gap_endpoints_in_separated_source_are_adjacent
    (originalValues : List Nat) (gapStart : Nat)
    (valuesAreSeparated : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue))
    (endpointsOccurInOrder : [gapStart, gapStart + 2].Sublist originalValues) :
    ∃ valuesBeforeGap valuesAfterGap,
      originalValues = valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap := by
  obtain ⟨firstSegment, secondSegment, sourceIsSegmentAppend,
      leftEndpointOccurs, rightEndpointSublist⟩ :=
    List.cons_sublist_iff.mp endpointsOccurInOrder
  obtain ⟨valuesBeforeGap, valuesAfterLeftInFirstSegment, firstSegmentDecomposition, _⟩ :=
    List.eq_append_cons_of_mem leftEndpointOccurs
  have rightEndpointOccurs : gapStart + 2 ∈ secondSegment :=
    rightEndpointSublist.subset (by simp)
  obtain ⟨valuesBeforeRightInSecondSegment, valuesAfterGap, secondSegmentDecomposition, _⟩ :=
    List.eq_append_cons_of_mem rightEndpointOccurs
  have sourceDecomposition : originalValues = valuesBeforeGap ++ gapStart ::
      ((valuesAfterLeftInFirstSegment ++ valuesBeforeRightInSecondSegment) ++
        (gapStart + 2) :: valuesAfterGap) := by
    rw [sourceIsSegmentAppend, firstSegmentDecomposition, secondSegmentDecomposition]
    simp only [List.append_assoc, List.cons_append]
  rw [sourceDecomposition] at valuesAreSeparated
  have gapSuffixIsSeparated := (List.pairwise_append.mp valuesAreSeparated).2.1
  have interveningValuesAreEmpty := separated_values_between_two_gap_endpoints_are_empty
    gapStart (valuesAfterLeftInFirstSegment ++ valuesBeforeRightInSecondSegment)
    valuesAfterGap gapSuffixIsSeparated
  refine ⟨valuesBeforeGap, valuesAfterGap, ?_⟩
  simpa only [interveningValuesAreEmpty, List.nil_append] using sourceDecomposition

theorem filtering_cannot_create_two_gap_in_separated_values
    (originalValues : List Nat) (gapStart : Nat) (keep : Nat → Bool)
    (filteredValuesBeforeGap filteredValuesAfterGap : List Nat)
    (valuesAreSeparated : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue))
    (filteredGapOccurs : originalValues.filter keep =
      filteredValuesBeforeGap ++ gapStart :: (gapStart + 2) :: filteredValuesAfterGap) :
    ∃ originalValuesBeforeGap originalValuesAfterGap,
      originalValues = originalValuesBeforeGap ++
        gapStart :: (gapStart + 2) :: originalValuesAfterGap := by
  have endpointsOccurInFilteredOrder :
      [gapStart, gapStart + 2].Sublist (originalValues.filter keep) := by
    rw [filteredGapOccurs]
    exact List.sublist_append_of_sublist_right
      (List.sublist_append_left [gapStart, gapStart + 2] filteredValuesAfterGap)
  have endpointsOccurInOriginalOrder : [gapStart, gapStart + 2].Sublist originalValues :=
    endpointsOccurInFilteredOrder.trans List.filter_sublist
  exact two_gap_endpoints_in_separated_source_are_adjacent
    originalValues gapStart valuesAreSeparated endpointsOccurInOriginalOrder

theorem two_gap_occurs_after_filtering_iff_original_gap_and_endpoints_survive
    (originalValues : List Nat) (gapStart : Nat) (keep : Nat → Bool)
    (valuesAreSeparated : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue)) :
    (∃ valuesBeforeGap valuesAfterGap, originalValues.filter keep =
      valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap) ↔
    (∃ valuesBeforeGap valuesAfterGap, originalValues =
      valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap) ∧
        keep gapStart = true ∧ keep (gapStart + 2) = true := by
  constructor
  · rintro ⟨filteredValuesBeforeGap, filteredValuesAfterGap, filteredGapOccurs⟩
    have originalGapOccurs := filtering_cannot_create_two_gap_in_separated_values
      originalValues gapStart keep filteredValuesBeforeGap filteredValuesAfterGap
      valuesAreSeparated filteredGapOccurs
    have leftEndpointOccursAfterFiltering : gapStart ∈ originalValues.filter keep := by
      rw [filteredGapOccurs]
      simp
    have rightEndpointOccursAfterFiltering : gapStart + 2 ∈ originalValues.filter keep := by
      rw [filteredGapOccurs]
      simp
    exact ⟨originalGapOccurs,
      (List.mem_filter.mp leftEndpointOccursAfterFiltering).2,
      (List.mem_filter.mp rightEndpointOccursAfterFiltering).2⟩
  · rintro ⟨⟨originalValuesBeforeGap, originalValuesAfterGap, originalGapOccurs⟩,
      leftEndpointSurvives, rightEndpointSurvives⟩
    refine ⟨originalValuesBeforeGap.filter keep, originalValuesAfterGap.filter keep, ?_⟩
    rw [originalGapOccurs]
    exact filtering_preserves_two_gap_with_surviving_endpoints
      originalValuesBeforeGap originalValuesAfterGap gapStart keep
      leftEndpointSurvives rightEndpointSurvives

theorem strictly_increasing_values_surviving_filter_two_are_separated
    (originalValues : List Nat)
    (valuesStrictlyIncrease : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue < laterValue))
    (everyValueSurvivesFilterTwo : ∀ value ∈ originalValues, ¬ 2 ∣ value) :
    originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue) := by
  apply List.Pairwise.imp_of_mem ?_ valuesStrictlyIncrease
  intro earlierValue laterValue earlierValueOccurs laterValueOccurs earlierPrecedesLater
  have earlierValueIsNotDivisibleByTwo :=
    everyValueSurvivesFilterTwo earlierValue earlierValueOccurs
  have laterValueIsNotDivisibleByTwo :=
    everyValueSurvivesFilterTwo laterValue laterValueOccurs
  simp only [Nat.dvd_iff_mod_eq_zero] at earlierValueIsNotDivisibleByTwo laterValueIsNotDivisibleByTwo
  omega

theorem two_gap_occurs_after_divisibility_filter_iff_original_gap_and_neither_endpoint_is_divisible
    (originalValues : List Nat) (gapStart nextFilter : Nat)
    (valuesAreSeparated : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue)) :
    (∃ valuesBeforeGap valuesAfterGap,
      originalValues.filter (fun value => decide (¬ nextFilter ∣ value)) =
        valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap) ↔
    (∃ valuesBeforeGap valuesAfterGap, originalValues =
      valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap) ∧
        ¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2 := by
  simpa only [decide_eq_true_eq] using
    (two_gap_occurs_after_filtering_iff_original_gap_and_endpoints_survive
      originalValues gapStart (fun value => decide (¬ nextFilter ∣ value)) valuesAreSeparated)

theorem linear_two_gap_starts_form_sublist_of_accepted_values
    (acceptedValues : List Nat) :
    (linearTwoGapStarts acceptedValues).Sublist acceptedValues := by
  induction acceptedValues with
  | nil => simp [linearTwoGapStarts]
  | cons firstValue remainingValues tailStartsFormSublist =>
    cases remainingValues with
    | nil => simp [linearTwoGapStarts]
    | cons secondValue remainingValues =>
      change (if secondValue = firstValue + 2 then
        firstValue :: linearTwoGapStarts (secondValue :: remainingValues)
      else linearTwoGapStarts (secondValue :: remainingValues)).Sublist
        (firstValue :: secondValue :: remainingValues)
      split
      · exact tailStartsFormSublist.cons₂ firstValue
      · exact tailStartsFormSublist.cons firstValue

theorem linear_two_gap_starts_are_preserved_when_prepending_a_value
    (acceptedValues : List Nat) (prependedValue : Nat) :
    (linearTwoGapStarts acceptedValues).Sublist
      (linearTwoGapStarts (prependedValue :: acceptedValues)) := by
  cases acceptedValues with
  | nil => simp [linearTwoGapStarts]
  | cons firstValue remainingValues =>
    change (linearTwoGapStarts (firstValue :: remainingValues)).Sublist
      (if firstValue = prependedValue + 2 then
        prependedValue :: linearTwoGapStarts (firstValue :: remainingValues)
      else linearTwoGapStarts (firstValue :: remainingValues))
    split
    · exact (List.Sublist.refl _).cons prependedValue
    · exact List.Sublist.refl _

theorem start_of_adjacent_two_gap_occurs_in_linear_two_gap_starts
    (valuesBeforeGap valuesAfterGap : List Nat) (gapStart : Nat) :
    gapStart ∈ linearTwoGapStarts
      (valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap) := by
  induction valuesBeforeGap with
  | nil => simp [linearTwoGapStarts]
  | cons firstValue valuesBeforeGap gapOccursAfterRemainingPrefix =>
    exact (linear_two_gap_starts_are_preserved_when_prepending_a_value
      (valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap) firstValue).subset
        gapOccursAfterRemainingPrefix

theorem linear_two_gap_start_has_adjacent_source_occurrence
    (acceptedValues : List Nat) (gapStart : Nat) :
    gapStart ∈ linearTwoGapStarts acceptedValues →
      ∃ valuesBeforeGap valuesAfterGap,
        acceptedValues = valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap := by
  induction acceptedValues with
  | nil =>
    intro gapStartOccurs
    simp [linearTwoGapStarts] at gapStartOccurs
  | cons firstValue remainingValues tailMembershipGivesOccurrence =>
    intro gapStartOccurs
    cases remainingValues with
    | nil => simp [linearTwoGapStarts] at gapStartOccurs
    | cons secondValue remainingValues =>
      have tailMembershipGivesSourceOccurrence
          (gapStartOccursInTail : gapStart ∈ linearTwoGapStarts (secondValue :: remainingValues)) :
          ∃ valuesBeforeGap valuesAfterGap,
            firstValue :: secondValue :: remainingValues =
              valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap := by
        obtain ⟨valuesBeforeGap, valuesAfterGap, tailDecomposition⟩ :=
          tailMembershipGivesOccurrence gapStartOccursInTail
        refine ⟨firstValue :: valuesBeforeGap, valuesAfterGap, ?_⟩
        simpa only [List.cons_append] using
          congrArg (fun values : List Nat => firstValue :: values) tailDecomposition
      change gapStart ∈ (if secondValue = firstValue + 2 then
        firstValue :: linearTwoGapStarts (secondValue :: remainingValues)
      else linearTwoGapStarts (secondValue :: remainingValues)) at gapStartOccurs
      by_cases firstPairIsTwoGap : secondValue = firstValue + 2
      · rw [if_pos firstPairIsTwoGap] at gapStartOccurs
        rcases List.mem_cons.mp gapStartOccurs with gapStartIsFirstValue | gapStartOccursInTail
        · refine ⟨[], remainingValues, ?_⟩
          simp only [List.nil_append]
          rw [gapStartIsFirstValue, firstPairIsTwoGap]
        · exact tailMembershipGivesSourceOccurrence gapStartOccursInTail
      · rw [if_neg firstPairIsTwoGap] at gapStartOccurs
        exact tailMembershipGivesSourceOccurrence gapStartOccurs

theorem linear_two_gap_start_membership_iff_adjacent_source_occurrence
    (acceptedValues : List Nat) (gapStart : Nat) :
    gapStart ∈ linearTwoGapStarts acceptedValues ↔
      ∃ valuesBeforeGap valuesAfterGap,
        acceptedValues = valuesBeforeGap ++ gapStart :: (gapStart + 2) :: valuesAfterGap := by
  constructor
  · exact linear_two_gap_start_has_adjacent_source_occurrence acceptedValues gapStart
  · rintro ⟨valuesBeforeGap, valuesAfterGap, sourceDecomposition⟩
    rw [sourceDecomposition]
    exact start_of_adjacent_two_gap_occurs_in_linear_two_gap_starts
      valuesBeforeGap valuesAfterGap gapStart

theorem linear_two_gap_start_membership_iff_endpoints_in_separated_source
    (acceptedValues : List Nat) (gapStart : Nat)
    (valuesAreSeparated : acceptedValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue)) :
    gapStart ∈ linearTwoGapStarts acceptedValues ↔
      gapStart ∈ acceptedValues ∧ gapStart + 2 ∈ acceptedValues := by
  constructor
  · intro gapStartIsScanned
    obtain ⟨valuesBeforeGap, valuesAfterGap, sourceDecomposition⟩ :=
      linear_two_gap_start_has_adjacent_source_occurrence acceptedValues gapStart gapStartIsScanned
    rw [sourceDecomposition]
    simp
  · rintro ⟨leftEndpointOccurs, rightEndpointOccurs⟩
    obtain ⟨valuesBeforeLeft, valuesAfterLeft, sourceDecomposition, _⟩ :=
      List.eq_append_cons_of_mem leftEndpointOccurs
    have decomposedValuesAreSeparated := valuesAreSeparated
    rw [sourceDecomposition] at decomposedValuesAreSeparated
    have rightEndpointOccursAfterLeft : gapStart + 2 ∈ valuesAfterLeft := by
      have rightEndpointInDecomposition := rightEndpointOccurs
      rw [sourceDecomposition] at rightEndpointInDecomposition
      rcases List.mem_append.mp rightEndpointInDecomposition with
        rightEndpointOccursBeforeLeft | rightEndpointOccursAtOrAfterLeft
      · have crossSeparation := (List.pairwise_append.mp decomposedValuesAreSeparated).2.2
        have impossibleSeparation : gapStart + 2 + 2 ≤ gapStart :=
          crossSeparation (gapStart + 2) rightEndpointOccursBeforeLeft gapStart (by simp)
        omega
      · rcases List.mem_cons.mp rightEndpointOccursAtOrAfterLeft with
          rightEndpointEqualsLeft | rightEndpointOccursAfterLeft
        · omega
        · exact rightEndpointOccursAfterLeft
    have endpointsOccurInOrder : [gapStart, gapStart + 2].Sublist acceptedValues := by
      refine List.cons_sublist_iff.mpr
        ⟨valuesBeforeLeft ++ [gapStart], valuesAfterLeft, ?_, by simp, ?_⟩
      · simpa only [List.append_assoc, List.cons_append, List.nil_append]
          using sourceDecomposition
      · exact List.singleton_sublist.mpr rightEndpointOccursAfterLeft
    exact (linear_two_gap_start_membership_iff_adjacent_source_occurrence acceptedValues gapStart).mpr
      (two_gap_endpoints_in_separated_source_are_adjacent
        acceptedValues gapStart valuesAreSeparated endpointsOccurInOrder)

theorem linear_two_gap_start_survives_divisibility_filter_iff
    (originalValues : List Nat) (gapStart nextFilter : Nat)
    (valuesAreSeparated : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue)) :
    gapStart ∈ linearTwoGapStarts
      (originalValues.filter (fun value => decide (¬ nextFilter ∣ value))) ↔
    gapStart ∈ linearTwoGapStarts originalValues ∧
      ¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2 := by
  rw [linear_two_gap_start_membership_iff_adjacent_source_occurrence,
    two_gap_occurs_after_divisibility_filter_iff_original_gap_and_neither_endpoint_is_divisible
      originalValues gapStart nextFilter valuesAreSeparated,
    ← linear_two_gap_start_membership_iff_adjacent_source_occurrence]

theorem linear_two_gap_starts_after_divisibility_filter_equal_retained_original_starts
    (originalValues : List Nat) (nextFilter : Nat)
    (valuesAreSeparated : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue)) :
    linearTwoGapStarts (originalValues.filter (fun value => decide (¬ nextFilter ∣ value))) =
      (linearTwoGapStarts originalValues).filter
        (fun gapStart => decide (¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2)) := by
  have originalValuesStrictlyIncrease : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue < laterValue) :=
    valuesAreSeparated.imp (by
      intro earlierValue laterValue valuesAreAtLeastTwoApart
      omega)
  have originalStartsStrictlyIncrease : (linearTwoGapStarts originalValues).Pairwise
      (fun earlierValue laterValue => earlierValue < laterValue) :=
    List.Pairwise.sublist (linear_two_gap_starts_form_sublist_of_accepted_values originalValues)
      originalValuesStrictlyIncrease
  have filteredValuesStrictlyIncrease := List.Pairwise.filter
    (fun value => decide (¬ nextFilter ∣ value)) originalValuesStrictlyIncrease
  have filteredStartsStrictlyIncrease := List.Pairwise.sublist
    (linear_two_gap_starts_form_sublist_of_accepted_values
      (originalValues.filter (fun value => decide (¬ nextFilter ∣ value))))
    filteredValuesStrictlyIncrease
  have retainedOriginalStartsStrictlyIncrease := List.Pairwise.filter
    (fun gapStart => decide (¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2))
    originalStartsStrictlyIncrease
  apply List.Sorted.eq_of_mem_iff
    (r := fun earlierValue laterValue : Nat => earlierValue < laterValue)
    filteredStartsStrictlyIncrease retainedOriginalStartsStrictlyIncrease
  intro gapStart
  rw [linear_two_gap_start_survives_divisibility_filter_iff
    originalValues gapStart nextFilter valuesAreSeparated]
  simp only [List.mem_filter, decide_eq_true_eq]

theorem translating_values_preserves_linear_two_gap_occurrence
    (originalValues : List Nat) (gapStart translation : Nat)
    (gapOccurs : gapStart ∈ linearTwoGapStarts originalValues) :
    gapStart + translation ∈
      linearTwoGapStarts (originalValues.map (fun value => value + translation)) := by
  obtain ⟨valuesBeforeGap, valuesAfterGap, sourceDecomposition⟩ :=
    linear_two_gap_start_has_adjacent_source_occurrence originalValues gapStart gapOccurs
  rw [sourceDecomposition, List.map_append, List.map_cons, List.map_cons]
  have translatedRightEndpoint : gapStart + 2 + translation = gapStart + translation + 2 :=
    Nat.add_right_comm gapStart 2 translation
  rw [translatedRightEndpoint]
  exact start_of_adjacent_two_gap_occurs_in_linear_two_gap_starts
    (valuesBeforeGap.map (fun value => value + translation))
    (valuesAfterGap.map (fun value => value + translation)) (gapStart + translation)

end PrimeNumbers
