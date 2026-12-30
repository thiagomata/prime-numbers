import PrimeNumbers.CyclicGapIsolation
import PrimeNumbers.GapFilterAdjacency

namespace PrimeNumbers

/--
Starts of actual two-gaps whose two endpoints lie inside the window
[windowLowerBound, windowUpperBound). Both endpoints are in the half-open
window, matching the square-safe window [Q, Q^2) when windowUpperBound is Q^2.
-/
def twoGapStartsInEligibleWindow
    (windowLowerBound windowUpperBound : Nat) (acceptedValues : List Nat) : List Nat :=
  (linearTwoGapStarts acceptedValues).filter
    (fun gapStart => decide (windowLowerBound ≤ gapStart ∧ gapStart + 2 < windowUpperBound))

/--
Accepted values inside [windowLowerBound, windowUpperBound) that the next
filter divides. These are the exact local strikes available to destroy a
two-gap whose endpoints both lie in that window.
-/
def acceptedValuesStruckInEligibleWindow
    (windowLowerBound windowUpperBound nextFilter : Nat) (acceptedValues : List Nat) : List Nat :=
  (acceptedValues.filter
    (fun value => decide (windowLowerBound ≤ value ∧ value < windowUpperBound))).filter
    (fun value => decide (nextFilter ∣ value))

/--
Restricting the scanner to the window commutes with divisibility filtering:
the post-filter window starts are exactly the pre-filter window starts whose two
endpoints are not divisible by nextFilter.
-/
theorem two_gap_starts_in_eligible_window_after_divisibility_filter
    (windowLowerBound windowUpperBound nextFilter : Nat)
    (originalValues : List Nat)
    (valuesAreSeparated : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue)) :
    twoGapStartsInEligibleWindow windowLowerBound windowUpperBound
        (originalValues.filter (fun value => decide (¬ nextFilter ∣ value))) =
      (twoGapStartsInEligibleWindow windowLowerBound windowUpperBound originalValues).filter
        (fun gapStart => decide (¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2)) := by
  unfold twoGapStartsInEligibleWindow
  rw [linear_two_gap_starts_after_divisibility_filter_equal_retained_original_starts
    originalValues nextFilter valuesAreSeparated, List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro gapStart _
  exact Bool.and_comm _ _

/-- A list of starts splits into those whose endpoints survive nextFilter and
those with at least one struck endpoint. -/
private theorem eligible_window_start_length_partition
    (starts : List Nat) (nextFilter : Nat) :
    starts.length =
      (starts.filter (fun gapStart =>
        decide (¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2))).length +
      (starts.filter (fun gapStart =>
        decide (nextFilter ∣ gapStart ∨ nextFilter ∣ gapStart + 2))).length := by
  induction starts with
  | nil => simp
  | cons gapStart remainingStarts lengthPartitionForRemainingStarts =>
      by_cases leftEndpointIsStruck : nextFilter ∣ gapStart
      · have endpointsDoNotSurvive :
            ¬ (¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2) := by
          intro endpointsSurvive
          exact endpointsSurvive.1 leftEndpointIsStruck
        have endpointIsStruck : nextFilter ∣ gapStart ∨ nextFilter ∣ gapStart + 2 :=
          Or.inl leftEndpointIsStruck
        simp [endpointsDoNotSurvive, endpointIsStruck, lengthPartitionForRemainingStarts,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · by_cases rightEndpointIsStruck : nextFilter ∣ gapStart + 2
        · have endpointsDoNotSurvive :
              ¬ (¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2) := by
            intro endpointsSurvive
            exact endpointsSurvive.2 rightEndpointIsStruck
          have endpointIsStruck : nextFilter ∣ gapStart ∨ nextFilter ∣ gapStart + 2 :=
            Or.inr rightEndpointIsStruck
          simp [endpointsDoNotSurvive, endpointIsStruck, lengthPartitionForRemainingStarts,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        · have endpointsSurvive : ¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2 :=
            ⟨leftEndpointIsStruck, rightEndpointIsStruck⟩
          have noEndpointIsStruck :
              ¬ (nextFilter ∣ gapStart ∨ nextFilter ∣ gapStart + 2) := by
            intro endpointIsStruck
            rcases endpointIsStruck with leftWasStruck | rightWasStruck
            · exact leftEndpointIsStruck leftWasStruck
            · exact rightEndpointIsStruck rightWasStruck
          simp [endpointsSurvive, noEndpointIsStruck, lengthPartitionForRemainingStarts,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/--
Actual finite-window deletion capacity after filters two and three. Every
destroyed two-gap with both endpoints in the window contains an accepted value
struck by the next filter inside that same window, and eligible two-gaps cannot
share an endpoint. Hence the old window count is at most the surviving window
count plus the local strikes. This proves no local abundance.
-/
theorem local_two_gap_window_deletion_capacity
    (windowLowerBound windowUpperBound nextFilter : Nat)
    (originalValues : List Nat)
    (valuesAreSeparated : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue))
    (everyAcceptedValueSurvivesFiltersTwoAndThree :
      ∀ value ∈ originalValues, SurvivesFiltersTwoAndThree value) :
    (twoGapStartsInEligibleWindow windowLowerBound windowUpperBound originalValues).length ≤
      (twoGapStartsInEligibleWindow windowLowerBound windowUpperBound
        (originalValues.filter (fun value => decide (¬ nextFilter ∣ value)))).length +
      (acceptedValuesStruckInEligibleWindow windowLowerBound windowUpperBound nextFilter
        originalValues).length := by
  let oldWindowGaps :=
    twoGapStartsInEligibleWindow windowLowerBound windowUpperBound originalValues
  let destroyedWindowGaps := oldWindowGaps.filter (fun gapStart =>
    decide (nextFilter ∣ gapStart ∨ nextFilter ∣ gapStart + 2))
  let struckWindowValues := acceptedValuesStruckInEligibleWindow
    windowLowerBound windowUpperBound nextFilter originalValues
  have survivingWindowGapsEqualOldWindowSurvivors :
      twoGapStartsInEligibleWindow windowLowerBound windowUpperBound
          (originalValues.filter (fun value => decide (¬ nextFilter ∣ value))) =
        oldWindowGaps.filter (fun gapStart =>
          decide (¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2)) := by
    simpa only [oldWindowGaps] using
      two_gap_starts_in_eligible_window_after_divisibility_filter
        windowLowerBound windowUpperBound nextFilter originalValues valuesAreSeparated
  have originalValuesStrictlyIncrease : originalValues.Pairwise
      (fun earlierValue laterValue => earlierValue < laterValue) :=
    valuesAreSeparated.imp (by
      intro earlierValue laterValue valuesAreAtLeastTwoApart
      omega)
  have oldWindowGapsAreDistinct : oldWindowGaps.Nodup := by
    have originalValuesAreDistinct : originalValues.Nodup :=
      List.Pairwise.nodup originalValuesStrictlyIncrease
    have linearStartsAreDistinct : (linearTwoGapStarts originalValues).Nodup :=
      List.Nodup.sublist
        (linear_two_gap_starts_form_sublist_of_accepted_values originalValues)
        originalValuesAreDistinct
    exact List.Nodup.filter _ linearStartsAreDistinct
  have destroyedStartsAreDistinct : destroyedWindowGaps.Nodup :=
    List.Nodup.filter _ oldWindowGapsAreDistinct
  have destroyedStartsHaveSurvivingEndpoints : ∀ gapStart ∈ destroyedWindowGaps,
      SurvivesFiltersTwoAndThree gapStart ∧ SurvivesFiltersTwoAndThree (gapStart + 2) := by
    intro gapStart gapStartWasDestroyed
    have gapStartIsInOldWindowGaps : gapStart ∈ oldWindowGaps :=
      (List.mem_filter.mp gapStartWasDestroyed).1
    have gapStartIsScanned : gapStart ∈ linearTwoGapStarts originalValues := by
      simpa only [oldWindowGaps, twoGapStartsInEligibleWindow] using
        (List.mem_filter.mp gapStartIsInOldWindowGaps).1
    have endpointsBelongToOriginalValues :
        gapStart ∈ originalValues ∧ gapStart + 2 ∈ originalValues :=
      (linear_two_gap_start_membership_iff_endpoints_in_separated_source
        originalValues gapStart valuesAreSeparated).mp gapStartIsScanned
    exact ⟨
      everyAcceptedValueSurvivesFiltersTwoAndThree gapStart endpointsBelongToOriginalValues.1,
      everyAcceptedValueSurvivesFiltersTwoAndThree (gapStart + 2) endpointsBelongToOriginalValues.2⟩
  have destroyedStartsHaveStruckWindowEndpoint : ∀ gapStart ∈ destroyedWindowGaps,
      gapStart ∈ struckWindowValues ∨ gapStart + 2 ∈ struckWindowValues := by
    intro gapStart gapStartWasDestroyed
    have gapStartIsInOldWindowGaps : gapStart ∈ oldWindowGaps :=
      (List.mem_filter.mp gapStartWasDestroyed).1
    have windowCondition : windowLowerBound ≤ gapStart ∧ gapStart + 2 < windowUpperBound := by
      simpa only [oldWindowGaps, twoGapStartsInEligibleWindow, decide_eq_true_eq] using
        (List.mem_filter.mp gapStartIsInOldWindowGaps).2
    have gapStartIsScanned : gapStart ∈ linearTwoGapStarts originalValues := by
      simpa only [oldWindowGaps, twoGapStartsInEligibleWindow] using
        (List.mem_filter.mp gapStartIsInOldWindowGaps).1
    have endpointsBelongToOriginalValues :
        gapStart ∈ originalValues ∧ gapStart + 2 ∈ originalValues :=
      (linear_two_gap_start_membership_iff_endpoints_in_separated_source
        originalValues gapStart valuesAreSeparated).mp gapStartIsScanned
    have endpointIsStruck : nextFilter ∣ gapStart ∨ nextFilter ∣ gapStart + 2 := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp gapStartWasDestroyed).2
    have leftEndpointIsInWindow :
        windowLowerBound ≤ gapStart ∧ gapStart < windowUpperBound := by
      omega
    have rightEndpointIsInWindow :
        windowLowerBound ≤ gapStart + 2 ∧ gapStart + 2 < windowUpperBound := by
      omega
    rcases endpointIsStruck with leftEndpointIsStruck | rightEndpointIsStruck
    · left
      simp only [struckWindowValues, acceptedValuesStruckInEligibleWindow,
        List.mem_filter, decide_eq_true_eq]
      exact ⟨⟨endpointsBelongToOriginalValues.1, leftEndpointIsInWindow⟩, leftEndpointIsStruck⟩
    · right
      simp only [struckWindowValues, acceptedValuesStruckInEligibleWindow,
        List.mem_filter, decide_eq_true_eq]
      exact ⟨⟨endpointsBelongToOriginalValues.2, rightEndpointIsInWindow⟩, rightEndpointIsStruck⟩
  have destroyedCountIsBoundedByStruckCount :
      destroyedWindowGaps.length ≤ struckWindowValues.length :=
    destroyed_two_gap_count_is_at_most_removed_value_count
      destroyedWindowGaps struckWindowValues destroyedStartsAreDistinct
      destroyedStartsHaveSurvivingEndpoints destroyedStartsHaveStruckWindowEndpoint
  have oldWindowLengthPartition : oldWindowGaps.length =
      (oldWindowGaps.filter (fun gapStart =>
        decide (¬ nextFilter ∣ gapStart ∧ ¬ nextFilter ∣ gapStart + 2))).length +
      destroyedWindowGaps.length :=
    eligible_window_start_length_partition oldWindowGaps nextFilter
  change oldWindowGaps.length ≤
      (twoGapStartsInEligibleWindow windowLowerBound windowUpperBound
        (originalValues.filter (fun value => decide (¬ nextFilter ∣ value)))).length +
      struckWindowValues.length
  rw [survivingWindowGapsEqualOldWindowSurvivors]
  omega

end PrimeNumbers
