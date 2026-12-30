import Init

namespace PrimeNumbers

/-- Selected edges are disjoint path positions because selecting a pair consumes both endpoints. -/
inductive QualifyingPathMatching (distanceThreshold : Nat) : List Nat → Nat → Prop where
  | emptyPath : QualifyingPathMatching distanceThreshold [] 0
  | skipFirstStart (firstGapStart : Nat) {remainingGapStarts : List Nat} {matchingSize : Nat}
      (remainingMatching : QualifyingPathMatching distanceThreshold remainingGapStarts matchingSize) :
      QualifyingPathMatching distanceThreshold (firstGapStart :: remainingGapStarts) matchingSize
  | selectFirstAdjacentPair (firstGapStart secondGapStart : Nat)
      {remainingGapStarts : List Nat} {remainingMatchingSize : Nat}
      (firstPairQualifies : secondGapStart - firstGapStart < distanceThreshold)
      (remainingMatching :
        QualifyingPathMatching distanceThreshold remainingGapStarts remainingMatchingSize) :
      QualifyingPathMatching distanceThreshold
        (firstGapStart :: secondGapStart :: remainingGapStarts) (remainingMatchingSize + 1)

def maximumClosePairMatchingSize (gapStarts : List Nat) (distanceThreshold : Nat) : Nat :=
  match gapStarts with
  | [] => 0
  | [_] => 0
  | firstGapStart :: secondGapStart :: remainingGapStarts =>
    if secondGapStart - firstGapStart < distanceThreshold then
      max (maximumClosePairMatchingSize remainingGapStarts distanceThreshold + 1)
        (maximumClosePairMatchingSize (secondGapStart :: remainingGapStarts) distanceThreshold)
    else
      maximumClosePairMatchingSize (secondGapStart :: remainingGapStarts) distanceThreshold

theorem prepending_gap_start_does_not_decrease_maximum_matching_size
    (existingGapStarts : List Nat) (prependedGapStart distanceThreshold : Nat) :
    maximumClosePairMatchingSize existingGapStarts distanceThreshold ≤
      maximumClosePairMatchingSize (prependedGapStart :: existingGapStarts) distanceThreshold := by
  cases existingGapStarts with
  | nil => simp [maximumClosePairMatchingSize]
  | cons nextGapStart remainingGapStarts =>
    change maximumClosePairMatchingSize (nextGapStart :: remainingGapStarts) distanceThreshold ≤
      if nextGapStart - prependedGapStart < distanceThreshold then
        max (maximumClosePairMatchingSize remainingGapStarts distanceThreshold + 1)
          (maximumClosePairMatchingSize (nextGapStart :: remainingGapStarts) distanceThreshold)
      else maximumClosePairMatchingSize (nextGapStart :: remainingGapStarts) distanceThreshold
    split
    · exact Nat.le_max_right _ _
    · exact Nat.le_refl _

theorem every_qualifying_path_matching_is_bounded_by_computed_maximum
    {distanceThreshold matchingSize : Nat} {gapStarts : List Nat}
    (matching : QualifyingPathMatching distanceThreshold gapStarts matchingSize) :
    matchingSize ≤ maximumClosePairMatchingSize gapStarts distanceThreshold := by
  induction matching with
  | emptyPath => simp [maximumClosePairMatchingSize]
  | @skipFirstStart firstGapStart remainingGapStarts matchingSize
      remainingMatching remainingMatchingRespectsMaximum =>
    exact Nat.le_trans remainingMatchingRespectsMaximum
      (prepending_gap_start_does_not_decrease_maximum_matching_size
        remainingGapStarts firstGapStart distanceThreshold)
  | @selectFirstAdjacentPair firstGapStart secondGapStart remainingGapStarts remainingMatchingSize
      firstPairQualifies remainingMatching remainingMatchingRespectsMaximum =>
    change remainingMatchingSize + 1 ≤
      if secondGapStart - firstGapStart < distanceThreshold then
        max (maximumClosePairMatchingSize remainingGapStarts distanceThreshold + 1)
          (maximumClosePairMatchingSize (secondGapStart :: remainingGapStarts) distanceThreshold)
      else maximumClosePairMatchingSize (secondGapStart :: remainingGapStarts) distanceThreshold
    rw [if_pos firstPairQualifies]
    exact Nat.le_trans (Nat.add_le_add_right remainingMatchingRespectsMaximum 1)
      (Nat.le_max_left _ _)

theorem computed_maximum_matching_size_has_a_qualifying_path_matching
    (gapStarts : List Nat) (distanceThreshold : Nat) :
    QualifyingPathMatching distanceThreshold gapStarts
      (maximumClosePairMatchingSize gapStarts distanceThreshold) := by
  cases gapStarts with
  | nil => exact QualifyingPathMatching.emptyPath
  | cons firstGapStart remainingGapStarts =>
    cases remainingGapStarts with
    | nil =>
      exact QualifyingPathMatching.skipFirstStart firstGapStart QualifyingPathMatching.emptyPath
    | cons secondGapStart finalGapStarts =>
      have matchingWhenSkippingFirstStart :=
        computed_maximum_matching_size_has_a_qualifying_path_matching
          (secondGapStart :: finalGapStarts) distanceThreshold
      change QualifyingPathMatching distanceThreshold
        (firstGapStart :: secondGapStart :: finalGapStarts)
        (if secondGapStart - firstGapStart < distanceThreshold then
          max (maximumClosePairMatchingSize finalGapStarts distanceThreshold + 1)
            (maximumClosePairMatchingSize (secondGapStart :: finalGapStarts) distanceThreshold)
        else maximumClosePairMatchingSize (secondGapStart :: finalGapStarts) distanceThreshold)
      by_cases firstPairQualifies : secondGapStart - firstGapStart < distanceThreshold
      · rw [if_pos firstPairQualifies]
        have matchingAfterSelectingFirstPair :=
          computed_maximum_matching_size_has_a_qualifying_path_matching
            finalGapStarts distanceThreshold
        by_cases selectingFirstPairIsAtLeastAsLarge :
            maximumClosePairMatchingSize (secondGapStart :: finalGapStarts) distanceThreshold ≤
              maximumClosePairMatchingSize finalGapStarts distanceThreshold + 1
        · rw [Nat.max_eq_left selectingFirstPairIsAtLeastAsLarge]
          exact QualifyingPathMatching.selectFirstAdjacentPair firstGapStart secondGapStart
            firstPairQualifies matchingAfterSelectingFirstPair
        · have skippingFirstStartIsAtLeastAsLarge :
              maximumClosePairMatchingSize finalGapStarts distanceThreshold + 1 ≤
                maximumClosePairMatchingSize (secondGapStart :: finalGapStarts) distanceThreshold := by
            omega
          rw [Nat.max_eq_right skippingFirstStartIsAtLeastAsLarge]
          exact QualifyingPathMatching.skipFirstStart firstGapStart matchingWhenSkippingFirstStart
      · rw [if_neg firstPairQualifies]
        exact QualifyingPathMatching.skipFirstStart firstGapStart matchingWhenSkippingFirstStart
termination_by gapStarts.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    omega

theorem prepending_gap_start_increases_maximum_matching_size_by_at_most_one
    (existingGapStarts : List Nat) (prependedGapStart distanceThreshold : Nat) :
    maximumClosePairMatchingSize (prependedGapStart :: existingGapStarts) distanceThreshold ≤
      maximumClosePairMatchingSize existingGapStarts distanceThreshold + 1 := by
  cases existingGapStarts with
  | nil => simp [maximumClosePairMatchingSize]
  | cons nextGapStart remainingGapStarts =>
    have remainingMatchingFitsExistingMatching :=
      prepending_gap_start_does_not_decrease_maximum_matching_size
        remainingGapStarts nextGapStart distanceThreshold
    change
      (if nextGapStart - prependedGapStart < distanceThreshold then
        max (maximumClosePairMatchingSize remainingGapStarts distanceThreshold + 1)
          (maximumClosePairMatchingSize (nextGapStart :: remainingGapStarts) distanceThreshold)
      else maximumClosePairMatchingSize (nextGapStart :: remainingGapStarts) distanceThreshold) ≤
        maximumClosePairMatchingSize (nextGapStart :: remainingGapStarts) distanceThreshold + 1
    split
    · apply Nat.max_le_of_le_of_le
      · exact Nat.add_le_add_right remainingMatchingFitsExistingMatching 1
      · omega
    · omega

theorem removing_one_gap_start_loses_at_most_one_matching_pair
    (commonPrefix remainingSuffix : List Nat) (removedGapStart distanceThreshold : Nat) :
    maximumClosePairMatchingSize
        (commonPrefix ++ removedGapStart :: remainingSuffix) distanceThreshold ≤
      maximumClosePairMatchingSize (commonPrefix ++ remainingSuffix) distanceThreshold + 1 := by
  cases commonPrefix with
  | nil =>
    simpa only [List.nil_append] using
      prepending_gap_start_increases_maximum_matching_size_by_at_most_one
        remainingSuffix removedGapStart distanceThreshold
  | cons firstPrefixStart remainingPrefix =>
    cases remainingPrefix with
    | nil =>
      have removedStartAddsAtMostOnePair :=
        prepending_gap_start_increases_maximum_matching_size_by_at_most_one
          remainingSuffix removedGapStart distanceThreshold
      have suffixMatchingFitsRetainedMatching :=
        prepending_gap_start_does_not_decrease_maximum_matching_size
          remainingSuffix firstPrefixStart distanceThreshold
      simp only [List.cons_append, List.nil_append]
      change
        (if removedGapStart - firstPrefixStart < distanceThreshold then
          max (maximumClosePairMatchingSize remainingSuffix distanceThreshold + 1)
            (maximumClosePairMatchingSize (removedGapStart :: remainingSuffix) distanceThreshold)
        else maximumClosePairMatchingSize (removedGapStart :: remainingSuffix) distanceThreshold) ≤
          maximumClosePairMatchingSize (firstPrefixStart :: remainingSuffix) distanceThreshold + 1
      split
      · apply Nat.max_le_of_le_of_le
        · omega
        · omega
      · omega
    | cons secondPrefixStart finalPrefix =>
      have skippingFirstStartRespectsRemovalBound :=
        removing_one_gap_start_loses_at_most_one_matching_pair
          (secondPrefixStart :: finalPrefix) remainingSuffix removedGapStart distanceThreshold
      have selectingFirstPairRespectsRemovalBound :=
        removing_one_gap_start_loses_at_most_one_matching_pair
          finalPrefix remainingSuffix removedGapStart distanceThreshold
      simp only [List.cons_append] at skippingFirstStartRespectsRemovalBound ⊢
      change
        (if secondPrefixStart - firstPrefixStart < distanceThreshold then
          max (maximumClosePairMatchingSize
              (finalPrefix ++ removedGapStart :: remainingSuffix) distanceThreshold + 1)
            (maximumClosePairMatchingSize
              (secondPrefixStart :: (finalPrefix ++ removedGapStart :: remainingSuffix)) distanceThreshold)
        else maximumClosePairMatchingSize
          (secondPrefixStart :: (finalPrefix ++ removedGapStart :: remainingSuffix)) distanceThreshold) ≤
          (if secondPrefixStart - firstPrefixStart < distanceThreshold then
            max (maximumClosePairMatchingSize (finalPrefix ++ remainingSuffix) distanceThreshold + 1)
              (maximumClosePairMatchingSize
                (secondPrefixStart :: (finalPrefix ++ remainingSuffix)) distanceThreshold)
          else maximumClosePairMatchingSize
            (secondPrefixStart :: (finalPrefix ++ remainingSuffix)) distanceThreshold) + 1
      by_cases firstPairQualifies : secondPrefixStart - firstPrefixStart < distanceThreshold
      · simp only [if_pos firstPairQualifies]
        have selectedRetainedMatchingFitsRetainedMaximum :=
          Nat.le_max_left
            (maximumClosePairMatchingSize (finalPrefix ++ remainingSuffix) distanceThreshold + 1)
            (maximumClosePairMatchingSize
              (secondPrefixStart :: (finalPrefix ++ remainingSuffix)) distanceThreshold)
        have skippedRetainedMatchingFitsRetainedMaximum :=
          Nat.le_max_right
            (maximumClosePairMatchingSize (finalPrefix ++ remainingSuffix) distanceThreshold + 1)
            (maximumClosePairMatchingSize
              (secondPrefixStart :: (finalPrefix ++ remainingSuffix)) distanceThreshold)
        apply Nat.max_le_of_le_of_le
        · omega
        · omega
      · simp only [if_neg firstPairQualifies]
        exact skippingFirstStartRespectsRemovalBound
termination_by commonPrefix.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    omega

theorem ordered_subsequence_maximum_matching_loss_is_bounded_with_any_common_prefix
    {originalGapStarts retainedGapStarts : List Nat}
    (retainedStartsFormOrderedSubsequence : retainedGapStarts.Sublist originalGapStarts)
    (distanceThreshold : Nat) :
    ∀ commonPrefix : List Nat,
      maximumClosePairMatchingSize (commonPrefix ++ originalGapStarts) distanceThreshold ≤
        maximumClosePairMatchingSize (commonPrefix ++ retainedGapStarts) distanceThreshold +
          (originalGapStarts.length - retainedGapStarts.length) := by
  induction retainedStartsFormOrderedSubsequence with
  | slnil =>
    intro commonPrefix
    simp
  | @cons retainedGapStarts remainingOriginalGapStarts removedGapStart
      remainingSubsequence remainingSubsequenceRespectsBound =>
    intro commonPrefix
    have retainedLengthDoesNotExceedRemainingLength := remainingSubsequence.length_le
    have removingThisStartLosesAtMostOnePair :=
      removing_one_gap_start_loses_at_most_one_matching_pair
        commonPrefix remainingOriginalGapStarts removedGapStart distanceThreshold
    have remainingRemovalBound := remainingSubsequenceRespectsBound commonPrefix
    simp only [List.length_cons]
    omega
  | @cons₂ retainedGapStarts remainingOriginalGapStarts keptGapStart
      remainingSubsequence remainingSubsequenceRespectsBound =>
    intro commonPrefix
    have boundWithKeptStartInPrefix :=
      remainingSubsequenceRespectsBound (commonPrefix ++ [keptGapStart])
    simpa only [List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_sub_add_right] using boundWithKeptStartInPrefix

theorem qualifying_path_matching_survives_threshold_increase
    {originalDistanceThreshold nextDistanceThreshold matchingSize : Nat}
    {gapStarts : List Nat}
    (matching : QualifyingPathMatching originalDistanceThreshold gapStarts matchingSize)
    (distanceThresholdDoesNotDecrease : originalDistanceThreshold ≤ nextDistanceThreshold) :
    QualifyingPathMatching nextDistanceThreshold gapStarts matchingSize := by
  induction matching with
  | emptyPath => exact QualifyingPathMatching.emptyPath
  | @skipFirstStart firstGapStart remainingGapStarts matchingSize
      remainingMatching remainingMatchingStillQualifies =>
    exact QualifyingPathMatching.skipFirstStart firstGapStart remainingMatchingStillQualifies
  | @selectFirstAdjacentPair firstGapStart secondGapStart remainingGapStarts remainingMatchingSize
      firstPairQualifiedBefore remainingMatching remainingMatchingStillQualifies =>
    have firstPairQualifiesAfter : secondGapStart - firstGapStart < nextDistanceThreshold :=
      Nat.lt_of_lt_of_le firstPairQualifiedBefore distanceThresholdDoesNotDecrease
    exact QualifyingPathMatching.selectFirstAdjacentPair firstGapStart secondGapStart
      firstPairQualifiesAfter remainingMatchingStillQualifies

theorem increasing_distance_threshold_does_not_decrease_maximum_matching_size
    (gapStarts : List Nat) (originalDistanceThreshold nextDistanceThreshold : Nat)
    (distanceThresholdDoesNotDecrease : originalDistanceThreshold ≤ nextDistanceThreshold) :
    maximumClosePairMatchingSize gapStarts originalDistanceThreshold ≤
      maximumClosePairMatchingSize gapStarts nextDistanceThreshold := by
  have originalMaximumHasMatching :=
    computed_maximum_matching_size_has_a_qualifying_path_matching
      gapStarts originalDistanceThreshold
  have originalMaximumStillQualifies :=
    qualifying_path_matching_survives_threshold_increase
      originalMaximumHasMatching distanceThresholdDoesNotDecrease
  exact every_qualifying_path_matching_is_bounded_by_computed_maximum
    originalMaximumStillQualifies

theorem removing_starts_loses_at_most_one_matching_pair_per_removed_start
    (originalGapStarts retainedGapStarts : List Nat)
    (originalDistanceThreshold nextDistanceThreshold : Nat)
    (retainedStartsFormOrderedSubsequence : retainedGapStarts.Sublist originalGapStarts)
    (distanceThresholdDoesNotDecrease : originalDistanceThreshold ≤ nextDistanceThreshold) :
    maximumClosePairMatchingSize originalGapStarts originalDistanceThreshold ≤
      maximumClosePairMatchingSize retainedGapStarts nextDistanceThreshold +
        (originalGapStarts.length - retainedGapStarts.length) := by
  have fixedThresholdRemovalBound :
      maximumClosePairMatchingSize originalGapStarts originalDistanceThreshold ≤
        maximumClosePairMatchingSize retainedGapStarts originalDistanceThreshold +
          (originalGapStarts.length - retainedGapStarts.length) := by
    simpa only [List.nil_append] using
      ordered_subsequence_maximum_matching_loss_is_bounded_with_any_common_prefix
        retainedStartsFormOrderedSubsequence originalDistanceThreshold []
  have retainedMaximumRespectsThresholdIncrease :=
    increasing_distance_threshold_does_not_decrease_maximum_matching_size
      retainedGapStarts originalDistanceThreshold nextDistanceThreshold
      distanceThresholdDoesNotDecrease
  omega

theorem retained_maximum_matching_size_is_at_least_original_size_minus_removed_count
    (originalGapStarts retainedGapStarts : List Nat)
    (originalDistanceThreshold nextDistanceThreshold : Nat)
    (retainedStartsFormOrderedSubsequence : retainedGapStarts.Sublist originalGapStarts)
    (distanceThresholdDoesNotDecrease : originalDistanceThreshold ≤ nextDistanceThreshold) :
    maximumClosePairMatchingSize originalGapStarts originalDistanceThreshold -
        (originalGapStarts.length - retainedGapStarts.length) ≤
      maximumClosePairMatchingSize retainedGapStarts nextDistanceThreshold := by
  have additiveRemovalBound :=
    removing_starts_loses_at_most_one_matching_pair_per_removed_start
      originalGapStarts retainedGapStarts originalDistanceThreshold nextDistanceThreshold
      retainedStartsFormOrderedSubsequence distanceThresholdDoesNotDecrease
  omega

theorem filtering_gap_starts_loses_at_most_one_matching_pair_per_removed_start
    (originalGapStarts : List Nat) (keepGapStart : Nat → Bool)
    (originalDistanceThreshold nextDistanceThreshold : Nat)
    (distanceThresholdDoesNotDecrease : originalDistanceThreshold ≤ nextDistanceThreshold) :
    maximumClosePairMatchingSize originalGapStarts originalDistanceThreshold ≤
      maximumClosePairMatchingSize (originalGapStarts.filter keepGapStart) nextDistanceThreshold +
        (originalGapStarts.length - (originalGapStarts.filter keepGapStart).length) := by
  exact removing_starts_loses_at_most_one_matching_pair_per_removed_start
    originalGapStarts (originalGapStarts.filter keepGapStart)
    originalDistanceThreshold nextDistanceThreshold List.filter_sublist
    distanceThresholdDoesNotDecrease

theorem removing_one_endpoint_attains_one_matching_pair_loss_bound :
    let originalGapStarts : List Nat := [5, 11]
    let retainedGapStarts := originalGapStarts.filter (fun gapStart => gapStart != 11)
    maximumClosePairMatchingSize originalGapStarts 8 =
      maximumClosePairMatchingSize retainedGapStarts 8 +
        (originalGapStarts.length - retainedGapStarts.length) := by
  decide

end PrimeNumbers
