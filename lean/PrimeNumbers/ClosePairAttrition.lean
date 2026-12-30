import Init

namespace PrimeNumbers

/--
Count strict qualifying adjacent pairs on a linear path, without a closing edge.
For sorted gap starts, subtraction is their ordinary distance. The definition
also gives a combinatorial count on arbitrary natural-valued lists.
-/
def countCloseAdjacentPairs (gapStarts : List Nat) (distanceThreshold : Nat) : Nat :=
  match gapStarts with
  | [] => 0
  | [_] => 0
  | firstGapStart :: secondGapStart :: remainingGapStarts =>
    (if secondGapStart - firstGapStart < distanceThreshold then 1 else 0) +
      countCloseAdjacentPairs (secondGapStart :: remainingGapStarts) distanceThreshold

theorem prepending_gap_start_does_not_decrease_close_pair_count
    (existingGapStarts : List Nat) (prependedGapStart distanceThreshold : Nat) :
    countCloseAdjacentPairs existingGapStarts distanceThreshold ≤
      countCloseAdjacentPairs (prependedGapStart :: existingGapStarts) distanceThreshold := by
  cases existingGapStarts with
  | nil => simp [countCloseAdjacentPairs]
  | cons nextGapStart remainingGapStarts =>
    change countCloseAdjacentPairs (nextGapStart :: remainingGapStarts) distanceThreshold ≤
      (if nextGapStart - prependedGapStart < distanceThreshold then 1 else 0) +
        countCloseAdjacentPairs (nextGapStart :: remainingGapStarts) distanceThreshold
    omega

theorem prepending_gap_start_adds_at_most_one_close_pair
    (existingGapStarts : List Nat) (prependedGapStart distanceThreshold : Nat) :
    countCloseAdjacentPairs (prependedGapStart :: existingGapStarts) distanceThreshold ≤
      countCloseAdjacentPairs existingGapStarts distanceThreshold + 1 := by
  cases existingGapStarts with
  | nil => simp [countCloseAdjacentPairs]
  | cons nextGapStart remainingGapStarts =>
    change (if nextGapStart - prependedGapStart < distanceThreshold then 1 else 0) +
        countCloseAdjacentPairs (nextGapStart :: remainingGapStarts) distanceThreshold ≤
      countCloseAdjacentPairs (nextGapStart :: remainingGapStarts) distanceThreshold + 1
    split
    · omega
    · omega

theorem removing_one_gap_start_loses_at_most_two_close_pairs
    (commonPrefix remainingSuffix : List Nat) (removedGapStart distanceThreshold : Nat) :
    countCloseAdjacentPairs (commonPrefix ++ removedGapStart :: remainingSuffix) distanceThreshold ≤
      countCloseAdjacentPairs (commonPrefix ++ remainingSuffix) distanceThreshold + 2 := by
  induction commonPrefix with
  | nil =>
    have removingFirstStartLosesAtMostOnePair :=
      prepending_gap_start_adds_at_most_one_close_pair remainingSuffix removedGapStart distanceThreshold
    simp only [List.nil_append]
    omega
  | cons firstPrefixStart remainingPrefix remainingPrefixRespectsRemovalBound =>
    cases remainingPrefix with
    | nil =>
      have removedStartAddsAtMostOnePair :=
        prepending_gap_start_adds_at_most_one_close_pair
          remainingSuffix removedGapStart distanceThreshold
      have prefixStartAddsAtMostOnePair :=
        prepending_gap_start_adds_at_most_one_close_pair
          (removedGapStart :: remainingSuffix) firstPrefixStart distanceThreshold
      have suffixCountDoesNotExceedRetainedCount :=
        prepending_gap_start_does_not_decrease_close_pair_count
          remainingSuffix firstPrefixStart distanceThreshold
      simp only [List.cons_append, List.nil_append]
      omega
    | cons secondPrefixStart finalPrefix =>
      simp only [List.cons_append] at remainingPrefixRespectsRemovalBound ⊢
      change
        (if secondPrefixStart - firstPrefixStart < distanceThreshold then 1 else 0) +
            countCloseAdjacentPairs
              (secondPrefixStart :: (finalPrefix ++ removedGapStart :: remainingSuffix))
              distanceThreshold ≤
          (if secondPrefixStart - firstPrefixStart < distanceThreshold then 1 else 0) +
              countCloseAdjacentPairs (secondPrefixStart :: (finalPrefix ++ remainingSuffix))
                distanceThreshold + 2
      omega

theorem ordered_subsequence_close_pair_loss_is_bounded_with_any_common_prefix
    {originalGapStarts retainedGapStarts : List Nat}
    (retainedStartsFormOrderedSubsequence : retainedGapStarts.Sublist originalGapStarts)
    (distanceThreshold : Nat) :
    ∀ commonPrefix : List Nat,
      countCloseAdjacentPairs (commonPrefix ++ originalGapStarts) distanceThreshold ≤
        countCloseAdjacentPairs (commonPrefix ++ retainedGapStarts) distanceThreshold +
          2 * (originalGapStarts.length - retainedGapStarts.length) := by
  induction retainedStartsFormOrderedSubsequence with
  | slnil =>
    intro commonPrefix
    simp
  | @cons retainedGapStarts remainingOriginalGapStarts removedGapStart
      remainingSubsequence remainingSubsequenceRespectsBound =>
    intro commonPrefix
    have retainedLengthDoesNotExceedRemainingLength := remainingSubsequence.length_le
    have removingThisStartLosesAtMostTwoPairs :=
      removing_one_gap_start_loses_at_most_two_close_pairs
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

theorem increasing_distance_threshold_does_not_decrease_close_pair_count
    (gapStarts : List Nat) (originalDistanceThreshold nextDistanceThreshold : Nat)
    (distanceThresholdDoesNotDecrease : originalDistanceThreshold ≤ nextDistanceThreshold) :
    countCloseAdjacentPairs gapStarts originalDistanceThreshold ≤
      countCloseAdjacentPairs gapStarts nextDistanceThreshold := by
  induction gapStarts with
  | nil => simp [countCloseAdjacentPairs]
  | cons firstGapStart remainingGapStarts remainingStartsRespectThresholdIncrease =>
    cases remainingGapStarts with
    | nil => simp [countCloseAdjacentPairs]
    | cons secondGapStart finalGapStarts =>
      change
        (if secondGapStart - firstGapStart < originalDistanceThreshold then 1 else 0) +
            countCloseAdjacentPairs (secondGapStart :: finalGapStarts) originalDistanceThreshold ≤
          (if secondGapStart - firstGapStart < nextDistanceThreshold then 1 else 0) +
            countCloseAdjacentPairs (secondGapStart :: finalGapStarts) nextDistanceThreshold
      by_cases firstPairQualifiedBefore :
          secondGapStart - firstGapStart < originalDistanceThreshold
      · have firstPairQualifiesAfter : secondGapStart - firstGapStart < nextDistanceThreshold :=
          Nat.lt_of_lt_of_le firstPairQualifiedBefore distanceThresholdDoesNotDecrease
        simp only [if_pos firstPairQualifiedBefore, if_pos firstPairQualifiesAfter]
        omega
      · simp only [if_neg firstPairQualifiedBefore]
        omega

theorem removing_starts_loses_at_most_two_close_pairs_per_removed_start
    (originalGapStarts retainedGapStarts : List Nat)
    (originalDistanceThreshold nextDistanceThreshold : Nat)
    (retainedStartsFormOrderedSubsequence : retainedGapStarts.Sublist originalGapStarts)
    (distanceThresholdDoesNotDecrease : originalDistanceThreshold ≤ nextDistanceThreshold) :
    countCloseAdjacentPairs originalGapStarts originalDistanceThreshold ≤
      countCloseAdjacentPairs retainedGapStarts nextDistanceThreshold +
        2 * (originalGapStarts.length - retainedGapStarts.length) := by
  have fixedThresholdRemovalBound :
      countCloseAdjacentPairs originalGapStarts originalDistanceThreshold ≤
        countCloseAdjacentPairs retainedGapStarts originalDistanceThreshold +
          2 * (originalGapStarts.length - retainedGapStarts.length) := by
    simpa only [List.nil_append] using
      ordered_subsequence_close_pair_loss_is_bounded_with_any_common_prefix
        retainedStartsFormOrderedSubsequence originalDistanceThreshold []
  have retainedCountRespectsThresholdIncrease :=
    increasing_distance_threshold_does_not_decrease_close_pair_count
      retainedGapStarts originalDistanceThreshold nextDistanceThreshold
      distanceThresholdDoesNotDecrease
  omega

theorem retained_close_pair_count_is_at_least_original_count_minus_twice_removed_count
    (originalGapStarts retainedGapStarts : List Nat)
    (originalDistanceThreshold nextDistanceThreshold : Nat)
    (retainedStartsFormOrderedSubsequence : retainedGapStarts.Sublist originalGapStarts)
    (distanceThresholdDoesNotDecrease : originalDistanceThreshold ≤ nextDistanceThreshold) :
    countCloseAdjacentPairs originalGapStarts originalDistanceThreshold -
        2 * (originalGapStarts.length - retainedGapStarts.length) ≤
      countCloseAdjacentPairs retainedGapStarts nextDistanceThreshold := by
  have additiveRemovalBound :=
    removing_starts_loses_at_most_two_close_pairs_per_removed_start
      originalGapStarts retainedGapStarts originalDistanceThreshold nextDistanceThreshold
      retainedStartsFormOrderedSubsequence distanceThresholdDoesNotDecrease
  omega

theorem filtering_gap_starts_loses_at_most_two_close_pairs_per_removed_start
    (originalGapStarts : List Nat) (keepGapStart : Nat → Bool)
    (originalDistanceThreshold nextDistanceThreshold : Nat)
    (distanceThresholdDoesNotDecrease : originalDistanceThreshold ≤ nextDistanceThreshold) :
    countCloseAdjacentPairs originalGapStarts originalDistanceThreshold ≤
      countCloseAdjacentPairs (originalGapStarts.filter keepGapStart) nextDistanceThreshold +
        2 * (originalGapStarts.length - (originalGapStarts.filter keepGapStart).length) := by
  exact removing_starts_loses_at_most_two_close_pairs_per_removed_start
    originalGapStarts (originalGapStarts.filter keepGapStart)
    originalDistanceThreshold nextDistanceThreshold List.filter_sublist
    distanceThresholdDoesNotDecrease

theorem removing_middle_start_attains_two_pair_loss_bound :
    let originalGapStarts : List Nat := [5, 11, 17]
    let retainedGapStarts := originalGapStarts.filter (fun gapStart => gapStart != 11)
    countCloseAdjacentPairs originalGapStarts 8 =
      countCloseAdjacentPairs retainedGapStarts 12 +
        2 * (originalGapStarts.length - retainedGapStarts.length) := by
  decide

end PrimeNumbers
