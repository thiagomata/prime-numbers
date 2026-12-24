import Init

namespace PrimeNumbers

/--
A finite copy-or-merge step: repeat an old natural-valued gap cycle a positive
number of times, rotate its origin, and partition it into nonempty contiguous
blocks. Each output gap is exactly the sum of one block. Singleton blocks copy
an old gap; longer blocks merge adjacent gaps, including across old periods.

This is a mathematical transition model, not a Scala implementation refinement.
Natural values cover the positive integer gaps used by Absence Stability.
-/
structure CopyOrMergeStep (originalCycleGaps nextCycleGaps : List Nat) where
  numberOfCopies : Nat
  numberOfCopiesIsPositive : 0 < numberOfCopies
  rotationOffset : Nat
  gapBlocks : List (List Nat)
  gapBlocksPartitionRotatedCopies :
    gapBlocks.flatten =
      ((List.replicate numberOfCopies originalCycleGaps).flatten).rotateLeft rotationOffset
  everyGapBlockIsNonempty : ∀ gapBlock ∈ gapBlocks, gapBlock ≠ []
  nextGapsAreGapBlockSums : nextCycleGaps = gapBlocks.map List.sum

/-- A positive even gap different from two is at least four. -/
theorem positive_even_gap_different_from_two_is_at_least_four {gapValue : Nat}
    (gapIsPositive : 0 < gapValue)
    (gapIsEven : ∃ halfGapValue, gapValue = 2 * halfGapValue)
    (gapIsNotTwo : gapValue ≠ 2) :
    4 ≤ gapValue := by
  obtain ⟨halfGapValue, gapEqualsTwiceHalf⟩ := gapIsEven
  omega

/-- Repetition and origin rotation introduce no new gap values. -/
theorem gap_in_rotated_repeated_cycle_occurs_in_original_cycle
    {originalCycleGaps : List Nat} {numberOfCopies rotationOffset gapValue : Nat}
    (gapOccursAfterRotation :
      gapValue ∈ ((List.replicate numberOfCopies originalCycleGaps).flatten).rotateLeft rotationOffset) :
    gapValue ∈ originalCycleGaps := by
  have gapOccursBeforeRotation :
      gapValue ∈ (List.replicate numberOfCopies originalCycleGaps).flatten := by
    unfold List.rotateLeft at gapOccursAfterRotation
    dsimp only at gapOccursAfterRotation
    split at gapOccursAfterRotation
    · exact gapOccursAfterRotation
    · have gapOccursAfterSwappingSegments :=
        List.mem_append.mpr (List.mem_append.mp gapOccursAfterRotation).symm
      simpa only [List.take_append_drop] using gapOccursAfterSwappingSegments
  obtain ⟨copiedCycleGaps, copyOccursInRepeatedCycles, gapOccursInCopiedCycle⟩ :=
    List.mem_flatten.mp gapOccursBeforeRotation
  have copiedCycleEqualsOriginal : copiedCycleGaps = originalCycleGaps :=
    List.eq_of_mem_replicate copyOccursInRepeatedCycles
  rw [copiedCycleEqualsOriginal] at gapOccursInCopiedCycle
  exact gapOccursInCopiedCycle

/-- The sum of a nonempty natural-valued block is at least its entry bound. -/
theorem sum_of_nonempty_gap_block_is_at_least_gap_lower_bound
    {gapLowerBound : Nat} {gapBlock : List Nat}
    (gapBlockIsNonempty : gapBlock ≠ [])
    (everyGapHasLowerBound : ∀ gapValue ∈ gapBlock, gapLowerBound ≤ gapValue) :
    gapLowerBound ≤ gapBlock.sum := by
  cases gapBlock with
  | nil => exact False.elim (gapBlockIsNonempty rfl)
  | cons firstGap remainingGaps =>
    have firstGapHasLowerBound : gapLowerBound ≤ firstGap :=
      everyGapHasLowerBound firstGap (by simp)
    simp only [List.sum_cons]
    omega

/-- Copying and merging nonempty blocks preserve any lower gap bound. -/
theorem copy_or_merge_step_preserves_gap_lower_bound
    {originalCycleGaps nextCycleGaps : List Nat}
    (transition : CopyOrMergeStep originalCycleGaps nextCycleGaps)
    {gapLowerBound : Nat}
    (everyOriginalGapHasLowerBound :
      ∀ gapValue ∈ originalCycleGaps, gapLowerBound ≤ gapValue) :
    ∀ gapValue ∈ nextCycleGaps, gapLowerBound ≤ gapValue := by
  intro nextGap nextGapOccursInNextCycle
  rw [transition.nextGapsAreGapBlockSums] at nextGapOccursInNextCycle
  obtain ⟨gapBlock, gapBlockOccursInPartition, blockSumEqualsNextGap⟩ :=
    List.mem_map.mp nextGapOccursInNextCycle
  rw [← blockSumEqualsNextGap]
  apply sum_of_nonempty_gap_block_is_at_least_gap_lower_bound
    (transition.everyGapBlockIsNonempty gapBlock gapBlockOccursInPartition)
  intro gapValue gapOccursInBlock
  have gapOccursInRotatedCopies :
      gapValue ∈
        ((List.replicate transition.numberOfCopies originalCycleGaps).flatten).rotateLeft
          transition.rotationOffset := by
    rw [← transition.gapBlocksPartitionRotatedCopies]
    exact List.mem_flatten_of_mem gapBlockOccursInPartition gapOccursInBlock
  have gapOccursInOriginalCycle : gapValue ∈ originalCycleGaps :=
    gap_in_rotated_repeated_cycle_occurs_in_original_cycle gapOccursInRotatedCopies
  exact everyOriginalGapHasLowerBound gapValue gapOccursInOriginalCycle

/-- Zero or finitely many structural copy-or-merge transitions. -/
inductive CopyOrMergeChain : List Nat → List Nat → Prop where
  | noSteps (cycleGaps : List Nat) : CopyOrMergeChain cycleGaps cycleGaps
  | prependStep {originalCycleGaps intermediateCycleGaps nextCycleGaps : List Nat}
      (firstStep : CopyOrMergeStep originalCycleGaps intermediateCycleGaps)
      (remainingSteps : CopyOrMergeChain intermediateCycleGaps nextCycleGaps) :
      CopyOrMergeChain originalCycleGaps nextCycleGaps

/-- Any finite transition chain preserves the initial lower gap bound. -/
theorem copy_or_merge_chain_preserves_gap_lower_bound
    {originalCycleGaps nextCycleGaps : List Nat}
    (transitions : CopyOrMergeChain originalCycleGaps nextCycleGaps)
    {gapLowerBound : Nat} :
    (∀ gapValue ∈ originalCycleGaps, gapLowerBound ≤ gapValue) →
      ∀ gapValue ∈ nextCycleGaps, gapLowerBound ≤ gapValue := by
  induction transitions with
  | noSteps cycleGaps =>
    intro everyOriginalGapHasLowerBound
    exact everyOriginalGapHasLowerBound
  | @prependStep originalCycleGaps intermediateCycleGaps nextCycleGaps
      firstStep remainingSteps remainingStepsPreserveLowerBound =>
    intro everyOriginalGapHasLowerBound
    have everyIntermediateGapHasLowerBound :
        ∀ gapValue ∈ intermediateCycleGaps, gapLowerBound ≤ gapValue :=
      copy_or_merge_step_preserves_gap_lower_bound firstStep everyOriginalGapHasLowerBound
    exact remainingStepsPreserveLowerBound everyIntermediateGapHasLowerBound

/--
Absence Stability: a positive even gap cycle without two-gaps cannot acquire
one after any finite chain of the explicit copy-or-merge transitions.
Property: properties/sieve-sequence/absence-of-two-gaps-is-stable.md.
-/
theorem copy_or_merge_chain_preserves_absence_of_two_gaps
    {originalCycleGaps nextCycleGaps : List Nat}
    (transitions : CopyOrMergeChain originalCycleGaps nextCycleGaps)
    (everyOriginalGapIsPositive : ∀ gapValue ∈ originalCycleGaps, 0 < gapValue)
    (everyOriginalGapIsEven :
      ∀ gapValue ∈ originalCycleGaps, ∃ halfGapValue, gapValue = 2 * halfGapValue)
    (originalCycleContainsNoTwoGap : 2 ∉ originalCycleGaps) :
    2 ∉ nextCycleGaps := by
  have everyOriginalGapIsAtLeastFour :
      ∀ gapValue ∈ originalCycleGaps, 4 ≤ gapValue := by
    intro gapValue gapOccursInOriginalCycle
    apply positive_even_gap_different_from_two_is_at_least_four
      (everyOriginalGapIsPositive gapValue gapOccursInOriginalCycle)
      (everyOriginalGapIsEven gapValue gapOccursInOriginalCycle)
    intro gapEqualsTwo
    apply originalCycleContainsNoTwoGap
    simpa only [gapEqualsTwo] using gapOccursInOriginalCycle
  have everyNextGapIsAtLeastFour :
      ∀ gapValue ∈ nextCycleGaps, 4 ≤ gapValue :=
    copy_or_merge_chain_preserves_gap_lower_bound transitions everyOriginalGapIsAtLeastFour
  intro twoGapOccursInNextCycle
  have twoIsAtLeastFour : 4 ≤ 2 :=
    everyNextGapIsAtLeastFour 2 twoGapOccursInNextCycle
  omega

theorem gap_block_with_sum_two_and_entries_at_least_two_is_singleton
    (gapBlock : List Nat)
    (everyGapIsAtLeastTwo : ∀ gapValue ∈ gapBlock, 2 ≤ gapValue)
    (blockSumIsTwo : gapBlock.sum = 2) :
    gapBlock = [2] := by
  cases gapBlock with
  | nil => simp at blockSumIsTwo
  | cons firstGap remainingGaps =>
    cases remainingGaps with
    | nil =>
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at blockSumIsTwo
      subst firstGap
      rfl
    | cons secondGap remainingGaps =>
      have firstGapIsAtLeastTwo : 2 ≤ firstGap :=
        everyGapIsAtLeastTwo firstGap (by simp)
      have secondGapIsAtLeastTwo : 2 ≤ secondGap :=
        everyGapIsAtLeastTwo secondGap (by simp)
      simp only [List.sum_cons] at blockSumIsTwo
      omega

end PrimeNumbers
