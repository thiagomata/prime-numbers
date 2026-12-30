import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PrimeNumbers

/--
Scaled centered filter-seven observable 7 * g_7(value): zero outside the three
classes 11,17,29 mod 30, +5 at harmful classes 0,5 mod 7, -2 otherwise.
-/
def filterSevenWeight (value : Nat) : Int :=
  if value % 30 = 11 ∨ value % 30 = 17 ∨ value % 30 = 29 then
    if value % 7 = 0 ∨ value % 7 = 5 then 5 else -2
  else 0

/--
Filter-seven weight has period 210 because both 30 and 7 divide 210, so adding
a full period leaves every residue test unchanged.
-/
theorem filter_seven_weight_has_period_210 (inputValue : Nat) :
    filterSevenWeight (inputValue + 210) = filterSevenWeight inputValue := by
  have fullPeriodIsSevenTimesThirty : 210 = 7 * 30 := by decide
  have fullPeriodIsThirtyTimesSeven : 210 = 30 * 7 := by decide
  have remainderModThirty : (inputValue + 210) % 30 = inputValue % 30 := by
    rw [fullPeriodIsSevenTimesThirty]
    exact Nat.add_mul_mod_self_right inputValue 7 30
  have remainderModSeven : (inputValue + 210) % 7 = inputValue % 7 := by
    rw [fullPeriodIsThirtyTimesSeven]
    exact Nat.add_mul_mod_self_right inputValue 30 7
  unfold filterSevenWeight
  rw [remainderModThirty]
  rw [remainderModSeven]

/--
Six harmful residues (+5) and fifteen harmless residues (-2) cancel over one
complete period of length 210 (Section 7 complete-period cancellation).
-/
theorem filter_seven_weight_sum_over_complete_period :
    (Finset.range 210).sum filterSevenWeight = 0 := by
  unfold filterSevenWeight
  set_option maxRecDepth 100000 in
    decide

/-- Cumulative scaled weight over the half-open interval [0, boundary). -/
def filterSevenCumulativeWeight (boundary : Nat) : Int :=
  (Finset.range boundary).sum filterSevenWeight

/--
Article Section 7 cumulative-sum range: for every residue below one period,
the cumulative sum lies between -8 and 10.
-/
theorem filter_seven_cumulative_weight_residue_bound (residue : Nat)
    (residueIsBelowPeriod : residue < 210) :
    -8 ≤ filterSevenCumulativeWeight residue ∧ filterSevenCumulativeWeight residue ≤ 10 := by
  unfold filterSevenCumulativeWeight filterSevenWeight
  set_option maxRecDepth 200000 in
    decide +revert

/--
Shifting the cumulative weight boundary by one full period leaves it unchanged,
because every complete period of the weight sums to zero.
-/
theorem filter_seven_cumulative_weight_shifted_by_period (boundary : Nat) :
    filterSevenCumulativeWeight (boundary + 210) = filterSevenCumulativeWeight boundary := by
  induction boundary with
  | zero =>
      simp [filterSevenCumulativeWeight, filter_seven_weight_sum_over_complete_period]
  | succ boundary cumulativeShiftAtPreviousBoundary =>
      have cumulativePeriodShift :
          (Finset.range (boundary + 210)).sum filterSevenWeight =
            (Finset.range boundary).sum filterSevenWeight := by
        simpa [filterSevenCumulativeWeight] using cumulativeShiftAtPreviousBoundary
      have successorBoundaryArithmetic :
          Nat.succ boundary + 210 = (boundary + 210) + 1 := by
        omega
      rw [successorBoundaryArithmetic]
      change (Finset.range ((boundary + 210) + 1)).sum filterSevenWeight =
        (Finset.range (boundary + 1)).sum filterSevenWeight
      have lhsStep :
          (Finset.range ((boundary + 210) + 1)).sum filterSevenWeight =
            (Finset.range (boundary + 210)).sum filterSevenWeight +
              filterSevenWeight (boundary + 210) := by
        rw [Finset.sum_range_succ]
      have rhsStep :
          (Finset.range (boundary + 1)).sum filterSevenWeight =
            (Finset.range boundary).sum filterSevenWeight + filterSevenWeight boundary := by
        rw [Finset.sum_range_succ]
      rw [lhsStep]
      rw [rhsStep]
      rw [cumulativePeriodShift]
      rw [filter_seven_weight_has_period_210]

/--
A boundary plus any number of complete 210-blocks has the same cumulative
weight as the boundary alone.
-/
theorem filter_seven_cumulative_weight_period_blocks (residue blocks : Nat) :
    filterSevenCumulativeWeight (residue + 210 * blocks) =
      filterSevenCumulativeWeight residue := by
  induction blocks with
  | zero => simp
  | succ blocks cumulativeShiftAfterPreviousBlocks =>
      have nextBlockArithmetic :
          residue + 210 * Nat.succ blocks = (residue + 210 * blocks) + 210 := by
        omega
      rw [nextBlockArithmetic]
      rw [filter_seven_cumulative_weight_shifted_by_period]
      rw [cumulativeShiftAfterPreviousBlocks]

/--
Every boundary has the same cumulative weight as its residue modulo 210,
because complete periods contribute zero.
-/
theorem filter_seven_cumulative_weight_depends_only_on_residue (boundary : Nat) :
    filterSevenCumulativeWeight boundary = filterSevenCumulativeWeight (boundary % 210) := by
  have decomposition : boundary = boundary % 210 + 210 * (boundary / 210) := by
    exact (Nat.mod_add_div boundary 210).symm
  calc
    filterSevenCumulativeWeight boundary
        = filterSevenCumulativeWeight (boundary % 210 + 210 * (boundary / 210)) := by
            rw [← decomposition]
    _ = filterSevenCumulativeWeight (boundary % 210) := by
            exact filter_seven_cumulative_weight_period_blocks (boundary % 210)
              (boundary / 210)

/--
The cumulative scaled weight stays between -8 and 10 for every boundary, not
just residues below one period.
-/
theorem filter_seven_cumulative_weight_in_boundaries (boundary : Nat) :
    -8 ≤ filterSevenCumulativeWeight boundary ∧ filterSevenCumulativeWeight boundary ≤ 10 := by
  rw [filter_seven_cumulative_weight_depends_only_on_residue]
  exact filter_seven_cumulative_weight_residue_bound (boundary % 210)
    (Nat.mod_lt boundary (by decide))

/--
A finite interval's scaled weight sum is the difference of two cumulative
weights, by splitting the cumulative sum at the interval's start.
-/
theorem filter_seven_interval_weight_equals_cumulative_difference
    (intervalStart intervalLength : Nat) :
    (Finset.range intervalLength).sum
      (fun offsetFromStart => filterSevenWeight (intervalStart + offsetFromStart)) =
      filterSevenCumulativeWeight (intervalStart + intervalLength) -
        filterSevenCumulativeWeight intervalStart := by
  unfold filterSevenCumulativeWeight
  have cumulativeSumSplitsAtIntervalStart :
      (Finset.range (intervalStart + intervalLength)).sum filterSevenWeight =
        (Finset.range intervalStart).sum filterSevenWeight +
          (Finset.range intervalLength).sum
            (fun offsetFromStart => filterSevenWeight (intervalStart + offsetFromStart)) := by
    exact Finset.sum_range_add filterSevenWeight intervalStart intervalLength
  rw [cumulativeSumSplitsAtIntervalStart]
  rw [add_sub_cancel_left]

/--
Article Section 7 sharp arbitrary-interval bound: every finite interval's
scaled weight sum lies between -18 and 18, because both endpoint cumulative
sums lie in [-8, 10].
-/
theorem filter_seven_interval_weight_stays_between_minus_eighteen_and_eighteen
    (intervalStart intervalLength : Nat) :
    -18 ≤ (Finset.range intervalLength).sum
      (fun offsetFromStart => filterSevenWeight (intervalStart + offsetFromStart)) ∧
      (Finset.range intervalLength).sum
      (fun offsetFromStart => filterSevenWeight (intervalStart + offsetFromStart)) ≤ 18 := by
  have intervalSumIsCumulativeDifference :
      (Finset.range intervalLength).sum
        (fun offsetFromStart => filterSevenWeight (intervalStart + offsetFromStart)) =
        filterSevenCumulativeWeight (intervalStart + intervalLength) -
          filterSevenCumulativeWeight intervalStart := by
    exact filter_seven_interval_weight_equals_cumulative_difference
      intervalStart intervalLength
  rw [intervalSumIsCumulativeDifference]
  have startEndpointCumulativeIsBounded :
      -8 ≤ filterSevenCumulativeWeight intervalStart ∧
        filterSevenCumulativeWeight intervalStart ≤ 10 := by
    exact filter_seven_cumulative_weight_in_boundaries intervalStart
  have endEndpointCumulativeIsBounded :
      -8 ≤ filterSevenCumulativeWeight (intervalStart + intervalLength) ∧
        filterSevenCumulativeWeight (intervalStart + intervalLength) ≤ 10 := by
    exact filter_seven_cumulative_weight_in_boundaries (intervalStart + intervalLength)
  omega

/--
The same scaled centered weight extended to signed integers, using Euclidean
integer remainders (which are nonnegative for positive divisors).
-/
def filterSevenIntWeight (value : Int) : Int :=
  if value % 30 = 11 ∨ value % 30 = 17 ∨ value % 30 = 29 then
    if value % 7 = 0 ∨ value % 7 = 5 then 5 else -2
  else 0

/--
A signed starting value plus a natural offset has the same filter-seven weight
as the natural interval starting at the 210-residue of the signed start: adding
integer multiples of 210 leaves the tests modulo 30 and 7 unchanged.
-/
theorem filter_seven_int_weight_matches_nat_weight (startValue : Int)
    (offsetFromStart : Nat) :
    filterSevenIntWeight (startValue + offsetFromStart) =
      filterSevenWeight ((startValue % 210).toNat + offsetFromStart) := by
  let startResidue : Nat := (startValue % 210).toNat

  have startResidueIsNonnegative : 0 ≤ startValue % 210 := by
    exact Int.emod_nonneg startValue (by decide)
  have startResidueCastsBack : (startResidue : Int) = startValue % 210 := by
    exact Int.toNat_of_nonneg startResidueIsNonnegative
  have integerDivisionDecomposesStart :
      startValue = 210 * (startValue / 210) + startValue % 210 := by
    exact (Int.ediv_add_emod startValue 210).symm
  have fullPeriodIsThirtyTimesSeven :
      (210 * (startValue / 210) : Int) = 30 * (7 * (startValue / 210)) := by
    rw [show (210 : Int) = 30 * 7 by decide]
    rw [mul_assoc]
  have fullPeriodIsSevenTimesThirty :
      (210 * (startValue / 210) : Int) = 7 * (30 * (startValue / 210)) := by
    rw [show (210 : Int) = 7 * 30 by decide]
    rw [mul_assoc]

  have remainderModThirty :
      (startValue + (offsetFromStart : Int)) % 30 =
        ((startResidue + offsetFromStart) % 30 : Nat) := by
    rw [Int.ofNat_emod]
    rw [integerDivisionDecomposesStart]
    rw [fullPeriodIsThirtyTimesSeven]
    rw [Int.ofNat_add]
    rw [startResidueCastsBack]
    rw [add_assoc]
    rw [add_comm (30 * (7 * (startValue / 210)))]
    exact Int.add_mul_emod_self_left
      (startValue % 210 + (offsetFromStart : Int)) 30 (7 * (startValue / 210))

  have remainderModSeven :
      (startValue + (offsetFromStart : Int)) % 7 =
        ((startResidue + offsetFromStart) % 7 : Nat) := by
    rw [Int.ofNat_emod]
    rw [integerDivisionDecomposesStart]
    rw [fullPeriodIsSevenTimesThirty]
    rw [Int.ofNat_add]
    rw [startResidueCastsBack]
    rw [add_assoc]
    rw [add_comm (7 * (30 * (startValue / 210)))]
    exact Int.add_mul_emod_self_left
      (startValue % 210 + (offsetFromStart : Int)) 7 (30 * (startValue / 210))

  have thirtyClassMatches :
      ((↑((startResidue + offsetFromStart) % 30) : Int) = 11 ∨
        (↑((startResidue + offsetFromStart) % 30) : Int) = 17 ∨
        (↑((startResidue + offsetFromStart) % 30) : Int) = 29) ↔
      ((startResidue + offsetFromStart) % 30 = 11 ∨
        (startResidue + offsetFromStart) % 30 = 17 ∨
        (startResidue + offsetFromStart) % 30 = 29) := by
    -- Omega translates Int.ofNat cast equalities into the corresponding Nat equalities.
    omega

  have sevenClassMatches :
      ((↑((startResidue + offsetFromStart) % 7) : Int) = 0 ∨
        (↑((startResidue + offsetFromStart) % 7) : Int) = 5) ↔
      ((startResidue + offsetFromStart) % 7 = 0 ∨
        (startResidue + offsetFromStart) % 7 = 5) := by
    omega

  unfold filterSevenIntWeight filterSevenWeight
  rw [remainderModThirty]
  rw [remainderModSeven]
  -- Simp handles the Decidable instances attached to the if-conditions.
  simp only [thirtyClassMatches, sevenClassMatches]
  rfl

/--
The sharp Section 7 interval bound holds for every finite interval of signed
integers, starting at any `startValue` and containing `intervalLength` terms.
Translation to the 210-residue of the start reduces it to the natural theorem.
-/
theorem filter_seven_int_interval_weight_stays_between_minus_eighteen_and_eighteen
    (startValue : Int) (intervalLength : Nat) :
    -18 ≤ (Finset.range intervalLength).sum
      (fun offsetFromStart => filterSevenIntWeight (startValue + offsetFromStart)) ∧
      (Finset.range intervalLength).sum
      (fun offsetFromStart => filterSevenIntWeight (startValue + offsetFromStart)) ≤ 18 := by
  let startResidue : Nat := (startValue % 210).toNat
  have everyOffsetHasEqualWeight :
      (Finset.range intervalLength).sum
        (fun offsetFromStart => filterSevenIntWeight (startValue + offsetFromStart)) =
      (Finset.range intervalLength).sum
        (fun offsetFromStart => filterSevenWeight (startResidue + offsetFromStart)) := by
    apply Finset.sum_congr rfl
    intro offsetFromStart offsetIsInRange
    exact filter_seven_int_weight_matches_nat_weight startValue offsetFromStart
  rw [everyOffsetHasEqualWeight]
  exact filter_seven_interval_weight_stays_between_minus_eighteen_and_eighteen
    startResidue intervalLength

end PrimeNumbers
