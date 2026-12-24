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
theorem filter_seven_weight_has_period_210 (value : Nat) :
    filterSevenWeight (value + 210) = filterSevenWeight value := by
  unfold filterSevenWeight
  have modThirty : (value + 210) % 30 = value % 30 := by
    rw [show 210 = 7 * 30 by decide, Nat.add_mul_mod_self_right]
  have modSeven : (value + 210) % 7 = value % 7 := by
    rw [show 210 = 30 * 7 by decide, Nat.add_mul_mod_self_right]
  rw [modThirty, modSeven]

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
  | succ boundary ih =>
      have cumulativePeriodShift :
          (Finset.range (boundary + 210)).sum filterSevenWeight =
            (Finset.range boundary).sum filterSevenWeight := by
        simpa [filterSevenCumulativeWeight] using ih
      rw [show Nat.succ boundary + 210 = (boundary + 210) + 1 by omega]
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
      rw [lhsStep, rhsStep, cumulativePeriodShift,
        filter_seven_weight_has_period_210]

/--
A boundary plus any number of complete 210-blocks has the same cumulative
weight as the boundary alone.
-/
theorem filter_seven_cumulative_weight_period_blocks (residue blocks : Nat) :
    filterSevenCumulativeWeight (residue + 210 * blocks) =
      filterSevenCumulativeWeight residue := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
      rw [show residue + 210 * Nat.succ blocks = (residue + 210 * blocks) + 210 by omega]
      rw [filter_seven_cumulative_weight_shifted_by_period, ih]

/--
Every boundary has the same cumulative weight as its residue modulo 210,
because complete periods contribute zero.
-/
theorem filter_seven_cumulative_weight_depends_only_on_residue (boundary : Nat) :
    filterSevenCumulativeWeight boundary = filterSevenCumulativeWeight (boundary % 210) := by
  have decomposition : boundary = boundary % 210 + 210 * (boundary / 210) := by
    exact (Nat.mod_add_div boundary 210).symm
  conv_lhs => rw [decomposition]
  rw [filter_seven_cumulative_weight_period_blocks]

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
theorem filter_seven_interval_weight_equals_cumulative_difference (start length : Nat) :
    (Finset.range length).sum (fun offset => filterSevenWeight (start + offset)) =
      filterSevenCumulativeWeight (start + length) - filterSevenCumulativeWeight start := by
  unfold filterSevenCumulativeWeight
  rw [Finset.sum_range_add filterSevenWeight start length, add_sub_cancel_left]

/--
Article Section 7 sharp arbitrary-interval bound: every finite interval's
scaled weight sum lies between -18 and 18, because both endpoint cumulative
sums lie in [-8, 10].
-/
theorem filter_seven_interval_weight_stays_between_minus_eighteen_and_eighteen
    (start length : Nat) :
    -18 ≤ (Finset.range length).sum (fun offset => filterSevenWeight (start + offset)) ∧
      (Finset.range length).sum (fun offset => filterSevenWeight (start + offset)) ≤ 18 := by
  rw [filter_seven_interval_weight_equals_cumulative_difference]
  have startBound := filter_seven_cumulative_weight_in_boundaries start
  have endBound := filter_seven_cumulative_weight_in_boundaries (start + length)
  omega

end PrimeNumbers
