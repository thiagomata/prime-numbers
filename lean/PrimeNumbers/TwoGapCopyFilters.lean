import Init
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PrimeNumbers

theorem copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
    (gapEndpoint oldPeriod nextFilter copyIndex : Nat)
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter) :
    nextFilter ∣ gapEndpoint + copyIndex * oldPeriod ↔
      (copyIndex : ZMod nextFilter) =
        -(gapEndpoint : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹ := by
  have periodTimesInverseIsOne :
      (oldPeriod : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one oldPeriod periodIsCoprimeToFilter
  have inverseTimesPeriodIsOne :
      (oldPeriod : ZMod nextFilter)⁻¹ * (oldPeriod : ZMod nextFilter) = 1 := by
    rw [mul_comm, periodTimesInverseIsOne]
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd
    (gapEndpoint + copyIndex * oldPeriod) nextFilter, Nat.cast_add, Nat.cast_mul]
  constructor
  · intro copiedEndpointIsZero
    have copyShiftIsNegativeEndpoint :
        (copyIndex : ZMod nextFilter) * (oldPeriod : ZMod nextFilter) =
          -(gapEndpoint : ZMod nextFilter) := by
      calc
        (copyIndex : ZMod nextFilter) * (oldPeriod : ZMod nextFilter) =
            -(gapEndpoint : ZMod nextFilter) +
              ((gapEndpoint : ZMod nextFilter) +
                (copyIndex : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)) := by
          rw [← add_assoc, neg_add_cancel, zero_add]
        _ = -(gapEndpoint : ZMod nextFilter) := by rw [copiedEndpointIsZero, add_zero]
    calc
      (copyIndex : ZMod nextFilter) =
          ((copyIndex : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)) *
            (oldPeriod : ZMod nextFilter)⁻¹ := by
        rw [mul_assoc, periodTimesInverseIsOne, mul_one]
      _ = -(gapEndpoint : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹ := by
        rw [copyShiftIsNegativeEndpoint]
  · intro copyIndexHasForbiddenPhase
    rw [copyIndexHasForbiddenPhase, mul_assoc, inverseTimesPeriodIsOne,
      mul_one, add_neg_cancel]

theorem filter_greater_than_two_cannot_strike_both_two_gap_endpoints
    (filter gapStart : Nat)
    (filterIsGreaterThanTwo : 2 < filter)
    (leftEndpointIsStruck : filter ∣ gapStart) :
    ¬ filter ∣ gapStart + 2 := by
  intro rightEndpointIsStruck
  have filterDividesTwo : filter ∣ 2 :=
    (Nat.dvd_add_iff_right leftEndpointIsStruck).mpr rightEndpointIsStruck
  have filterIsAtMostTwo : filter ≤ 2 :=
    Nat.le_of_dvd (by decide : 0 < 2) filterDividesTwo
  omega

theorem two_gap_endpoint_strike_phases_are_distinct
    (gapStart oldPeriod nextFilter : Nat)
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsGreaterThanTwo : 2 < nextFilter) :
    -(gapStart : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹ ≠
      -((gapStart + 2 : Nat) : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹ := by
  letI : NeZero nextFilter := ⟨by omega⟩
  let leftStrikePhase : ZMod nextFilter :=
    -(gapStart : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹
  intro endpointStrikePhasesAreEqual
  have leftEndpointIsStruck : nextFilter ∣ gapStart + leftStrikePhase.val * oldPeriod :=
    (copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
      gapStart oldPeriod nextFilter leftStrikePhase.val periodIsCoprimeToFilter).mpr
        (ZMod.natCast_zmod_val leftStrikePhase)
  have rightEndpointIsStruck :
      nextFilter ∣ gapStart + 2 + leftStrikePhase.val * oldPeriod := by
    apply (copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
      (gapStart + 2) oldPeriod nextFilter leftStrikePhase.val periodIsCoprimeToFilter).mpr
    calc
      (leftStrikePhase.val : ZMod nextFilter) = leftStrikePhase :=
        ZMod.natCast_zmod_val leftStrikePhase
      _ = -((gapStart + 2 : Nat) : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹ :=
        endpointStrikePhasesAreEqual
  apply filter_greater_than_two_cannot_strike_both_two_gap_endpoints
    nextFilter (gapStart + leftStrikePhase.val * oldPeriod)
    filterIsGreaterThanTwo leftEndpointIsStruck
  simpa only [Nat.add_right_comm] using rightEndpointIsStruck

theorem exactly_two_copy_index_residues_are_struck
    (gapStart oldPeriod nextFilter : Nat) [NeZero nextFilter]
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsGreaterThanTwo : 2 < nextFilter) :
    ((Finset.univ : Finset (ZMod nextFilter)).filter (fun copyPhase =>
      nextFilter ∣ gapStart + copyPhase.val * oldPeriod ∨
        nextFilter ∣ gapStart + 2 + copyPhase.val * oldPeriod)).card = 2 := by
  have struckPhasesAreExactlyEndpointPhases :
      (Finset.univ : Finset (ZMod nextFilter)).filter (fun copyPhase =>
        nextFilter ∣ gapStart + copyPhase.val * oldPeriod ∨
          nextFilter ∣ gapStart + 2 + copyPhase.val * oldPeriod) =
        {-(gapStart : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹,
          -((gapStart + 2 : Nat) : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹} := by
    ext copyPhase
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rw [copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
      gapStart oldPeriod nextFilter copyPhase.val periodIsCoprimeToFilter,
      copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
        (gapStart + 2) oldPeriod nextFilter copyPhase.val periodIsCoprimeToFilter,
      ZMod.natCast_zmod_val]
  rw [struckPhasesAreExactlyEndpointPhases]
  exact Finset.card_pair (two_gap_endpoint_strike_phases_are_distinct
    gapStart oldPeriod nextFilter periodIsCoprimeToFilter filterIsGreaterThanTwo)

theorem surviving_copy_index_residue_count_is_filter_minus_two
    (gapStart oldPeriod nextFilter : Nat) [NeZero nextFilter]
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsGreaterThanTwo : 2 < nextFilter) :
    ((Finset.univ : Finset (ZMod nextFilter)).filter (fun copyPhase =>
      ¬ nextFilter ∣ gapStart + copyPhase.val * oldPeriod ∧
        ¬ nextFilter ∣ gapStart + 2 + copyPhase.val * oldPeriod)).card = nextFilter - 2 := by
  have struckAndSurvivingCountsPartitionResidues :=
    Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (ZMod nextFilter)))
      (fun copyPhase => nextFilter ∣ gapStart + copyPhase.val * oldPeriod ∨
        nextFilter ∣ gapStart + 2 + copyPhase.val * oldPeriod)
  rw [exactly_two_copy_index_residues_are_struck gapStart oldPeriod nextFilter
    periodIsCoprimeToFilter filterIsGreaterThanTwo,
    Finset.card_univ, ZMod.card] at struckAndSurvivingCountsPartitionResidues
  simp only [not_or] at struckAndSurvivingCountsPartitionResidues
  omega

theorem complete_copy_run_and_residue_class_counts_agree
    (nextFilter firstCopyIndex : Nat) [NeZero nextFilter]
    (selectedResidue : ZMod nextFilter → Prop) [DecidablePred selectedResidue] :
    ((Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter)).filter
      (fun (copyIndex : Nat) => selectedResidue (copyIndex : ZMod nextFilter))).card =
        ((Finset.univ : Finset (ZMod nextFilter)).filter selectedResidue).card := by
  apply Finset.card_bij (fun (copyIndex : Nat) _ => (copyIndex : ZMod nextFilter))
  · intro copyIndex copyIndexIsSelected
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp copyIndexIsSelected).2⟩
  · intro firstIndex firstIndexIsSelected secondIndex secondIndexIsSelected sameResidue
    apply Nat.mod_injOn_Ico firstCopyIndex nextFilter
      (Finset.mem_filter.mp firstIndexIsSelected).1
      (Finset.mem_filter.mp secondIndexIsSelected).1
    exact (ZMod.natCast_eq_natCast_iff' firstIndex secondIndex nextFilter).mp sameResidue
  · intro copyPhase copyPhaseIsSelected
    have phaseValueOccursInRun : copyPhase.val ∈
        (Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter)).image
          (fun (copyIndex : Nat) => (HMod.hMod copyIndex nextFilter : Nat)) := by
      rw [Nat.image_Ico_mod]
      exact Finset.mem_range.mpr (ZMod.val_lt copyPhase)
    obtain ⟨copyIndex, copyIndexIsInRun, copyIndexHasPhaseValue⟩ :=
      Finset.mem_image.mp phaseValueOccursInRun
    have copyIndexHasSelectedResidue : (copyIndex : ZMod nextFilter) = copyPhase := by
      calc
        (copyIndex : ZMod nextFilter) =
            ((HMod.hMod copyIndex nextFilter : Nat) : ZMod nextFilter) :=
          (ZMod.natCast_mod copyIndex nextFilter).symm
        _ = (copyPhase.val : ZMod nextFilter) :=
          congrArg (fun value : Nat => (value : ZMod nextFilter)) copyIndexHasPhaseValue
        _ = copyPhase := ZMod.natCast_zmod_val copyPhase
    refine ⟨copyIndex, Finset.mem_filter.mpr ⟨copyIndexIsInRun, ?_⟩,
      copyIndexHasSelectedResidue⟩
    rw [copyIndexHasSelectedResidue]
    exact (Finset.mem_filter.mp copyPhaseIsSelected).2

theorem exactly_two_copies_are_struck_in_every_complete_run
    (gapStart oldPeriod nextFilter firstCopyIndex : Nat) [NeZero nextFilter]
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsGreaterThanTwo : 2 < nextFilter) :
    ((Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter)).filter
      (fun (copyIndex : Nat) => nextFilter ∣ gapStart + copyIndex * oldPeriod ∨
        nextFilter ∣ gapStart + 2 + copyIndex * oldPeriod)).card = 2 := by
  have completeRunCount := complete_copy_run_and_residue_class_counts_agree
    nextFilter firstCopyIndex (fun (copyPhase : ZMod nextFilter) =>
      nextFilter ∣ gapStart + copyPhase.val * oldPeriod ∨
        nextFilter ∣ gapStart + 2 + copyPhase.val * oldPeriod)
  rw [exactly_two_copy_index_residues_are_struck gapStart oldPeriod nextFilter
    periodIsCoprimeToFilter filterIsGreaterThanTwo] at completeRunCount
  have endpointStrikeCriterion (gapEndpoint copyIndex : Nat) :
      nextFilter ∣ gapEndpoint + copyIndex * oldPeriod ↔
        (copyIndex : ZMod nextFilter) =
          -(gapEndpoint : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹ :=
    copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
      gapEndpoint oldPeriod nextFilter copyIndex periodIsCoprimeToFilter
  simpa only [endpointStrikeCriterion, ZMod.natCast_zmod_val] using completeRunCount

theorem surviving_copy_count_in_every_complete_run_is_filter_minus_two
    (gapStart oldPeriod nextFilter firstCopyIndex : Nat) [NeZero nextFilter]
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsGreaterThanTwo : 2 < nextFilter) :
    ((Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter)).filter
      (fun (copyIndex : Nat) => ¬ nextFilter ∣ gapStart + copyIndex * oldPeriod ∧
        ¬ nextFilter ∣ gapStart + 2 + copyIndex * oldPeriod)).card = nextFilter - 2 := by
  have struckAndSurvivingCountsPartitionRun :=
    Finset.filter_card_add_filter_neg_card_eq_card
      (s := Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter))
      (fun (copyIndex : Nat) => nextFilter ∣ gapStart + copyIndex * oldPeriod ∨
        nextFilter ∣ gapStart + 2 + copyIndex * oldPeriod)
  rw [exactly_two_copies_are_struck_in_every_complete_run
    gapStart oldPeriod nextFilter firstCopyIndex periodIsCoprimeToFilter filterIsGreaterThanTwo,
    Nat.card_Ico, Nat.add_sub_cancel_left] at struckAndSurvivingCountsPartitionRun
  simp only [not_or] at struckAndSurvivingCountsPartitionRun
  omega

theorem finite_copy_run_is_covered_by_rounded_up_complete_blocks
    (nextFilter firstCopyIndex numberOfCopies : Nat)
    (filterIsPositive : 0 < nextFilter) :
    Finset.Ico firstCopyIndex (firstCopyIndex + numberOfCopies) ⊆
      (Finset.range (Nat.div (numberOfCopies + nextFilter - 1) nextFilter)).biUnion
        (fun (blockIndex : Nat) => Finset.Ico (firstCopyIndex + blockIndex * nextFilter)
          (firstCopyIndex + blockIndex * nextFilter + nextFilter)) := by
  let coveringBlockCount := Nat.div (numberOfCopies + nextFilter - 1) nextFilter
  have runLengthFitsCoveringBlocks : numberOfCopies ≤ coveringBlockCount * nextFilter := by
    have roundedLengthReconstruction :=
      Nat.mod_add_div (numberOfCopies + nextFilter - 1) nextFilter
    have roundedLengthRemainderIsLessThanFilter :=
      Nat.mod_lt (numberOfCopies + nextFilter - 1) filterIsPositive
    rw [Nat.mul_comm nextFilter] at roundedLengthReconstruction
    dsimp only [coveringBlockCount]
    change numberOfCopies ≤
      (HDiv.hDiv (numberOfCopies + nextFilter - 1) nextFilter : Nat) * nextFilter
    omega
  intro copyIndex copyIndexIsInRun
  obtain ⟨firstIndexIsAtMostCopyIndex, copyIndexIsBeforeRunEnd⟩ :=
    Finset.mem_Ico.mp copyIndexIsInRun
  let blockIndex := Nat.div (copyIndex - firstCopyIndex) nextFilter
  have distanceIsLessThanRunLength : copyIndex - firstCopyIndex < numberOfCopies := by omega
  have blockIndexIsInCover : blockIndex < coveringBlockCount := by
    apply (Nat.div_lt_iff_lt_mul filterIsPositive).mpr
    exact lt_of_lt_of_le distanceIsLessThanRunLength runLengthFitsCoveringBlocks
  have distanceReconstruction := Nat.mod_add_div (copyIndex - firstCopyIndex) nextFilter
  have distanceRemainderIsLessThanFilter :=
    Nat.mod_lt (copyIndex - firstCopyIndex) filterIsPositive
  rw [Nat.mul_comm nextFilter] at distanceReconstruction
  have copyIndexIsInBlock : copyIndex ∈
      Finset.Ico (firstCopyIndex + blockIndex * nextFilter)
        (firstCopyIndex + blockIndex * nextFilter + nextFilter) := by
    apply Finset.mem_Ico.mpr
    change firstCopyIndex +
        (HDiv.hDiv (copyIndex - firstCopyIndex) nextFilter : Nat) * nextFilter ≤ copyIndex ∧
      copyIndex < firstCopyIndex +
        (HDiv.hDiv (copyIndex - firstCopyIndex) nextFilter : Nat) * nextFilter + nextFilter
    omega
  exact Finset.mem_biUnion.mpr
    ⟨blockIndex, Finset.mem_range.mpr blockIndexIsInCover, copyIndexIsInBlock⟩

theorem struck_copy_count_in_finite_run_is_at_most_twice_rounded_up_length
    (gapStart oldPeriod nextFilter firstCopyIndex numberOfCopies : Nat) [NeZero nextFilter]
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsGreaterThanTwo : 2 < nextFilter) :
    ((Finset.Ico firstCopyIndex (firstCopyIndex + numberOfCopies)).filter
      (fun (copyIndex : Nat) => nextFilter ∣ gapStart + copyIndex * oldPeriod ∨
        nextFilter ∣ gapStart + 2 + copyIndex * oldPeriod)).card ≤
          2 * Nat.div (numberOfCopies + nextFilter - 1) nextFilter := by
  let copyIsStruck (copyIndex : Nat) :=
    nextFilter ∣ gapStart + copyIndex * oldPeriod ∨
      nextFilter ∣ gapStart + 2 + copyIndex * oldPeriod
  let coveringBlockCount := Nat.div (numberOfCopies + nextFilter - 1) nextFilter
  let completeBlock (blockIndex : Nat) :=
    Finset.Ico (firstCopyIndex + blockIndex * nextFilter)
      (firstCopyIndex + blockIndex * nextFilter + nextFilter)
  have runIsCovered := finite_copy_run_is_covered_by_rounded_up_complete_blocks
    nextFilter firstCopyIndex numberOfCopies (by omega : 0 < nextFilter)
  have struckRunIsCovered :
      (Finset.Ico firstCopyIndex (firstCopyIndex + numberOfCopies)).filter copyIsStruck ⊆
        ((Finset.range coveringBlockCount).biUnion completeBlock).filter copyIsStruck :=
    Finset.filter_subset_filter copyIsStruck runIsCovered
  calc
    ((Finset.Ico firstCopyIndex (firstCopyIndex + numberOfCopies)).filter copyIsStruck).card ≤
        (((Finset.range coveringBlockCount).biUnion completeBlock).filter copyIsStruck).card :=
      Finset.card_le_card struckRunIsCovered
    _ = ((Finset.range coveringBlockCount).biUnion
        (fun blockIndex => (completeBlock blockIndex).filter copyIsStruck)).card := by
      rw [Finset.filter_biUnion]
    _ ≤ (Finset.range coveringBlockCount).card * 2 := by
      apply Finset.card_biUnion_le_card_mul
      intro blockIndex _
      exact (exactly_two_copies_are_struck_in_every_complete_run
        gapStart oldPeriod nextFilter (firstCopyIndex + blockIndex * nextFilter)
        periodIsCoprimeToFilter filterIsGreaterThanTwo).le
    _ = 2 * Nat.div (numberOfCopies + nextFilter - 1) nextFilter := by
      rw [Finset.card_range, Nat.mul_comm]

end PrimeNumbers
