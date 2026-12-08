import PrimeNumbers.CopyGapSurvival

/-!
# Global 2-gap counts in one complete period

Gap Dynamics §3.1 counts cyclic 2-gap starts in a complete period without
constructing the gap list: a residue is a start exactly when both endpoints
stay coprime to the installed period. These lemmas build that count from the
already checked copy-index residue counts.

Code conventions: English descriptive names, one declaration per checked
change, and the article derivation as the mathematical authority.
-/

namespace PrimeNumbers

/-- In one complete period of any modulus greater than two, exactly
`period - 2` residues keep both a residue and its distance-two successor
indivisible by the period.

This is the per-factor building block of the §3.1 product count: for an odd
prime `q` it says exactly `q - 2` residue classes avoid both forbidden
endpoint classes `0` and `-2`. -/
theorem odd_endpoint_residue_count_in_one_period
    (period : Nat) [NeZero period] (periodIsGreaterThanTwo : 2 < period) :
    ((Finset.range period).filter (fun residue =>
      ¬ period ∣ residue ∧ ¬ period ∣ residue + 2)).card = period - 2 := by
  have survivingPhaseCount :
      ((Finset.univ : Finset (ZMod period)).filter (fun phase =>
        ¬ period ∣ phase.val ∧ ¬ period ∣ phase.val + 2)).card = period - 2 := by
    simpa only [Nat.zero_add, Nat.mul_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using surviving_copy_index_residue_count_is_filter_minus_two
        (gapStart := 0) (oldPeriod := 1) (nextFilter := period)
        (by simp) periodIsGreaterThanTwo
  have completeRunAgrees :=
    complete_copy_run_and_residue_class_counts_agree
      (nextFilter := period) (firstCopyIndex := 0)
      (selectedResidue := fun phase : ZMod period =>
        ¬ period ∣ phase.val ∧ ¬ period ∣ phase.val + 2)
  have runFilterEqualsRangeFilter :
      (Finset.Ico 0 (0 + period)).filter (fun copyIndex : Nat =>
        ¬ period ∣ (copyIndex : ZMod period).val ∧
          ¬ period ∣ (copyIndex : ZMod period).val + 2) =
      (Finset.range period).filter (fun residue =>
        ¬ period ∣ residue ∧ ¬ period ∣ residue + 2) := by
    rw [Nat.zero_add]
    have zeroToPeriodIsRange : Finset.Ico 0 period = Finset.range period := by
      ext value
      simp
    rw [zeroToPeriodIsRange]
    apply Finset.filter_congr
    intro copyIndex copyIndexInRange
    have copyIndexIsBelowPeriod : copyIndex < period :=
      Finset.mem_range.mp copyIndexInRange
    rw [ZMod.val_cast_of_lt copyIndexIsBelowPeriod]
  rw [← survivingPhaseCount, ← completeRunAgrees, runFilterEqualsRangeFilter]

theorem odd_prime_two_gap_start_residue_count
    (prime : Nat) [NeZero prime] (primeIsPrime : prime.Prime)
    (primeIsGreaterThanTwo : 2 < prime) :
    ((Finset.univ : Finset (ZMod prime)).filter
      (fun residue => IsUnit residue ∧ IsUnit (residue + 2))).card = prime - 2 := by
  haveI : Fact prime.Prime := ⟨primeIsPrime⟩
  have periodCount :=
    odd_endpoint_residue_count_in_one_period prime primeIsGreaterThanTwo
  rw [← periodCount]
  apply Finset.card_bij (fun (phase : ZMod prime) _ => phase.val)
  · intro phase phaseIsInFilter
    have phaseIsBelowPeriod : phase.val < prime := ZMod.val_lt phase
    have phaseIsUnit := (Finset.mem_filter.mp phaseIsInFilter).2.1
    have shiftedPhaseIsUnit := (Finset.mem_filter.mp phaseIsInFilter).2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr phaseIsBelowPeriod, ?_, ?_⟩
    · rw [← ZMod.natCast_zmod_val phase, ZMod.isUnit_iff_coprime, Nat.coprime_comm,
        primeIsPrime.coprime_iff_not_dvd] at phaseIsUnit
      exact phaseIsUnit
    · have castShifted : (phase + 2 : ZMod prime) = ((phase.val + 2 : Nat) : ZMod prime) := by
        rw [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_zmod_val]
      rw [castShifted, ZMod.isUnit_iff_coprime, Nat.coprime_comm,
        primeIsPrime.coprime_iff_not_dvd] at shiftedPhaseIsUnit
      exact shiftedPhaseIsUnit
  · intro earlierPhase _ laterPhase _ equalValues
    rw [← ZMod.natCast_zmod_val earlierPhase, ← ZMod.natCast_zmod_val laterPhase,
      equalValues]
  · intro residue residueInFilteredRange
    have residueIsBelowPeriod : residue < prime :=
      Finset.mem_range.mp (Finset.mem_filter.mp residueInFilteredRange).1
    have residueAvoidsBothClasses := (Finset.mem_filter.mp residueInFilteredRange).2
    refine ⟨(residue : ZMod prime), ?_, ZMod.val_cast_of_lt residueIsBelowPeriod⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, primeIsPrime.coprime_iff_not_dvd]
      exact residueAvoidsBothClasses.1
    · have castShifted : ((residue : ZMod prime) + 2) = ((residue + 2 : Nat) : ZMod prime) := by
        rw [Nat.cast_add, Nat.cast_ofNat]
      rw [castShifted, ZMod.isUnit_iff_coprime, Nat.coprime_comm,
        primeIsPrime.coprime_iff_not_dvd]
      exact residueAvoidsBothClasses.2

theorem two_two_gap_start_residue_count :
    ((Finset.univ : Finset (ZMod 2)).filter
      (fun residue => IsUnit residue ∧ IsUnit (residue + 2))).card = 1 := by
  decide

theorem two_gap_start_residue_count_multiplies
    (firstPeriod secondPeriod : Nat) [NeZero firstPeriod] [NeZero secondPeriod]
    (periodsAreCoprime : firstPeriod.Coprime secondPeriod) :
    ((Finset.univ : Finset (ZMod (firstPeriod * secondPeriod))).filter
      (fun residue => IsUnit residue ∧ IsUnit (residue + 2))).card =
    ((Finset.univ : Finset (ZMod firstPeriod)).filter
      (fun residue => IsUnit residue ∧ IsUnit (residue + 2))).card *
    ((Finset.univ : Finset (ZMod secondPeriod)).filter
      (fun residue => IsUnit residue ∧ IsUnit (residue + 2))).card := by
  let ringEquivalence := ZMod.chineseRemainder periodsAreCoprime
  have unitsTransport : ∀ residue : ZMod (firstPeriod * secondPeriod),
      IsUnit residue ↔ IsUnit (ringEquivalence residue) := by
    intro residue
    constructor
    · exact fun residueIsUnit => residueIsUnit.map ringEquivalence
    · intro mappedResidueIsUnit
      have := mappedResidueIsUnit.map ringEquivalence.symm
      simpa using this
  have shiftedResidueTransport : ∀ residue : ZMod (firstPeriod * secondPeriod),
      ringEquivalence (residue + 2) = ringEquivalence residue + 2 := by
    intro residue
    rw [map_add, map_ofNat]
  have filteredResiduesCountEqualsProductCount :
      ((Finset.univ : Finset (ZMod (firstPeriod * secondPeriod))).filter
        (fun residue => IsUnit residue ∧ IsUnit (residue + 2))).card =
      (((Finset.univ : Finset (ZMod firstPeriod)).filter
        (fun residue => IsUnit residue ∧ IsUnit (residue + 2))) ×ˢ
      ((Finset.univ : Finset (ZMod secondPeriod)).filter
        (fun residue => IsUnit residue ∧ IsUnit (residue + 2)))).card := by
    apply Finset.card_bij (fun (residue : ZMod (firstPeriod * secondPeriod)) _ =>
      ringEquivalence residue)
    · intro residue residueIsInFilter
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      have residueIsUnit := (Finset.mem_filter.mp residueIsInFilter).2.1
      have shiftedResidueIsUnit := (Finset.mem_filter.mp residueIsInFilter).2.2
      have mappedIsUnit : IsUnit (ringEquivalence residue) :=
        (unitsTransport residue).mp residueIsUnit
      have mappedShiftedIsUnit : IsUnit (ringEquivalence (residue + 2)) :=
        (unitsTransport (residue + 2)).mp shiftedResidueIsUnit
      rw [shiftedResidueTransport] at mappedShiftedIsUnit
      have mappedComponents := Prod.isUnit_iff.mp mappedIsUnit
      have mappedShiftedComponents := Prod.isUnit_iff.mp mappedShiftedIsUnit
      exact ⟨⟨mappedComponents.1, mappedShiftedComponents.1⟩,
        ⟨mappedComponents.2, mappedShiftedComponents.2⟩⟩
    · intro earlierResidue _ laterResidue _ equalPairs
      exact ringEquivalence.injective equalPairs
    · intro pair pairIsInProduct
      have pairComponents := Finset.mem_product.mp pairIsInProduct
      have firstIsUnit := (Finset.mem_filter.mp pairComponents.1).2.1
      have firstShiftedIsUnit := (Finset.mem_filter.mp pairComponents.1).2.2
      have secondIsUnit := (Finset.mem_filter.mp pairComponents.2).2.1
      have secondShiftedIsUnit := (Finset.mem_filter.mp pairComponents.2).2.2
      refine ⟨ringEquivalence.symm pair, ?_, ringEquivalence.apply_symm_apply pair⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [unitsTransport]
        simp only [RingEquiv.apply_symm_apply]
        exact Prod.isUnit_iff.mpr ⟨firstIsUnit, secondIsUnit⟩
      · rw [unitsTransport]
        have shiftedPairEquation :
            ringEquivalence (ringEquivalence.symm pair + 2) = (pair.1 + 2, pair.2 + 2) := by
          rw [shiftedResidueTransport, RingEquiv.apply_symm_apply]
          rfl
        rw [shiftedPairEquation]
        exact Prod.isUnit_iff.mpr ⟨firstShiftedIsUnit, secondShiftedIsUnit⟩
  rw [filteredResiduesCountEqualsProductCount, Finset.card_product]

end PrimeNumbers
