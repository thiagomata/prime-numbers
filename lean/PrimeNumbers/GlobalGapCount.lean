import PrimeNumbers.CopyGapSurvival
import Mathlib.Data.Nat.GCD.BigOperators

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

def countTwoGapStartsCoprimeToPeriod (period : Nat) : Nat :=
  ((Finset.range period).filter (fun gapStart =>
    gapStart.Coprime period ∧ (gapStart + 2).Coprime period)).card

def acceptedCoprimeValuesInTwoPeriods (period : Nat) : List Nat :=
  (List.range (2 * period)).filter (fun value => decide (value.Coprime period))

def cyclicTwoGapStartsCoprimeToPeriod (period : Nat) : List Nat :=
  (linearTwoGapStarts (acceptedCoprimeValuesInTwoPeriods period)).filter
    (fun gapStart => decide (gapStart < period))

theorem coprime_to_installed_prime_product_iff_survives_every_filter
    (installedPrimes : Finset Nat) (value : Nat)
    (everyInstalledFactorIsPrime : ∀ prime ∈ installedPrimes, prime.Prime) :
    value.Coprime (installedPrimes.prod id) ↔
      ∀ prime ∈ installedPrimes, ¬ prime ∣ value := by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro valueIsCoprimeToEachPrime prime primeIsInstalled
    have installedPrimeIsPrime := everyInstalledFactorIsPrime prime primeIsInstalled
    exact installedPrimeIsPrime.coprime_iff_not_dvd.mp
      (valueIsCoprimeToEachPrime prime primeIsInstalled).symm
  · intro valueSurvivesEveryFilter prime primeIsInstalled
    have installedPrimeIsPrime := everyInstalledFactorIsPrime prime primeIsInstalled
    exact (installedPrimeIsPrime.coprime_iff_not_dvd.mpr
      (valueSurvivesEveryFilter prime primeIsInstalled)).symm

theorem accepted_coprime_values_in_two_periods_are_separated
    (period : Nat) (periodIsEven : 2 ∣ period) :
    (acceptedCoprimeValuesInTwoPeriods period).Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue) := by
  apply strictly_increasing_values_surviving_filter_two_are_separated
    (acceptedCoprimeValuesInTwoPeriods period)
  · unfold acceptedCoprimeValuesInTwoPeriods
    exact List.Pairwise.filter (fun value => decide (value.Coprime period)) List.pairwise_lt_range
  · intro value valueIsAccepted valueIsDivisibleByTwo
    change value ∈ (List.range (2 * period)).filter
      (fun candidate => decide (candidate.Coprime period)) at valueIsAccepted
    have valueIsCoprimeToPeriod : value.Coprime period := by
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp valueIsAccepted).2
    have twoWouldEqualOne : 2 = 1 :=
      Nat.eq_one_of_dvd_coprimes valueIsCoprimeToPeriod valueIsDivisibleByTwo periodIsEven
    omega

theorem cyclic_two_gap_start_membership_iff_coprime_endpoints
    (period gapStart : Nat) (periodIsAtLeastTwo : 2 ≤ period)
    (periodIsEven : 2 ∣ period) :
    gapStart ∈ cyclicTwoGapStartsCoprimeToPeriod period ↔
      gapStart < period ∧ gapStart.Coprime period ∧ (gapStart + 2).Coprime period := by
  have acceptedValuesAreSeparated :=
    accepted_coprime_values_in_two_periods_are_separated period periodIsEven
  unfold cyclicTwoGapStartsCoprimeToPeriod
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]
  rw [linear_two_gap_start_membership_iff_endpoints_in_separated_source
    (acceptedCoprimeValuesInTwoPeriods period) gapStart acceptedValuesAreSeparated]
  unfold acceptedCoprimeValuesInTwoPeriods
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨_, leftEndpointIsCoprime⟩, ⟨_, rightEndpointIsCoprime⟩⟩, startIsInFirstPeriod⟩
    exact ⟨startIsInFirstPeriod, leftEndpointIsCoprime, rightEndpointIsCoprime⟩
  · rintro ⟨startIsInFirstPeriod, leftEndpointIsCoprime, rightEndpointIsCoprime⟩
    have leftEndpointIsInTwoPeriods : gapStart < 2 * period := by omega
    have rightEndpointIsInTwoPeriods : gapStart + 2 < 2 * period := by
      calc
        gapStart + 2 < period + 2 := Nat.add_lt_add_right startIsInFirstPeriod 2
        _ ≤ period + period := Nat.add_le_add_left periodIsAtLeastTwo period
        _ = 2 * period := (two_mul period).symm
    exact ⟨⟨⟨leftEndpointIsInTwoPeriods, leftEndpointIsCoprime⟩,
      ⟨rightEndpointIsInTwoPeriods, rightEndpointIsCoprime⟩⟩, startIsInFirstPeriod⟩

theorem cyclic_two_gap_starts_have_no_duplicates (period : Nat) :
    (cyclicTwoGapStartsCoprimeToPeriod period).Nodup := by
  have acceptedValuesHaveNoDuplicates : (acceptedCoprimeValuesInTwoPeriods period).Nodup := by
    unfold acceptedCoprimeValuesInTwoPeriods
    exact List.Nodup.filter (fun value => decide (value.Coprime period)) List.nodup_range
  have scannedStartsHaveNoDuplicates :
      (linearTwoGapStarts (acceptedCoprimeValuesInTwoPeriods period)).Nodup :=
    (linear_two_gap_starts_form_sublist_of_accepted_values
      (acceptedCoprimeValuesInTwoPeriods period)).nodup acceptedValuesHaveNoDuplicates
  unfold cyclicTwoGapStartsCoprimeToPeriod
  exact List.Nodup.filter (fun gapStart => decide (gapStart < period)) scannedStartsHaveNoDuplicates

theorem cyclic_two_gap_start_count_equals_coprime_endpoint_count
    (period : Nat) (periodIsAtLeastTwo : 2 ≤ period) (periodIsEven : 2 ∣ period) :
    (cyclicTwoGapStartsCoprimeToPeriod period).length =
      countTwoGapStartsCoprimeToPeriod period := by
  have scannedStartsAreExactlyCountedResidues :
      (cyclicTwoGapStartsCoprimeToPeriod period).toFinset =
        (Finset.range period).filter (fun gapStart =>
          gapStart.Coprime period ∧ (gapStart + 2).Coprime period) := by
    ext gapStart
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    exact cyclic_two_gap_start_membership_iff_coprime_endpoints
      period gapStart periodIsAtLeastTwo periodIsEven
  calc
    (cyclicTwoGapStartsCoprimeToPeriod period).length =
        (cyclicTwoGapStartsCoprimeToPeriod period).toFinset.card :=
      (List.toFinset_card_of_nodup (cyclic_two_gap_starts_have_no_duplicates period)).symm
    _ = countTwoGapStartsCoprimeToPeriod period := by
      rw [scannedStartsAreExactlyCountedResidues]
      rfl

theorem coprime_two_gap_start_count_equals_unit_pair_residue_count
    (period : Nat) [NeZero period] :
    countTwoGapStartsCoprimeToPeriod period =
      ((Finset.univ : Finset (ZMod period)).filter
        (fun residue => IsUnit residue ∧ IsUnit (residue + 2))).card := by
  unfold countTwoGapStartsCoprimeToPeriod
  apply Finset.card_bij (fun (gapStart : Nat) _ => (gapStart : ZMod period))
  · intro gapStart gapStartIsCounted
    have endpointsAreCoprime := (Finset.mem_filter.mp gapStartIsCounted).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact (ZMod.isUnit_iff_coprime gapStart period).mpr endpointsAreCoprime.1
    · have shiftedEndpointIsUnit :=
        (ZMod.isUnit_iff_coprime (gapStart + 2) period).mpr endpointsAreCoprime.2
      simpa only [Nat.cast_add, Nat.cast_ofNat] using shiftedEndpointIsUnit
  · intro earlierStart earlierStartIsCounted laterStart laterStartIsCounted equalResidues
    have earlierStartIsBelowPeriod : earlierStart < period :=
      Finset.mem_range.mp (Finset.mem_filter.mp earlierStartIsCounted).1
    have laterStartIsBelowPeriod : laterStart < period :=
      Finset.mem_range.mp (Finset.mem_filter.mp laterStartIsCounted).1
    have equalRepresentatives := congrArg (fun residue : ZMod period => residue.val) equalResidues
    simpa only [ZMod.val_cast_of_lt earlierStartIsBelowPeriod,
      ZMod.val_cast_of_lt laterStartIsBelowPeriod] using equalRepresentatives
  · intro residue residueIsCounted
    have endpointsAreUnits := (Finset.mem_filter.mp residueIsCounted).2
    refine ⟨residue.val, ?_, ZMod.natCast_zmod_val residue⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt residue), ?_, ?_⟩
    · apply (ZMod.isUnit_iff_coprime residue.val period).mp
      simpa only [ZMod.natCast_zmod_val] using endpointsAreUnits.1
    · apply (ZMod.isUnit_iff_coprime (residue.val + 2) period).mp
      simpa only [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_zmod_val]
        using endpointsAreUnits.2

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

theorem count_two_gap_starts_multiplies_for_coprime_periods
    (firstPeriod secondPeriod : Nat) [NeZero firstPeriod] [NeZero secondPeriod]
    (periodsAreCoprime : firstPeriod.Coprime secondPeriod) :
    countTwoGapStartsCoprimeToPeriod (firstPeriod * secondPeriod) =
      countTwoGapStartsCoprimeToPeriod firstPeriod *
        countTwoGapStartsCoprimeToPeriod secondPeriod := by
  rw [coprime_two_gap_start_count_equals_unit_pair_residue_count (firstPeriod * secondPeriod),
    coprime_two_gap_start_count_equals_unit_pair_residue_count firstPeriod,
    coprime_two_gap_start_count_equals_unit_pair_residue_count secondPeriod]
  exact two_gap_start_residue_count_multiplies firstPeriod secondPeriod periodsAreCoprime

theorem count_two_gap_starts_multiplies_over_pairwise_coprime_factors
    (factors : List Nat) (noFactorIsZero : 0 ∉ factors)
    (factorsArePairwiseCoprime : factors.Pairwise Nat.Coprime) :
    countTwoGapStartsCoprimeToPeriod factors.prod =
      (factors.map countTwoGapStartsCoprimeToPeriod).prod := by
  revert noFactorIsZero factorsArePairwiseCoprime
  induction factors with
  | nil =>
      intro _ _
      decide
  | cons firstFactor remainingFactors countsMultiplyForRemainingFactors =>
      intro noFactorIsZero factorsArePairwiseCoprime
      have firstFactorIsNonzero : firstFactor ≠ 0 := by
        intro firstFactorIsZero
        apply noFactorIsZero
        exact List.mem_cons.mpr (Or.inl firstFactorIsZero.symm)
      have remainingFactorsHaveNoZero : 0 ∉ remainingFactors := by
        intro zeroIsInRemainingFactors
        exact noFactorIsZero (List.mem_cons_of_mem firstFactor zeroIsInRemainingFactors)
      have firstFactorIsCoprimeToEachRemainingFactor :
          ∀ factor ∈ remainingFactors, firstFactor.Coprime factor :=
        (List.pairwise_cons.mp factorsArePairwiseCoprime).1
      have remainingFactorsArePairwiseCoprime : remainingFactors.Pairwise Nat.Coprime :=
        (List.pairwise_cons.mp factorsArePairwiseCoprime).2
      have firstFactorIsCoprimeToRemainingProduct : firstFactor.Coprime remainingFactors.prod :=
        Nat.coprime_list_prod_right_iff.mpr firstFactorIsCoprimeToEachRemainingFactor
      letI : NeZero firstFactor := ⟨firstFactorIsNonzero⟩
      letI : NeZero remainingFactors.prod := ⟨List.prod_ne_zero remainingFactorsHaveNoZero⟩
      calc
        countTwoGapStartsCoprimeToPeriod (firstFactor :: remainingFactors).prod =
            countTwoGapStartsCoprimeToPeriod firstFactor *
              countTwoGapStartsCoprimeToPeriod remainingFactors.prod := by
          simpa only [List.prod_cons] using
            count_two_gap_starts_multiplies_for_coprime_periods firstFactor remainingFactors.prod
              firstFactorIsCoprimeToRemainingProduct
        _ = countTwoGapStartsCoprimeToPeriod firstFactor *
              (remainingFactors.map countTwoGapStartsCoprimeToPeriod).prod := by
          rw [countsMultiplyForRemainingFactors remainingFactorsHaveNoZero
            remainingFactorsArePairwiseCoprime]
        _ = ((firstFactor :: remainingFactors).map countTwoGapStartsCoprimeToPeriod).prod := by
          simp only [List.map_cons, List.prod_cons]

theorem count_two_gap_starts_for_prime
    (prime : Nat) (primeIsPrime : prime.Prime) :
    countTwoGapStartsCoprimeToPeriod prime = if prime = 2 then 1 else prime - 2 := by
  by_cases primeIsTwo : prime = 2
  · subst prime
    decide
  · have primeIsAtLeastTwo : 2 ≤ prime := primeIsPrime.two_le
    have primeIsGreaterThanTwo : 2 < prime := by omega
    letI : NeZero prime := ⟨primeIsPrime.ne_zero⟩
    rw [if_neg primeIsTwo, coprime_two_gap_start_count_equals_unit_pair_residue_count prime]
    exact odd_prime_two_gap_start_residue_count prime primeIsPrime primeIsGreaterThanTwo

theorem count_two_gap_starts_for_prime_factors
    (installedPrimes : Finset Nat)
    (everyInstalledFactorIsPrime : ∀ prime ∈ installedPrimes, prime.Prime) :
    countTwoGapStartsCoprimeToPeriod (installedPrimes.prod id) =
      installedPrimes.prod (fun prime => if prime = 2 then 1 else prime - 2) := by
  have noInstalledPrimeIsZero : 0 ∉ installedPrimes.toList := by
    intro zeroIsInPrimeList
    have zeroIsPrime : Nat.Prime 0 :=
      everyInstalledFactorIsPrime 0 (Finset.mem_toList.mp zeroIsInPrimeList)
    exact zeroIsPrime.ne_zero rfl
  have installedPrimesArePairwiseCoprime : installedPrimes.toList.Pairwise Nat.Coprime := by
    apply installedPrimes.nodup_toList.pairwise_of_forall_ne
    intro firstPrime firstPrimeIsInList secondPrime secondPrimeIsInList primesAreDistinct
    have firstPrimeIsPrime :=
      everyInstalledFactorIsPrime firstPrime (Finset.mem_toList.mp firstPrimeIsInList)
    have secondPrimeIsPrime :=
      everyInstalledFactorIsPrime secondPrime (Finset.mem_toList.mp secondPrimeIsInList)
    exact (Nat.coprime_primes firstPrimeIsPrime secondPrimeIsPrime).mpr primesAreDistinct
  have countsMultiplyOverInstalledPrimes :=
    count_two_gap_starts_multiplies_over_pairwise_coprime_factors installedPrimes.toList
      noInstalledPrimeIsZero installedPrimesArePairwiseCoprime
  rw [Finset.prod_toList, Finset.prod_map_toList] at countsMultiplyOverInstalledPrimes
  change countTwoGapStartsCoprimeToPeriod (installedPrimes.prod (fun prime => prime)) = _
  rw [countsMultiplyOverInstalledPrimes]
  apply Finset.prod_congr rfl
  intro prime primeIsInstalled
  exact count_two_gap_starts_for_prime prime (everyInstalledFactorIsPrime prime primeIsInstalled)

theorem count_two_gap_starts_equals_product_over_odd_prime_factors
    (installedPrimes : Finset Nat)
    (everyInstalledFactorIsPrime : ∀ prime ∈ installedPrimes, prime.Prime) :
    countTwoGapStartsCoprimeToPeriod (installedPrimes.prod id) =
      (installedPrimes.filter (fun prime => 2 < prime)).prod (fun prime => prime - 2) := by
  rw [count_two_gap_starts_for_prime_factors installedPrimes everyInstalledFactorIsPrime,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro prime primeIsInstalled
  have primeIsAtLeastTwo : 2 ≤ prime :=
    (everyInstalledFactorIsPrime prime primeIsInstalled).two_le
  by_cases primeIsTwo : prime = 2
  · simp [primeIsTwo]
  · have primeIsGreaterThanTwo : 2 < prime := by omega
    simp [primeIsTwo, primeIsGreaterThanTwo]

theorem count_two_gap_starts_for_primes_below_stage (stageHead : Nat) :
    countTwoGapStartsCoprimeToPeriod
        (((Finset.range stageHead).filter Nat.Prime).prod id) =
      ((Finset.range stageHead).filter
        (fun prime => prime.Prime ∧ 2 < prime)).prod (fun prime => prime - 2) := by
  have everyInstalledFactorIsPrime :
      ∀ prime ∈ (Finset.range stageHead).filter Nat.Prime, prime.Prime := by
    intro prime primeIsInstalled
    exact (Finset.mem_filter.mp primeIsInstalled).2
  have oddPrimeProductCount := count_two_gap_starts_equals_product_over_odd_prime_factors
    ((Finset.range stageHead).filter Nat.Prime) everyInstalledFactorIsPrime
  rw [Finset.filter_filter] at oddPrimeProductCount
  exact oddPrimeProductCount

theorem cyclic_two_gap_count_for_installed_primes
    (installedPrimes : Finset Nat)
    (everyInstalledFactorIsPrime : ∀ prime ∈ installedPrimes, prime.Prime)
    (filterTwoIsInstalled : 2 ∈ installedPrimes) :
    (cyclicTwoGapStartsCoprimeToPeriod (installedPrimes.prod id)).length =
      (installedPrimes.filter (fun prime => 2 < prime)).prod (fun prime => prime - 2) := by
  have installedPeriodIsNonzero : installedPrimes.prod id ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro prime primeIsInstalled
    exact (everyInstalledFactorIsPrime prime primeIsInstalled).ne_zero
  have installedPeriodIsEven : 2 ∣ installedPrimes.prod id :=
    Finset.dvd_prod_of_mem id filterTwoIsInstalled
  have installedPeriodIsPositive : 0 < installedPrimes.prod id :=
    Nat.pos_of_ne_zero installedPeriodIsNonzero
  have installedPeriodIsAtLeastTwo : 2 ≤ installedPrimes.prod id :=
    Nat.le_of_dvd installedPeriodIsPositive installedPeriodIsEven
  rw [cyclic_two_gap_start_count_equals_coprime_endpoint_count
    (installedPrimes.prod id) installedPeriodIsAtLeastTwo installedPeriodIsEven]
  exact count_two_gap_starts_equals_product_over_odd_prime_factors
    installedPrimes everyInstalledFactorIsPrime

theorem cyclic_two_gap_count_for_primes_below_stage
    (stageHead : Nat) (filterTwoIsBelowStage : 2 < stageHead) :
    (cyclicTwoGapStartsCoprimeToPeriod
      (((Finset.range stageHead).filter Nat.Prime).prod id)).length =
      ((Finset.range stageHead).filter
        (fun prime => prime.Prime ∧ 2 < prime)).prod (fun prime => prime - 2) := by
  have everyInstalledFactorIsPrime :
      ∀ prime ∈ (Finset.range stageHead).filter Nat.Prime, prime.Prime := by
    intro prime primeIsInstalled
    exact (Finset.mem_filter.mp primeIsInstalled).2
  have filterTwoIsInstalled : 2 ∈ (Finset.range stageHead).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr filterTwoIsBelowStage, Nat.prime_two⟩
  have cyclicCountFormula := cyclic_two_gap_count_for_installed_primes
    ((Finset.range stageHead).filter Nat.Prime) everyInstalledFactorIsPrime filterTwoIsInstalled
  rw [Finset.filter_filter] at cyclicCountFormula
  exact cyclicCountFormula

theorem cyclic_two_gap_count_is_positive_for_installed_primes
    (installedPrimes : Finset Nat)
    (everyInstalledFactorIsPrime : ∀ prime ∈ installedPrimes, prime.Prime)
    (filterTwoIsInstalled : 2 ∈ installedPrimes) :
    0 < (cyclicTwoGapStartsCoprimeToPeriod (installedPrimes.prod id)).length := by
  rw [cyclic_two_gap_count_for_installed_primes
    installedPrimes everyInstalledFactorIsPrime filterTwoIsInstalled]
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro prime primeIsInOddPrimeFilter
  have primeIsGreaterThanTwo : 2 < prime := (Finset.mem_filter.mp primeIsInOddPrimeFilter).2
  omega

end PrimeNumbers
