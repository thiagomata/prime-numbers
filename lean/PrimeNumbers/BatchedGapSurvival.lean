import PrimeNumbers.GlobalGapCount

namespace PrimeNumbers

theorem copied_gap_start_residue_map_is_bijective
    (gapStart oldPeriod batchPeriod : Nat)
    (periodIsCoprimeToBatch : oldPeriod.Coprime batchPeriod) :
    Function.Bijective (fun copyIndexResidue : ZMod batchPeriod =>
      (gapStart : ZMod batchPeriod) + copyIndexResidue * (oldPeriod : ZMod batchPeriod)) := by
  let multiplicationByOldPeriod : Equiv.Perm (ZMod batchPeriod) :=
    (ZMod.unitOfCoprime oldPeriod periodIsCoprimeToBatch).mulRight
  let translationByGapStart : Equiv.Perm (ZMod batchPeriod) :=
    Equiv.addLeft (gapStart : ZMod batchPeriod)
  exact (multiplicationByOldPeriod.trans translationByGapStart).bijective

theorem copied_two_gap_residue_count_equals_batch_endpoint_count
    (gapStart oldPeriod batchPeriod : Nat) [NeZero batchPeriod]
    (periodIsCoprimeToBatch : oldPeriod.Coprime batchPeriod) :
    ((Finset.univ : Finset (ZMod batchPeriod)).filter (fun copyIndexResidue =>
      let copiedStart := (gapStart : ZMod batchPeriod) +
        copyIndexResidue * (oldPeriod : ZMod batchPeriod)
      IsUnit copiedStart ∧ IsUnit (copiedStart + 2))).card =
        countTwoGapStartsCoprimeToPeriod batchPeriod := by
  rw [coprime_two_gap_start_count_equals_unit_pair_residue_count batchPeriod]
  have copyResidueMapIsBijective :=
    copied_gap_start_residue_map_is_bijective gapStart oldPeriod batchPeriod periodIsCoprimeToBatch
  apply Finset.card_bij (fun (copyIndexResidue : ZMod batchPeriod) _ =>
    (gapStart : ZMod batchPeriod) + copyIndexResidue * (oldPeriod : ZMod batchPeriod))
  · intro copyIndexResidue copyIndexSurvives
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp copyIndexSurvives).2⟩
  · intro firstCopyIndex _ secondCopyIndex _ copiedStartsAreEqual
    exact copyResidueMapIsBijective.1 copiedStartsAreEqual
  · intro copiedStart copiedStartSurvives
    obtain ⟨copyIndexResidue, copyIndexMapsToStart⟩ := copyResidueMapIsBijective.2 copiedStart
    dsimp only at copyIndexMapsToStart
    refine ⟨copyIndexResidue, ?_, copyIndexMapsToStart⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    rw [copyIndexMapsToStart]
    exact (Finset.mem_filter.mp copiedStartSurvives).2

theorem copied_two_gap_endpoint_count_in_complete_batch_run
    (gapStart oldPeriod batchPeriod firstCopyIndex : Nat) [NeZero batchPeriod]
    (periodIsCoprimeToBatch : oldPeriod.Coprime batchPeriod) :
    ((Finset.Ico firstCopyIndex (firstCopyIndex + batchPeriod)).filter (fun copyIndex : Nat =>
      let copiedStart := gapStart + copyIndex * oldPeriod
      copiedStart.Coprime batchPeriod ∧ (copiedStart + 2).Coprime batchPeriod)).card =
        countTwoGapStartsCoprimeToPeriod batchPeriod := by
  let survivesBatch : ZMod batchPeriod → Prop := fun copyIndexResidue =>
    let copiedStart := (gapStart : ZMod batchPeriod) +
      copyIndexResidue * (oldPeriod : ZMod batchPeriod)
    IsUnit copiedStart ∧ IsUnit (copiedStart + 2)
  have naturalEndpointPredicateAgrees (copyIndex : Nat) :
      survivesBatch (copyIndex : ZMod batchPeriod) ↔
        (gapStart + copyIndex * oldPeriod).Coprime batchPeriod ∧
          (gapStart + copyIndex * oldPeriod + 2).Coprime batchPeriod := by
    dsimp only [survivesBatch]
    have castCopiedStart :
        ((gapStart + copyIndex * oldPeriod : Nat) : ZMod batchPeriod) =
          (gapStart : ZMod batchPeriod) +
            (copyIndex : ZMod batchPeriod) * (oldPeriod : ZMod batchPeriod) := by
      simp only [Nat.cast_add, Nat.cast_mul]
    have castCopiedRightEndpoint :
        ((gapStart + copyIndex * oldPeriod + 2 : Nat) : ZMod batchPeriod) =
          (gapStart : ZMod batchPeriod) +
            (copyIndex : ZMod batchPeriod) * (oldPeriod : ZMod batchPeriod) + 2 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [← castCopiedRightEndpoint, ← castCopiedStart,
      ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]
  have naturalRunAndResiduesAgree := complete_copy_run_and_residue_class_counts_agree
    batchPeriod firstCopyIndex survivesBatch
  have residueSurvivorCount := copied_two_gap_residue_count_equals_batch_endpoint_count
    gapStart oldPeriod batchPeriod periodIsCoprimeToBatch
  have naturalRunHasCanonicalCount := naturalRunAndResiduesAgree.trans residueSurvivorCount
  simpa only [naturalEndpointPredicateAgrees] using naturalRunHasCanonicalCount

theorem copied_two_gap_endpoint_count_surviving_prime_batch
    (gapStart oldPeriod firstCopyIndex : Nat) (incomingPrimes : Finset Nat)
    (everyIncomingFilterIsOddPrime :
      ∀ prime ∈ incomingPrimes, prime.Prime ∧ 2 < prime)
    (periodIsCoprimeToBatch : oldPeriod.Coprime (incomingPrimes.prod id)) :
    ((Finset.Ico firstCopyIndex (firstCopyIndex + incomingPrimes.prod id)).filter
      (fun copyIndex : Nat =>
        let copiedStart := gapStart + copyIndex * oldPeriod
        ∀ prime ∈ incomingPrimes, ¬ prime ∣ copiedStart ∧ ¬ prime ∣ copiedStart + 2)).card =
          incomingPrimes.prod (fun prime => prime - 2) := by
  have everyIncomingFilterIsPrime : ∀ prime ∈ incomingPrimes, prime.Prime := by
    intro prime primeIsIncoming
    exact (everyIncomingFilterIsOddPrime prime primeIsIncoming).1
  have everyIncomingFilterIsGreaterThanTwo : ∀ prime ∈ incomingPrimes, 2 < prime := by
    intro prime primeIsIncoming
    exact (everyIncomingFilterIsOddPrime prime primeIsIncoming).2
  have batchProductIsNonzero : incomingPrimes.prod id ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro prime primeIsIncoming
    exact (everyIncomingFilterIsPrime prime primeIsIncoming).ne_zero
  letI : NeZero (incomingPrimes.prod id) := ⟨batchProductIsNonzero⟩
  have endpointSurvivalMatchesBatchCoprimality (copyIndex : Nat) :
      (∀ prime ∈ incomingPrimes,
        ¬ prime ∣ gapStart + copyIndex * oldPeriod ∧
          ¬ prime ∣ gapStart + copyIndex * oldPeriod + 2) ↔
        (gapStart + copyIndex * oldPeriod).Coprime (incomingPrimes.prod id) ∧
          (gapStart + copyIndex * oldPeriod + 2).Coprime (incomingPrimes.prod id) := by
    rw [coprime_to_installed_prime_product_iff_survives_every_filter incomingPrimes
      (gapStart + copyIndex * oldPeriod) everyIncomingFilterIsPrime,
      coprime_to_installed_prime_product_iff_survives_every_filter incomingPrimes
        (gapStart + copyIndex * oldPeriod + 2) everyIncomingFilterIsPrime]
    simp only [forall_and]
  have completeBatchRunCount := copied_two_gap_endpoint_count_in_complete_batch_run
    gapStart oldPeriod (incomingPrimes.prod id) firstCopyIndex periodIsCoprimeToBatch
  calc
    ((Finset.Ico firstCopyIndex (firstCopyIndex + incomingPrimes.prod id)).filter
      (fun copyIndex : Nat =>
        let copiedStart := gapStart + copyIndex * oldPeriod
        ∀ prime ∈ incomingPrimes, ¬ prime ∣ copiedStart ∧ ¬ prime ∣ copiedStart + 2)).card =
        countTwoGapStartsCoprimeToPeriod (incomingPrimes.prod id) := by
      simpa only [← endpointSurvivalMatchesBatchCoprimality] using completeBatchRunCount
    _ = incomingPrimes.prod (fun prime => prime - 2) := by
      rw [count_two_gap_starts_equals_product_over_odd_prime_factors
        incomingPrimes everyIncomingFilterIsPrime,
        Finset.filter_eq_self.mpr everyIncomingFilterIsGreaterThanTwo]

theorem copied_canonical_start_is_below_combined_period
    (gapStart oldPeriod batchPeriod copyIndex : Nat)
    (startIsInOldPeriod : gapStart < oldPeriod)
    (copyIndexIsInBatch : copyIndex < batchPeriod) :
    gapStart + copyIndex * oldPeriod < oldPeriod * batchPeriod := by
  calc
    gapStart + copyIndex * oldPeriod < oldPeriod + copyIndex * oldPeriod :=
      Nat.add_lt_add_right startIsInOldPeriod (copyIndex * oldPeriod)
    _ = (copyIndex + 1) * oldPeriod := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_comm oldPeriod (copyIndex * oldPeriod)
    _ ≤ batchPeriod * oldPeriod :=
      Nat.mul_le_mul_right oldPeriod (Nat.succ_le_of_lt copyIndexIsInBatch)
    _ = oldPeriod * batchPeriod := Nat.mul_comm batchPeriod oldPeriod

theorem copied_cyclic_two_gap_occurs_iff_batch_endpoints_survive
    (gapStart oldPeriod batchPeriod copyIndex : Nat)
    (oldPeriodIsAtLeastTwo : 2 ≤ oldPeriod) (oldPeriodIsEven : 2 ∣ oldPeriod)
    (oldGapOccurs : gapStart ∈ cyclicTwoGapStartsCoprimeToPeriod oldPeriod)
    (copyIndexIsInBatch : copyIndex < batchPeriod) :
    gapStart + copyIndex * oldPeriod ∈
        cyclicTwoGapStartsCoprimeToPeriod (oldPeriod * batchPeriod) ↔
      (gapStart + copyIndex * oldPeriod).Coprime batchPeriod ∧
        (gapStart + copyIndex * oldPeriod + 2).Coprime batchPeriod := by
  have originalGapEndpointFacts :=
    (cyclic_two_gap_start_membership_iff_coprime_endpoints
      oldPeriod gapStart oldPeriodIsAtLeastTwo oldPeriodIsEven).mp oldGapOccurs
  have copiedStartIsInCombinedPeriod := copied_canonical_start_is_below_combined_period
    gapStart oldPeriod batchPeriod copyIndex originalGapEndpointFacts.1 copyIndexIsInBatch
  have batchPeriodIsPositive : 0 < batchPeriod :=
    lt_of_le_of_lt (Nat.zero_le copyIndex) copyIndexIsInBatch
  have oldPeriodFitsInCombinedPeriod : oldPeriod ≤ oldPeriod * batchPeriod := by
    calc
      oldPeriod = oldPeriod * 1 := (Nat.mul_one oldPeriod).symm
      _ ≤ oldPeriod * batchPeriod :=
        Nat.mul_le_mul_left oldPeriod (Nat.succ_le_of_lt batchPeriodIsPositive)
  have combinedPeriodIsAtLeastTwo : 2 ≤ oldPeriod * batchPeriod :=
    le_trans oldPeriodIsAtLeastTwo oldPeriodFitsInCombinedPeriod
  have combinedPeriodIsEven : 2 ∣ oldPeriod * batchPeriod :=
    dvd_mul_of_dvd_left oldPeriodIsEven batchPeriod
  have leftEndpointRetainsOldCoprimality :
      (gapStart + copyIndex * oldPeriod).Coprime oldPeriod :=
    (Nat.coprime_add_mul_right_left gapStart oldPeriod copyIndex).mpr originalGapEndpointFacts.2.1
  have rightEndpointRetainsOldCoprimality :
      (gapStart + copyIndex * oldPeriod + 2).Coprime oldPeriod := by
    rw [Nat.add_right_comm gapStart (copyIndex * oldPeriod) 2,
      Nat.coprime_add_mul_right_left]
    exact originalGapEndpointFacts.2.2
  rw [cyclic_two_gap_start_membership_iff_coprime_endpoints
    (oldPeriod * batchPeriod) (gapStart + copyIndex * oldPeriod)
      combinedPeriodIsAtLeastTwo combinedPeriodIsEven,
    Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  constructor
  · intro survivesCombined
    exact ⟨survivesCombined.2.1.2, survivesCombined.2.2.2⟩
  · rintro ⟨copiedStartSurvivesBatch, copiedEndSurvivesBatch⟩
    exact ⟨copiedStartIsInCombinedPeriod,
      ⟨⟨leftEndpointRetainsOldCoprimality, copiedStartSurvivesBatch⟩,
        rightEndpointRetainsOldCoprimality, copiedEndSurvivesBatch⟩⟩

theorem copied_two_gap_survivor_count_in_complete_batch_run
    (gapStart oldPeriod : Nat) (incomingPrimes : Finset Nat)
    (oldPeriodIsAtLeastTwo : 2 ≤ oldPeriod) (oldPeriodIsEven : 2 ∣ oldPeriod)
    (oldGapOccurs : gapStart ∈ cyclicTwoGapStartsCoprimeToPeriod oldPeriod)
    (everyIncomingFilterIsOddPrime :
      ∀ prime ∈ incomingPrimes, prime.Prime ∧ 2 < prime)
    (periodIsCoprimeToBatch : oldPeriod.Coprime (incomingPrimes.prod id)) :
    ((Finset.range (incomingPrimes.prod id)).filter (fun copyIndex : Nat =>
      gapStart + copyIndex * oldPeriod ∈
        cyclicTwoGapStartsCoprimeToPeriod (oldPeriod * incomingPrimes.prod id))).card =
      incomingPrimes.prod (fun prime => prime - 2) := by
  have everyIncomingFilterIsPrime : ∀ prime ∈ incomingPrimes, prime.Prime := by
    intro prime primeIsIncoming
    exact (everyIncomingFilterIsOddPrime prime primeIsIncoming).1
  have everyIncomingFilterIsGreaterThanTwo : ∀ prime ∈ incomingPrimes, 2 < prime := by
    intro prime primeIsIncoming
    exact (everyIncomingFilterIsOddPrime prime primeIsIncoming).2
  have batchPeriodIsNonzero : incomingPrimes.prod id ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro prime primeIsIncoming
    exact (everyIncomingFilterIsPrime prime primeIsIncoming).ne_zero
  letI : NeZero (incomingPrimes.prod id) := ⟨batchPeriodIsNonzero⟩
  have survivorPredicateMatchesEndpointPredicate :
      (Finset.range (incomingPrimes.prod id)).filter (fun copyIndex : Nat =>
        gapStart + copyIndex * oldPeriod ∈
          cyclicTwoGapStartsCoprimeToPeriod (oldPeriod * incomingPrimes.prod id)) =
      (Finset.range (incomingPrimes.prod id)).filter (fun copyIndex : Nat =>
        let copiedStart := gapStart + copyIndex * oldPeriod
        copiedStart.Coprime (incomingPrimes.prod id) ∧
          (copiedStart + 2).Coprime (incomingPrimes.prod id)) := by
    apply Finset.filter_congr
    intro copyIndex copyIndexInRange
    exact copied_cyclic_two_gap_occurs_iff_batch_endpoints_survive
      gapStart oldPeriod (incomingPrimes.prod id) copyIndex oldPeriodIsAtLeastTwo
      oldPeriodIsEven oldGapOccurs (Finset.mem_range.mp copyIndexInRange)
  have completeRunEndpointCount :
      ((Finset.range (incomingPrimes.prod id)).filter (fun copyIndex : Nat =>
        let copiedStart := gapStart + copyIndex * oldPeriod
        copiedStart.Coprime (incomingPrimes.prod id) ∧
          (copiedStart + 2).Coprime (incomingPrimes.prod id))).card =
      countTwoGapStartsCoprimeToPeriod (incomingPrimes.prod id) := by
    simpa only [Nat.zero_add, Nat.Ico_zero_eq_range] using
      copied_two_gap_endpoint_count_in_complete_batch_run
        gapStart oldPeriod (incomingPrimes.prod id) 0 periodIsCoprimeToBatch
  rw [survivorPredicateMatchesEndpointPredicate, completeRunEndpointCount,
    count_two_gap_starts_equals_product_over_odd_prime_factors incomingPrimes
      everyIncomingFilterIsPrime,
    Finset.filter_eq_self.mpr everyIncomingFilterIsGreaterThanTwo]

theorem copied_start_families_from_distinct_old_starts_are_disjoint
    (firstGapStart secondGapStart oldPeriod firstCopyIndex secondCopyIndex : Nat)
    (firstStartIsBelowPeriod : firstGapStart < oldPeriod)
    (secondStartIsBelowPeriod : secondGapStart < oldPeriod)
    (startsAreDistinct : firstGapStart ≠ secondGapStart) :
    firstGapStart + firstCopyIndex * oldPeriod ≠
      secondGapStart + secondCopyIndex * oldPeriod := by
  intro equalStarts
  apply startsAreDistinct
  have congruentStarts : firstGapStart ≡ secondGapStart [MOD oldPeriod] := by
    show firstGapStart % oldPeriod = secondGapStart % oldPeriod
    have equalResidues := congrArg (fun value => value % oldPeriod) equalStarts
    dsimp only at equalResidues
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at equalResidues
  exact Nat.ModEq.eq_of_lt_of_lt congruentStarts firstStartIsBelowPeriod secondStartIsBelowPeriod

theorem cyclic_two_gap_count_multiplies_by_prime_batch
    (oldPeriod : Nat) (incomingPrimes : Finset Nat)
    (oldPeriodIsAtLeastTwo : 2 ≤ oldPeriod) (oldPeriodIsEven : 2 ∣ oldPeriod)
    (everyIncomingFilterIsOddPrime :
      ∀ prime ∈ incomingPrimes, prime.Prime ∧ 2 < prime)
    (periodIsCoprimeToBatch : oldPeriod.Coprime (incomingPrimes.prod id)) :
    (cyclicTwoGapStartsCoprimeToPeriod (oldPeriod * incomingPrimes.prod id)).length =
      (cyclicTwoGapStartsCoprimeToPeriod oldPeriod).length *
        incomingPrimes.prod (fun prime => prime - 2) := by
  have everyIncomingFilterIsPrime : ∀ prime ∈ incomingPrimes, prime.Prime := by
    intro prime primeIsIncoming
    exact (everyIncomingFilterIsOddPrime prime primeIsIncoming).1
  have everyIncomingFilterIsGreaterThanTwo : ∀ prime ∈ incomingPrimes, 2 < prime := by
    intro prime primeIsIncoming
    exact (everyIncomingFilterIsOddPrime prime primeIsIncoming).2
  have batchPeriodIsNonzero : incomingPrimes.prod id ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro prime primeIsIncoming
    exact (everyIncomingFilterIsPrime prime primeIsIncoming).ne_zero
  letI : NeZero (incomingPrimes.prod id) := ⟨batchPeriodIsNonzero⟩
  have oldPeriodIsNonzero : oldPeriod ≠ 0 := by omega
  letI : NeZero oldPeriod := ⟨oldPeriodIsNonzero⟩
  have combinedPeriodIsAtLeastTwo : 2 ≤ oldPeriod * incomingPrimes.prod id := by
    calc
      2 = 2 * 1 := (Nat.mul_one 2).symm
      _ ≤ oldPeriod * incomingPrimes.prod id :=
        Nat.mul_le_mul oldPeriodIsAtLeastTwo
          (Nat.one_le_iff_ne_zero.mpr batchPeriodIsNonzero)
  have combinedPeriodIsEven : 2 ∣ oldPeriod * incomingPrimes.prod id :=
    dvd_mul_of_dvd_left oldPeriodIsEven (incomingPrimes.prod id)
  calc
    (cyclicTwoGapStartsCoprimeToPeriod (oldPeriod * incomingPrimes.prod id)).length =
        countTwoGapStartsCoprimeToPeriod (oldPeriod * incomingPrimes.prod id) :=
      cyclic_two_gap_start_count_equals_coprime_endpoint_count
        (oldPeriod * incomingPrimes.prod id) combinedPeriodIsAtLeastTwo combinedPeriodIsEven
    _ = countTwoGapStartsCoprimeToPeriod oldPeriod *
          countTwoGapStartsCoprimeToPeriod (incomingPrimes.prod id) := by
      simp only [coprime_two_gap_start_count_equals_unit_pair_residue_count]
      exact two_gap_start_residue_count_multiplies oldPeriod (incomingPrimes.prod id)
        periodIsCoprimeToBatch
    _ = (cyclicTwoGapStartsCoprimeToPeriod oldPeriod).length *
          incomingPrimes.prod (fun prime => prime - 2) := by
      rw [← cyclic_two_gap_start_count_equals_coprime_endpoint_count oldPeriod
          oldPeriodIsAtLeastTwo oldPeriodIsEven,
        count_two_gap_starts_equals_product_over_odd_prime_factors incomingPrimes
          everyIncomingFilterIsPrime,
        Finset.filter_eq_self.mpr everyIncomingFilterIsGreaterThanTwo]

theorem combined_period_two_gap_start_decomposes_into_old_start_and_copy_index
    (oldPeriod batchPeriod combinedStart : Nat)
    (oldPeriodIsAtLeastTwo : 2 ≤ oldPeriod) (oldPeriodIsEven : 2 ∣ oldPeriod)
    (combinedStartIsInCombinedPeriod : combinedStart < oldPeriod * batchPeriod)
    (combinedStartIsCoprime : combinedStart.Coprime (oldPeriod * batchPeriod))
    (combinedRightEndpointIsCoprime :
      (combinedStart + 2).Coprime (oldPeriod * batchPeriod)) :
    combinedStart % oldPeriod ∈ cyclicTwoGapStartsCoprimeToPeriod oldPeriod ∧
      combinedStart / oldPeriod < batchPeriod := by
  let oldStart := combinedStart % oldPeriod
  let copyIndex := combinedStart / oldPeriod
  have oldPeriodIsPositive : 0 < oldPeriod := by omega
  have combinedStartDecomposition : combinedStart = oldStart + copyIndex * oldPeriod := by
    dsimp only [oldStart, copyIndex]
    rw [Nat.mul_comm]
    exact (Nat.mod_add_div combinedStart oldPeriod).symm
  have oldStartIsBelowPeriod : oldStart < oldPeriod :=
    Nat.mod_lt _ oldPeriodIsPositive
  constructor
  · apply (cyclic_two_gap_start_membership_iff_coprime_endpoints
      oldPeriod oldStart oldPeriodIsAtLeastTwo oldPeriodIsEven).mpr
    refine ⟨oldStartIsBelowPeriod, ?_, ?_⟩
    · have combinedStartIsCoprimeToOldPeriod : combinedStart.Coprime oldPeriod :=
        combinedStartIsCoprime.coprime_dvd_right (dvd_mul_right oldPeriod batchPeriod)
      exact (Nat.coprime_add_mul_right_left oldStart oldPeriod copyIndex).mp (by
        rw [← combinedStartDecomposition]
        exact combinedStartIsCoprimeToOldPeriod)
    · have combinedRightEndpointIsCoprimeToOldPeriod :
          (combinedStart + 2).Coprime oldPeriod :=
        combinedRightEndpointIsCoprime.coprime_dvd_right (dvd_mul_right oldPeriod batchPeriod)
      have rightEndpointDecomposition : combinedStart + 2 =
          (oldStart + 2) + copyIndex * oldPeriod := by
        rw [combinedStartDecomposition]
        exact Nat.add_right_comm oldStart (copyIndex * oldPeriod) 2
      exact (Nat.coprime_add_mul_right_left (oldStart + 2) oldPeriod copyIndex).mp (by
        rw [← rightEndpointDecomposition]
        exact combinedRightEndpointIsCoprimeToOldPeriod)
  · dsimp only [copyIndex]
    rw [Nat.div_lt_iff_lt_mul oldPeriodIsPositive]
    rwa [Nat.mul_comm] at combinedStartIsInCombinedPeriod

theorem combined_period_two_gap_starts_are_lifted_old_starts
    (oldPeriod batchPeriod : Nat)
    (oldPeriodIsAtLeastTwo : 2 ≤ oldPeriod) (oldPeriodIsEven : 2 ∣ oldPeriod)
    (batchPeriodIsPositive : 0 < batchPeriod) :
    ∀ combinedStart ∈
        (cyclicTwoGapStartsCoprimeToPeriod (oldPeriod * batchPeriod)).toFinset,
      combinedStart ∈ (cyclicTwoGapStartsCoprimeToPeriod oldPeriod).toFinset.biUnion
        (fun oldStart => (Finset.range batchPeriod).image
          (fun copyIndex => oldStart + copyIndex * oldPeriod)) := by
  intro combinedStart combinedStartIsInNewStarts
  have combinedPeriodIsAtLeastTwo : 2 ≤ oldPeriod * batchPeriod := by
    calc
      2 = 2 * 1 := (Nat.mul_one 2).symm
      _ ≤ oldPeriod * batchPeriod :=
        Nat.mul_le_mul oldPeriodIsAtLeastTwo (Nat.succ_le_of_lt batchPeriodIsPositive)
  have combinedPeriodIsEven : 2 ∣ oldPeriod * batchPeriod :=
    dvd_mul_of_dvd_left oldPeriodIsEven batchPeriod
  have combinedStartEndpointFacts :=
    (cyclic_two_gap_start_membership_iff_coprime_endpoints
      (oldPeriod * batchPeriod) combinedStart combinedPeriodIsAtLeastTwo
      combinedPeriodIsEven).mp (List.mem_toFinset.mp combinedStartIsInNewStarts)
  obtain ⟨oldStartIsInOldStarts, copyIndexIsInBatch⟩ :=
    combined_period_two_gap_start_decomposes_into_old_start_and_copy_index
      oldPeriod batchPeriod combinedStart oldPeriodIsAtLeastTwo oldPeriodIsEven
      combinedStartEndpointFacts.1 combinedStartEndpointFacts.2.1
      combinedStartEndpointFacts.2.2
  refine Finset.mem_biUnion.mpr ⟨combinedStart % oldPeriod,
    List.mem_toFinset.mpr oldStartIsInOldStarts, ?_⟩
  refine Finset.mem_image.mpr ⟨combinedStart / oldPeriod,
    Finset.mem_range.mpr copyIndexIsInBatch, ?_⟩
  rw [Nat.mul_comm (combinedStart / oldPeriod) oldPeriod, Nat.mod_add_div]

/--
Exact lifted-copy partition for one prime batch. Combined-period two-gap starts
are precisely the surviving lifted copies of old-period two-gap starts, where
survival means the copied start is itself an actual combined-period two-gap.
Only endpoint-surviving copies appear, so the union is not over all copies.
-/
theorem combined_period_two_gap_starts_equal_surviving_lifted_old_starts
    (oldPeriod batchPeriod : Nat)
    (oldPeriodIsAtLeastTwo : 2 ≤ oldPeriod) (oldPeriodIsEven : 2 ∣ oldPeriod)
    (batchPeriodIsPositive : 0 < batchPeriod) :
    (cyclicTwoGapStartsCoprimeToPeriod (oldPeriod * batchPeriod)).toFinset =
      (cyclicTwoGapStartsCoprimeToPeriod oldPeriod).toFinset.biUnion
        (fun oldStart => ((Finset.range batchPeriod).filter (fun copyIndex : Nat =>
          oldStart + copyIndex * oldPeriod ∈
            cyclicTwoGapStartsCoprimeToPeriod (oldPeriod * batchPeriod))).image
              (fun copyIndex : Nat => oldStart + copyIndex * oldPeriod)) := by
  ext combinedStart
  constructor
  · intro combinedStartIsInNewStarts
    have actualCombinedStart := List.mem_toFinset.mp combinedStartIsInNewStarts
    have combinedPeriodIsAtLeastTwo : 2 ≤ oldPeriod * batchPeriod := by
      calc
        2 = 2 * 1 := (Nat.mul_one 2).symm
        _ ≤ oldPeriod * batchPeriod :=
          Nat.mul_le_mul oldPeriodIsAtLeastTwo (Nat.succ_le_of_lt batchPeriodIsPositive)
    have combinedPeriodIsEven : 2 ∣ oldPeriod * batchPeriod :=
      dvd_mul_of_dvd_left oldPeriodIsEven batchPeriod
    have combinedStartEndpointFacts :=
      (cyclic_two_gap_start_membership_iff_coprime_endpoints
        (oldPeriod * batchPeriod) combinedStart combinedPeriodIsAtLeastTwo
        combinedPeriodIsEven).mp actualCombinedStart
    obtain ⟨oldStartIsInOldStarts, copyIndexIsInBatch⟩ :=
      combined_period_two_gap_start_decomposes_into_old_start_and_copy_index
        oldPeriod batchPeriod combinedStart oldPeriodIsAtLeastTwo oldPeriodIsEven
        combinedStartEndpointFacts.1 combinedStartEndpointFacts.2.1
        combinedStartEndpointFacts.2.2
    have combinedStartDecomposition :
        combinedStart = combinedStart % oldPeriod +
          (combinedStart / oldPeriod) * oldPeriod := by
      rw [Nat.mul_comm]
      exact (Nat.mod_add_div combinedStart oldPeriod).symm
    refine Finset.mem_biUnion.mpr ⟨combinedStart % oldPeriod,
      List.mem_toFinset.mpr oldStartIsInOldStarts, ?_⟩
    refine Finset.mem_image.mpr ⟨combinedStart / oldPeriod,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr copyIndexIsInBatch, ?_⟩,
      combinedStartDecomposition.symm⟩
    rw [← combinedStartDecomposition]
    exact actualCombinedStart
  · intro combinedStartIsInCopiedFamily
    obtain ⟨oldStart, _, combinedStartIsInFamily⟩ :=
      Finset.mem_biUnion.mp combinedStartIsInCopiedFamily
    obtain ⟨copyIndex, copyIndexIsSelected, copiedStartEqualsCombinedStart⟩ :=
      Finset.mem_image.mp combinedStartIsInFamily
    have actualCombinedStart := (Finset.mem_filter.mp copyIndexIsSelected).2
    rw [copiedStartEqualsCombinedStart] at actualCombinedStart
    exact List.mem_toFinset.mpr actualCombinedStart

end PrimeNumbers
