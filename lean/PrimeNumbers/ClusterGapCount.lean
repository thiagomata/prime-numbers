import PrimeNumbers.GlobalGapCount
import PrimeNumbers.TwoGapIsolation
import PrimeNumbers.BatchedGapSurvival

/-!
# Global `(2,4,2)` cluster counts

Gap Dynamics §3.4 counts cyclic occurrences of the cluster
`a, a+2, a+6, a+8`. The first proof step is arithmetic: for a prime filter at
least five, the four endpoint offsets differ by `2`, `4`, `6` or `8`, and none
of those differences is divisible by the filter. Hence the four endpoint
strike classes stay distinct.

Code conventions: English descriptive names, one declaration per checked
change, and the article derivation as the mathematical authority.
-/

namespace PrimeNumbers

def cyclicClusterStartsCoprimeToPeriod (period : Nat) : List Nat :=
  (List.range period).filter (fun start => decide (
    ((List.range' start 9).filter (fun value => decide (value.Coprime period))) =
      [start, start + 2, start + 6, start + 8]))

theorem cyclic_cluster_starts_for_period_six :
    cyclicClusterStartsCoprimeToPeriod 6 = [5] := by
  decide

/-- A prime filter at least five divides none of the cluster offset
differences `2`, `4`, `6`, `8`.

The pairwise differences of the offsets `0, 2, 6, 8` are exactly these four
values, so this is the arithmetic core of "four distinct endpoint classes". -/
theorem prime_filter_at_least_five_does_not_divide_cluster_offset_differences
    (filter : Nat) (filterIsPrime : filter.Prime) (filterIsAtLeastFive : 5 ≤ filter) :
    ¬ filter ∣ 2 ∧ ¬ filter ∣ 4 ∧ ¬ filter ∣ 6 ∧ ¬ filter ∣ 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dividesTwo
    have filterIsAtMostTwo := Nat.le_of_dvd (by decide : 0 < 2) dividesTwo
    omega
  · intro dividesFour
    have filterIsAtMostFour := Nat.le_of_dvd (by decide : 0 < 4) dividesFour
    omega
  · intro dividesSix
    have filterIsAtMostSix := Nat.le_of_dvd (by decide : 0 < 6) dividesSix
    have filterIsFiveOrSix : filter = 5 ∨ filter = 6 := by omega
    rcases filterIsFiveOrSix with filterIsFive | filterIsSix
    · subst filterIsFive
      exact absurd dividesSix (by decide)
    · subst filterIsSix
      exact absurd filterIsPrime (by decide)
  · intro dividesEight
    have filterIsAtMostEight := Nat.le_of_dvd (by decide : 0 < 8) dividesEight
    have filterIsBetweenFiveAndEight :
        filter = 5 ∨ filter = 6 ∨ filter = 7 ∨ filter = 8 := by omega
    rcases filterIsBetweenFiveAndEight with rfl | rfl | rfl | rfl
    · exact absurd dividesEight (by decide)
    · exact absurd dividesEight (by decide)
    · exact absurd dividesEight (by decide)
    · exact absurd filterIsPrime (by decide)

theorem cluster_endpoint_strike_phases_are_distinct
    (clusterStart oldPeriod nextFilter firstOffset secondOffset : Nat)
    (firstOffsetIsAnOffset : firstOffset ∈ ({0, 2, 6, 8} : Finset Nat))
    (secondOffsetIsAnOffset : secondOffset ∈ ({0, 2, 6, 8} : Finset Nat))
    (firstOffsetIsBeforeSecond : firstOffset < secondOffset)
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsPrime : nextFilter.Prime) (filterIsAtLeastFive : 5 ≤ nextFilter) :
    -((clusterStart + firstOffset : Nat) : ZMod nextFilter) *
        (oldPeriod : ZMod nextFilter)⁻¹ ≠
      -((clusterStart + secondOffset : Nat) : ZMod nextFilter) *
        (oldPeriod : ZMod nextFilter)⁻¹ := by
  letI : NeZero nextFilter := ⟨by omega⟩
  let firstStrikePhase : ZMod nextFilter :=
    -((clusterStart + firstOffset : Nat) : ZMod nextFilter) *
      (oldPeriod : ZMod nextFilter)⁻¹
  intro phasesAreEqual
  have firstEndpointIsStruck :
      nextFilter ∣ clusterStart + firstOffset + firstStrikePhase.val * oldPeriod :=
    (copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
      (clusterStart + firstOffset) oldPeriod nextFilter firstStrikePhase.val
      periodIsCoprimeToFilter).mpr (ZMod.natCast_zmod_val firstStrikePhase)
  have secondEndpointIsStruck :
      nextFilter ∣ clusterStart + secondOffset + firstStrikePhase.val * oldPeriod := by
    apply (copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
      (clusterStart + secondOffset) oldPeriod nextFilter firstStrikePhase.val
      periodIsCoprimeToFilter).mpr
    calc
      (firstStrikePhase.val : ZMod nextFilter) = firstStrikePhase :=
        ZMod.natCast_zmod_val firstStrikePhase
      _ = -((clusterStart + secondOffset : Nat) : ZMod nextFilter) *
            (oldPeriod : ZMod nextFilter)⁻¹ := phasesAreEqual
  have offsetDifferenceIsStruck : nextFilter ∣ secondOffset - firstOffset := by
    have sumIsStruck : nextFilter ∣
        (clusterStart + firstOffset + firstStrikePhase.val * oldPeriod) +
          (secondOffset - firstOffset) := by
      have sumEqualsSecondEndpoint :
          (clusterStart + firstOffset + firstStrikePhase.val * oldPeriod) +
              (secondOffset - firstOffset) =
            clusterStart + secondOffset + firstStrikePhase.val * oldPeriod := by
        omega
      rwa [sumEqualsSecondEndpoint]
    exact (Nat.dvd_add_iff_right firstEndpointIsStruck).mpr sumIsStruck
  have offsetDifferenceIsSmall :
      secondOffset - firstOffset = 2 ∨ secondOffset - firstOffset = 4 ∨
        secondOffset - firstOffset = 6 ∨ secondOffset - firstOffset = 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at firstOffsetIsAnOffset secondOffsetIsAnOffset
    rcases firstOffsetIsAnOffset with rfl | rfl | rfl | rfl <;>
      rcases secondOffsetIsAnOffset with rfl | rfl | rfl | rfl <;>
      omega
  have noSmallDifferenceIsStruck :=
    prime_filter_at_least_five_does_not_divide_cluster_offset_differences
      nextFilter filterIsPrime filterIsAtLeastFive
  rcases offsetDifferenceIsSmall with h2 | h4 | h6 | h8
  · rw [h2] at offsetDifferenceIsStruck
    exact noSmallDifferenceIsStruck.1 offsetDifferenceIsStruck
  · rw [h4] at offsetDifferenceIsStruck
    exact noSmallDifferenceIsStruck.2.1 offsetDifferenceIsStruck
  · rw [h6] at offsetDifferenceIsStruck
    exact noSmallDifferenceIsStruck.2.2.1 offsetDifferenceIsStruck
  · rw [h8] at offsetDifferenceIsStruck
    exact noSmallDifferenceIsStruck.2.2.2 offsetDifferenceIsStruck

theorem exactly_four_copy_index_residues_are_struck
    (clusterStart oldPeriod nextFilter : Nat) [NeZero nextFilter]
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsPrime : nextFilter.Prime) (filterIsAtLeastFive : 5 ≤ nextFilter) :
    ((Finset.univ : Finset (ZMod nextFilter)).filter (fun copyPhase =>
      nextFilter ∣ clusterStart + copyPhase.val * oldPeriod ∨
        nextFilter ∣ clusterStart + 2 + copyPhase.val * oldPeriod ∨
        nextFilter ∣ clusterStart + 6 + copyPhase.val * oldPeriod ∨
        nextFilter ∣ clusterStart + 8 + copyPhase.val * oldPeriod)).card = 4 := by
  let strikePhase := fun endpoint : Nat =>
    -(endpoint : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹
  have struckPhasesAreExactlyClusterPhases :
      (Finset.univ.filter fun copyPhase =>
        nextFilter ∣ clusterStart + copyPhase.val * oldPeriod ∨
          nextFilter ∣ clusterStart + 2 + copyPhase.val * oldPeriod ∨
          nextFilter ∣ clusterStart + 6 + copyPhase.val * oldPeriod ∨
          nextFilter ∣ clusterStart + 8 + copyPhase.val * oldPeriod) =
      ({strikePhase clusterStart, strikePhase (clusterStart + 2),
        strikePhase (clusterStart + 6), strikePhase (clusterStart + 8)} :
        Finset (ZMod nextFilter)) := by
    ext copyPhase
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    dsimp only [strikePhase]
    rw [copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
        clusterStart oldPeriod nextFilter copyPhase.val periodIsCoprimeToFilter,
      copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
        (clusterStart + 2) oldPeriod nextFilter copyPhase.val periodIsCoprimeToFilter,
      copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
        (clusterStart + 6) oldPeriod nextFilter copyPhase.val periodIsCoprimeToFilter,
      copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
        (clusterStart + 8) oldPeriod nextFilter copyPhase.val periodIsCoprimeToFilter,
      ZMod.natCast_zmod_val]
  rw [struckPhasesAreExactlyClusterPhases]
  have phaseZeroIsNotPhaseTwo :
      strikePhase clusterStart ≠ strikePhase (clusterStart + 2) :=
    cluster_endpoint_strike_phases_are_distinct clusterStart oldPeriod nextFilter 0 2
      (by decide) (by decide) (by decide) periodIsCoprimeToFilter filterIsPrime
      filterIsAtLeastFive
  have phaseZeroIsNotPhaseSix :
      strikePhase clusterStart ≠ strikePhase (clusterStart + 6) :=
    cluster_endpoint_strike_phases_are_distinct clusterStart oldPeriod nextFilter 0 6
      (by decide) (by decide) (by decide) periodIsCoprimeToFilter filterIsPrime
      filterIsAtLeastFive
  have phaseZeroIsNotPhaseEight :
      strikePhase clusterStart ≠ strikePhase (clusterStart + 8) :=
    cluster_endpoint_strike_phases_are_distinct clusterStart oldPeriod nextFilter 0 8
      (by decide) (by decide) (by decide) periodIsCoprimeToFilter filterIsPrime
      filterIsAtLeastFive
  have phaseTwoIsNotPhaseSix :
      strikePhase (clusterStart + 2) ≠ strikePhase (clusterStart + 6) :=
    cluster_endpoint_strike_phases_are_distinct clusterStart oldPeriod nextFilter 2 6
      (by decide) (by decide) (by decide) periodIsCoprimeToFilter filterIsPrime
      filterIsAtLeastFive
  have phaseTwoIsNotPhaseEight :
      strikePhase (clusterStart + 2) ≠ strikePhase (clusterStart + 8) :=
    cluster_endpoint_strike_phases_are_distinct clusterStart oldPeriod nextFilter 2 8
      (by decide) (by decide) (by decide) periodIsCoprimeToFilter filterIsPrime
      filterIsAtLeastFive
  have phaseSixIsNotPhaseEight :
      strikePhase (clusterStart + 6) ≠ strikePhase (clusterStart + 8) :=
    cluster_endpoint_strike_phases_are_distinct clusterStart oldPeriod nextFilter 6 8
      (by decide) (by decide) (by decide) periodIsCoprimeToFilter filterIsPrime
      filterIsAtLeastFive
  have phaseSixIsNotInSingleton :
      strikePhase (clusterStart + 6) ∉
        ({strikePhase (clusterStart + 8)} : Finset (ZMod nextFilter)) := by
    simp only [Finset.mem_singleton]
    exact phaseSixIsNotPhaseEight
  have phaseTwoIsNotInTail :
      strikePhase (clusterStart + 2) ∉
        ({strikePhase (clusterStart + 6), strikePhase (clusterStart + 8)} :
          Finset (ZMod nextFilter)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (sameAsSix | sameAsEight)
    · exact phaseTwoIsNotPhaseSix sameAsSix
    · exact phaseTwoIsNotPhaseEight sameAsEight
  have phaseZeroIsNotInTail :
      strikePhase clusterStart ∉
        ({strikePhase (clusterStart + 2), strikePhase (clusterStart + 6),
          strikePhase (clusterStart + 8)} : Finset (ZMod nextFilter)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (sameAsTwo | sameAsSix | sameAsEight)
    · exact phaseZeroIsNotPhaseTwo sameAsTwo
    · exact phaseZeroIsNotPhaseSix sameAsSix
    · exact phaseZeroIsNotPhaseEight sameAsEight
  rw [Finset.card_insert_of_not_mem phaseZeroIsNotInTail,
    Finset.card_insert_of_not_mem phaseTwoIsNotInTail,
    Finset.card_insert_of_not_mem phaseSixIsNotInSingleton]
  simp

theorem surviving_copy_index_residue_count_is_filter_minus_four
    (clusterStart oldPeriod nextFilter : Nat) [NeZero nextFilter]
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsPrime : nextFilter.Prime) (filterIsAtLeastFive : 5 ≤ nextFilter) :
    ((Finset.univ : Finset (ZMod nextFilter)).filter (fun copyPhase =>
      ¬ nextFilter ∣ clusterStart + copyPhase.val * oldPeriod ∧
        ¬ nextFilter ∣ clusterStart + 2 + copyPhase.val * oldPeriod ∧
        ¬ nextFilter ∣ clusterStart + 6 + copyPhase.val * oldPeriod ∧
        ¬ nextFilter ∣ clusterStart + 8 + copyPhase.val * oldPeriod)).card =
      nextFilter - 4 := by
  have struckAndSurvivingCountsPartitionResidues :=
    Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (ZMod nextFilter)))
      (fun copyPhase => nextFilter ∣ clusterStart + copyPhase.val * oldPeriod ∨
        nextFilter ∣ clusterStart + 2 + copyPhase.val * oldPeriod ∨
        nextFilter ∣ clusterStart + 6 + copyPhase.val * oldPeriod ∨
        nextFilter ∣ clusterStart + 8 + copyPhase.val * oldPeriod)
  rw [exactly_four_copy_index_residues_are_struck clusterStart oldPeriod nextFilter
      periodIsCoprimeToFilter filterIsPrime filterIsAtLeastFive,
    Finset.card_univ, ZMod.card] at struckAndSurvivingCountsPartitionResidues
  simp only [not_or] at struckAndSurvivingCountsPartitionResidues
  omega

theorem three_divides_one_of_three_consecutive_offsets (start : Nat) :
    3 ∣ start ∨ 3 ∣ start + 2 ∨ 3 ∣ start + 4 := by
  have remainderIsBelowThree : start % 3 < 3 := Nat.mod_lt _ (by decide)
  have remainderIsZeroOneOrTwo : start % 3 = 0 ∨ start % 3 = 1 ∨ start % 3 = 2 := by
    omega
  rcases remainderIsZeroOneOrTwo with remainderIsZero | remainderIsOne | remainderIsTwo
  · exact Or.inl (Nat.dvd_of_mod_eq_zero remainderIsZero)
  · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod, remainderIsOne])))
  · exact Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod, remainderIsTwo])))

theorem not_three_consecutive_values_all_coprime_when_three_divides_period
    (period start : Nat) (threeDividesPeriod : 3 ∣ period) :
    ¬ (start.Coprime period ∧ (start + 2).Coprime period ∧
        (start + 4).Coprime period) := by
  rintro ⟨startIsCoprime, startPlusTwoIsCoprime, startPlusFourIsCoprime⟩
  have oneOfThemIsDivisibleByThree := three_divides_one_of_three_consecutive_offsets start
  rcases oneOfThemIsDivisibleByThree with dividesStart | dividesStartPlusTwo | dividesStartPlusFour
  · have threeDividesGcd : 3 ∣ Nat.gcd start period :=
      Nat.dvd_gcd dividesStart threeDividesPeriod
    rw [startIsCoprime] at threeDividesGcd
    exact absurd threeDividesGcd (by decide)
  · have threeDividesGcd : 3 ∣ Nat.gcd (start + 2) period :=
      Nat.dvd_gcd dividesStartPlusTwo threeDividesPeriod
    rw [startPlusTwoIsCoprime] at threeDividesGcd
    exact absurd threeDividesGcd (by decide)
  · have threeDividesGcd : 3 ∣ Nat.gcd (start + 4) period :=
      Nat.dvd_gcd dividesStartPlusFour threeDividesPeriod
    rw [startPlusFourIsCoprime] at threeDividesGcd
    exact absurd threeDividesGcd (by decide)

theorem cluster_intermediate_offsets_are_not_coprime
    (period start offset : Nat) (sixDividesPeriod : 6 ∣ period)
    (startIsCoprime : start.Coprime period)
    (secondEndpointIsCoprime : (start + 2).Coprime period)
    (offsetIsIntermediate : offset ∈ ({1, 3, 4, 5, 7} : Finset Nat)) :
    ¬ (start + offset).Coprime period := by
  have twoDividesPeriod : 2 ∣ period := dvd_trans (by decide : 2 ∣ 6) sixDividesPeriod
  have threeDividesPeriod : 3 ∣ period := dvd_trans (by decide : 3 ∣ 6) sixDividesPeriod
  have coprimeValuesSurviveTwoAndThree (value : Nat) (valueIsCoprime : value.Coprime period) :
      SurvivesFiltersTwoAndThree value := by
    constructor
    · intro twoDividesValue
      have twoWouldEqualOne :=
        Nat.eq_one_of_dvd_coprimes valueIsCoprime twoDividesValue twoDividesPeriod
      omega
    · intro threeDividesValue
      have threeWouldEqualOne :=
        Nat.eq_one_of_dvd_coprimes valueIsCoprime threeDividesValue threeDividesPeriod
      omega
  have startHasRemainderFive := surviving_two_gap_start_has_remainder_five_modulo_six
    start (coprimeValuesSurviveTwoAndThree start startIsCoprime)
    (coprimeValuesSurviveTwoAndThree (start + 2) secondEndpointIsCoprime)
  have intermediateHasSmallPrimeDivisor : 2 ∣ start + offset ∨ 3 ∣ start + offset := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at offsetIsIntermediate
    rcases offsetIsIntermediate with rfl | rfl | rfl | rfl | rfl
    · left
      apply Nat.dvd_of_mod_eq_zero
      omega
    · left
      apply Nat.dvd_of_mod_eq_zero
      omega
    · right
      apply Nat.dvd_of_mod_eq_zero
      omega
    · left
      apply Nat.dvd_of_mod_eq_zero
      omega
    · left
      apply Nat.dvd_of_mod_eq_zero
      omega
  intro intermediateIsCoprime
  rcases intermediateHasSmallPrimeDivisor with twoDividesIntermediate | threeDividesIntermediate
  · have twoWouldEqualOne :=
      Nat.eq_one_of_dvd_coprimes intermediateIsCoprime twoDividesIntermediate twoDividesPeriod
    omega
  · have threeWouldEqualOne :=
      Nat.eq_one_of_dvd_coprimes intermediateIsCoprime threeDividesIntermediate threeDividesPeriod
    omega

theorem cyclic_cluster_start_membership_iff_coprime_endpoints
    (period start : Nat) (sixDividesPeriod : 6 ∣ period) :
    start ∈ cyclicClusterStartsCoprimeToPeriod period ↔
      start < period ∧ start.Coprime period ∧ (start + 2).Coprime period ∧
        (start + 6).Coprime period ∧ (start + 8).Coprime period := by
  unfold cyclicClusterStartsCoprimeToPeriod
  constructor
  · intro startOccurs
    obtain ⟨startIsInPeriod, acceptedWindowMatchesCluster⟩ := List.mem_filter.mp startOccurs
    have acceptedValuesAreExactlyEndpoints :
        ((List.range' start 9).filter (fun value => decide (value.Coprime period))) =
          [start, start + 2, start + 6, start + 8] := by
      simpa only [decide_eq_true_eq] using acceptedWindowMatchesCluster
    have everyEndpointIsCoprime (endpoint : Nat)
        (endpointOccurs : endpoint ∈ [start, start + 2, start + 6, start + 8]) :
        endpoint.Coprime period := by
      have endpointIsAccepted : endpoint ∈
          (List.range' start 9).filter (fun value => decide (value.Coprime period)) := by
        rw [acceptedValuesAreExactlyEndpoints]
        exact endpointOccurs
      simpa only [decide_eq_true_eq] using (List.mem_filter.mp endpointIsAccepted).2
    exact ⟨List.mem_range.mp startIsInPeriod,
      everyEndpointIsCoprime start (by simp),
      everyEndpointIsCoprime (start + 2) (by simp),
      everyEndpointIsCoprime (start + 6) (by simp),
      everyEndpointIsCoprime (start + 8) (by simp)⟩
  · rintro ⟨startIsInPeriod, startIsCoprime, secondEndpointIsCoprime,
      thirdEndpointIsCoprime, fourthEndpointIsCoprime⟩
    have offsetOneIsRejected := cluster_intermediate_offsets_are_not_coprime
      period start 1 sixDividesPeriod startIsCoprime secondEndpointIsCoprime (by decide)
    have offsetThreeIsRejected := cluster_intermediate_offsets_are_not_coprime
      period start 3 sixDividesPeriod startIsCoprime secondEndpointIsCoprime (by decide)
    have offsetFourIsRejected := cluster_intermediate_offsets_are_not_coprime
      period start 4 sixDividesPeriod startIsCoprime secondEndpointIsCoprime (by decide)
    have offsetFiveIsRejected := cluster_intermediate_offsets_are_not_coprime
      period start 5 sixDividesPeriod startIsCoprime secondEndpointIsCoprime (by decide)
    have offsetSevenIsRejected := cluster_intermediate_offsets_are_not_coprime
      period start 7 sixDividesPeriod startIsCoprime secondEndpointIsCoprime (by decide)
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr startIsInPeriod, ?_⟩
    simp only [decide_eq_true_eq]
    change ([start, start + 1, start + 2, start + 3, start + 4, start + 5,
      start + 6, start + 7, start + 8].filter
        (fun value => decide (value.Coprime period))) = _
    simp only [List.filter_cons, decide_eq_true_eq, offsetOneIsRejected,
      offsetThreeIsRejected, offsetFourIsRejected, offsetFiveIsRejected,
      offsetSevenIsRejected, if_true, if_false, List.filter_nil]
    rw [if_pos startIsCoprime, if_pos secondEndpointIsCoprime,
      if_pos thirdEndpointIsCoprime, if_pos fourthEndpointIsCoprime]

theorem copied_cyclic_cluster_occurs_iff_batch_endpoints_survive
    (start oldPeriod batchPeriod copyIndex : Nat)
    (sixDividesOldPeriod : 6 ∣ oldPeriod)
    (oldClusterOccurs : start ∈ cyclicClusterStartsCoprimeToPeriod oldPeriod)
    (copyIndexIsInBatch : copyIndex < batchPeriod) :
    start + copyIndex * oldPeriod ∈
        cyclicClusterStartsCoprimeToPeriod (oldPeriod * batchPeriod) ↔
      (start + copyIndex * oldPeriod).Coprime batchPeriod ∧
        (start + copyIndex * oldPeriod + 2).Coprime batchPeriod ∧
        (start + copyIndex * oldPeriod + 6).Coprime batchPeriod ∧
        (start + copyIndex * oldPeriod + 8).Coprime batchPeriod := by
  obtain ⟨startIsInOldPeriod, firstEndpointIsCoprime, secondEndpointIsCoprime,
      thirdEndpointIsCoprime, fourthEndpointIsCoprime⟩ :=
    (cyclic_cluster_start_membership_iff_coprime_endpoints
      oldPeriod start sixDividesOldPeriod).mp oldClusterOccurs
  have copiedStartIsInCombinedPeriod := copied_canonical_start_is_below_combined_period
    start oldPeriod batchPeriod copyIndex startIsInOldPeriod copyIndexIsInBatch
  have sixDividesCombinedPeriod : 6 ∣ oldPeriod * batchPeriod :=
    dvd_mul_of_dvd_left sixDividesOldPeriod batchPeriod
  have shiftedEndpointRetainsOldCoprimality (offset : Nat)
      (endpointIsCoprime : (start + offset).Coprime oldPeriod) :
      (start + copyIndex * oldPeriod + offset).Coprime oldPeriod := by
    rw [Nat.add_right_comm start (copyIndex * oldPeriod) offset]
    exact (Nat.coprime_add_mul_right_left (start + offset) oldPeriod copyIndex).mpr
      endpointIsCoprime
  have copiedFirstEndpointIsCoprime : (start + copyIndex * oldPeriod).Coprime oldPeriod := by
    simpa only [Nat.add_zero] using
      shiftedEndpointRetainsOldCoprimality 0 (by simpa only [Nat.add_zero])
  have copiedSecondEndpointIsCoprime :=
    shiftedEndpointRetainsOldCoprimality 2 secondEndpointIsCoprime
  have copiedThirdEndpointIsCoprime :=
    shiftedEndpointRetainsOldCoprimality 6 thirdEndpointIsCoprime
  have copiedFourthEndpointIsCoprime :=
    shiftedEndpointRetainsOldCoprimality 8 fourthEndpointIsCoprime
  rw [cyclic_cluster_start_membership_iff_coprime_endpoints
      (oldPeriod * batchPeriod) (start + copyIndex * oldPeriod) sixDividesCombinedPeriod,
    Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨_, ⟨_, firstEndpointSurvives⟩, ⟨_, secondEndpointSurvives⟩,
      ⟨_, thirdEndpointSurvives⟩, _, fourthEndpointSurvives⟩
    exact ⟨firstEndpointSurvives, secondEndpointSurvives,
      thirdEndpointSurvives, fourthEndpointSurvives⟩
  · rintro ⟨firstEndpointSurvives, secondEndpointSurvives,
      thirdEndpointSurvives, fourthEndpointSurvives⟩
    exact ⟨copiedStartIsInCombinedPeriod,
      ⟨copiedFirstEndpointIsCoprime, firstEndpointSurvives⟩,
      ⟨copiedSecondEndpointIsCoprime, secondEndpointSurvives⟩,
      ⟨copiedThirdEndpointIsCoprime, thirdEndpointSurvives⟩,
      copiedFourthEndpointIsCoprime, fourthEndpointSurvives⟩

theorem surviving_cluster_copy_count_in_every_complete_run_is_filter_minus_four
    (clusterStart oldPeriod nextFilter firstCopyIndex : Nat) [NeZero nextFilter]
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsPrime : nextFilter.Prime) (filterIsAtLeastFive : 5 ≤ nextFilter) :
    ((Finset.Ico firstCopyIndex (firstCopyIndex + nextFilter)).filter
      (fun copyIndex : Nat =>
        ¬ nextFilter ∣ clusterStart + copyIndex * oldPeriod ∧
          ¬ nextFilter ∣ clusterStart + 2 + copyIndex * oldPeriod ∧
          ¬ nextFilter ∣ clusterStart + 6 + copyIndex * oldPeriod ∧
          ¬ nextFilter ∣ clusterStart + 8 + copyIndex * oldPeriod)).card =
      nextFilter - 4 := by
  have completeRunCount := complete_copy_run_and_residue_class_counts_agree
    nextFilter firstCopyIndex (fun copyPhase : ZMod nextFilter =>
      ¬ nextFilter ∣ clusterStart + copyPhase.val * oldPeriod ∧
        ¬ nextFilter ∣ clusterStart + 2 + copyPhase.val * oldPeriod ∧
        ¬ nextFilter ∣ clusterStart + 6 + copyPhase.val * oldPeriod ∧
        ¬ nextFilter ∣ clusterStart + 8 + copyPhase.val * oldPeriod)
  rw [surviving_copy_index_residue_count_is_filter_minus_four
    clusterStart oldPeriod nextFilter periodIsCoprimeToFilter filterIsPrime
    filterIsAtLeastFive] at completeRunCount
  have endpointStrikeCriterion (endpoint copyIndex : Nat) :
      nextFilter ∣ endpoint + copyIndex * oldPeriod ↔
        (copyIndex : ZMod nextFilter) =
          -(endpoint : ZMod nextFilter) * (oldPeriod : ZMod nextFilter)⁻¹ :=
    copied_endpoint_is_struck_iff_copy_index_has_forbidden_phase
      endpoint oldPeriod nextFilter copyIndex periodIsCoprimeToFilter
  simpa only [endpointStrikeCriterion, ZMod.natCast_zmod_val] using completeRunCount

theorem copied_cyclic_cluster_survivor_count_is_filter_minus_four
    (start oldPeriod nextFilter : Nat)
    (sixDividesOldPeriod : 6 ∣ oldPeriod)
    (oldClusterOccurs : start ∈ cyclicClusterStartsCoprimeToPeriod oldPeriod)
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsPrime : nextFilter.Prime) (filterIsAtLeastFive : 5 ≤ nextFilter) :
    ((Finset.range nextFilter).filter (fun copyIndex : Nat =>
      start + copyIndex * oldPeriod ∈
        cyclicClusterStartsCoprimeToPeriod (oldPeriod * nextFilter))).card =
      nextFilter - 4 := by
  letI : NeZero nextFilter := ⟨filterIsPrime.ne_zero⟩
  have coprimeToFilterIffNotDivisible (value : Nat) :
      value.Coprime nextFilter ↔ ¬ nextFilter ∣ value :=
    Nat.coprime_comm.trans filterIsPrime.coprime_iff_not_dvd
  have actualIndicesMatchSurvivingEndpoints :
      (Finset.range nextFilter).filter (fun copyIndex : Nat =>
        start + copyIndex * oldPeriod ∈
          cyclicClusterStartsCoprimeToPeriod (oldPeriod * nextFilter)) =
      (Finset.range nextFilter).filter (fun copyIndex : Nat =>
        ¬ nextFilter ∣ start + copyIndex * oldPeriod ∧
          ¬ nextFilter ∣ start + 2 + copyIndex * oldPeriod ∧
          ¬ nextFilter ∣ start + 6 + copyIndex * oldPeriod ∧
          ¬ nextFilter ∣ start + 8 + copyIndex * oldPeriod) := by
    apply Finset.filter_congr
    intro copyIndex copyIndexIsInRange
    rw [copied_cyclic_cluster_occurs_iff_batch_endpoints_survive
      start oldPeriod nextFilter copyIndex sixDividesOldPeriod oldClusterOccurs
        (Finset.mem_range.mp copyIndexIsInRange)]
    simp only [coprimeToFilterIffNotDivisible]
    rw [Nat.add_right_comm start (copyIndex * oldPeriod) 2,
      Nat.add_right_comm start (copyIndex * oldPeriod) 6,
      Nat.add_right_comm start (copyIndex * oldPeriod) 8]
  rw [actualIndicesMatchSurvivingEndpoints]
  simpa only [Nat.zero_add, Nat.Ico_zero_eq_range] using
    surviving_cluster_copy_count_in_every_complete_run_is_filter_minus_four
      start oldPeriod nextFilter 0 periodIsCoprimeToFilter filterIsPrime filterIsAtLeastFive

theorem distinct_copied_cyclic_cluster_survivor_count_is_filter_minus_four
    (start oldPeriod nextFilter : Nat)
    (sixDividesOldPeriod : 6 ∣ oldPeriod)
    (oldClusterOccurs : start ∈ cyclicClusterStartsCoprimeToPeriod oldPeriod)
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsPrime : nextFilter.Prime) (filterIsAtLeastFive : 5 ≤ nextFilter) :
    (((Finset.range nextFilter).filter (fun copyIndex : Nat =>
      start + copyIndex * oldPeriod ∈
        cyclicClusterStartsCoprimeToPeriod (oldPeriod * nextFilter))).image
          (fun copyIndex : Nat => start + copyIndex * oldPeriod)).card =
      nextFilter - 4 := by
  have startIsBelowOldPeriod :=
    ((cyclic_cluster_start_membership_iff_coprime_endpoints
      oldPeriod start sixDividesOldPeriod).mp oldClusterOccurs).1
  have oldPeriodIsPositive : 0 < oldPeriod :=
    lt_of_le_of_lt (Nat.zero_le start) startIsBelowOldPeriod
  have copyIndexToStartIsInjective : Function.Injective
      (fun copyIndex : Nat => start + copyIndex * oldPeriod) := by
    intro firstCopyIndex secondCopyIndex copiedStartsAreEqual
    exact Nat.mul_right_cancel oldPeriodIsPositive (Nat.add_left_cancel copiedStartsAreEqual)
  rw [Finset.card_image_of_injective _ copyIndexToStartIsInjective]
  exact copied_cyclic_cluster_survivor_count_is_filter_minus_four
    start oldPeriod nextFilter sixDividesOldPeriod oldClusterOccurs
    periodIsCoprimeToFilter filterIsPrime filterIsAtLeastFive

theorem combined_period_cluster_starts_are_surviving_lifted_old_starts
    (oldPeriod batchPeriod : Nat) (oldPeriodIsPositive : 0 < oldPeriod)
    (sixDividesOldPeriod : 6 ∣ oldPeriod) :
    (cyclicClusterStartsCoprimeToPeriod (oldPeriod * batchPeriod)).toFinset =
      (cyclicClusterStartsCoprimeToPeriod oldPeriod).toFinset.biUnion
        (fun oldStart => ((Finset.range batchPeriod).filter (fun copyIndex : Nat =>
          oldStart + copyIndex * oldPeriod ∈
            cyclicClusterStartsCoprimeToPeriod (oldPeriod * batchPeriod))).image
              (fun copyIndex : Nat => oldStart + copyIndex * oldPeriod)) := by
  have sixDividesCombinedPeriod : 6 ∣ oldPeriod * batchPeriod :=
    dvd_mul_of_dvd_left sixDividesOldPeriod batchPeriod
  ext combinedStart
  constructor
  · intro combinedStartOccurs
    have actualCombinedCluster := List.mem_toFinset.mp combinedStartOccurs
    obtain ⟨combinedStartIsBelowPeriod, firstEndpointIsCoprime, secondEndpointIsCoprime,
        thirdEndpointIsCoprime, fourthEndpointIsCoprime⟩ :=
      (cyclic_cluster_start_membership_iff_coprime_endpoints
        (oldPeriod * batchPeriod) combinedStart sixDividesCombinedPeriod).mp actualCombinedCluster
    let oldStart := Nat.mod combinedStart oldPeriod
    let copyIndex := Nat.div combinedStart oldPeriod
    have combinedStartDecomposition : combinedStart = oldStart + copyIndex * oldPeriod := by
      dsimp only [oldStart, copyIndex]
      rw [Nat.mul_comm]
      exact (Nat.mod_add_div combinedStart oldPeriod).symm
    have oldStartIsBelowPeriod : oldStart < oldPeriod := Nat.mod_lt _ oldPeriodIsPositive
    have copyIndexIsInBatch : copyIndex < batchPeriod := by
      apply (Nat.div_lt_iff_lt_mul oldPeriodIsPositive).mpr
      calc
        combinedStart < oldPeriod * batchPeriod := combinedStartIsBelowPeriod
        _ = batchPeriod * oldPeriod := Nat.mul_comm oldPeriod batchPeriod
    have endpointProjectsToOldPeriod (offset : Nat)
        (combinedEndpointIsCoprime : (combinedStart + offset).Coprime (oldPeriod * batchPeriod)) :
        (oldStart + offset).Coprime oldPeriod := by
      have endpointIsCoprimeToOldPeriod :=
        (Nat.coprime_mul_iff_right.mp combinedEndpointIsCoprime).1
      have endpointDecomposition : combinedStart + offset =
          (oldStart + offset) + copyIndex * oldPeriod := by
        rw [combinedStartDecomposition]
        exact Nat.add_right_comm oldStart (copyIndex * oldPeriod) offset
      apply (Nat.coprime_add_mul_right_left (oldStart + offset) oldPeriod copyIndex).mp
      rw [← endpointDecomposition]
      exact endpointIsCoprimeToOldPeriod
    have oldFirstEndpointIsCoprime : oldStart.Coprime oldPeriod := by
      simpa only [Nat.add_zero] using endpointProjectsToOldPeriod 0
        (by simpa only [Nat.add_zero] using firstEndpointIsCoprime)
    have oldClusterOccurs : oldStart ∈ cyclicClusterStartsCoprimeToPeriod oldPeriod :=
      (cyclic_cluster_start_membership_iff_coprime_endpoints
        oldPeriod oldStart sixDividesOldPeriod).mpr
          ⟨oldStartIsBelowPeriod, oldFirstEndpointIsCoprime,
            endpointProjectsToOldPeriod 2 secondEndpointIsCoprime,
            endpointProjectsToOldPeriod 6 thirdEndpointIsCoprime,
            endpointProjectsToOldPeriod 8 fourthEndpointIsCoprime⟩
    refine Finset.mem_biUnion.mpr ⟨oldStart, List.mem_toFinset.mpr oldClusterOccurs, ?_⟩
    refine Finset.mem_image.mpr ⟨copyIndex, Finset.mem_filter.mpr ⟨
      Finset.mem_range.mpr copyIndexIsInBatch, ?_⟩, combinedStartDecomposition.symm⟩
    rw [← combinedStartDecomposition]
    exact actualCombinedCluster
  · intro combinedStartIsInCopiedFamily
    obtain ⟨oldStart, _, combinedStartIsInFamily⟩ :=
      Finset.mem_biUnion.mp combinedStartIsInCopiedFamily
    obtain ⟨copyIndex, copyIndexIsSelected, copiedStartEqualsCombinedStart⟩ :=
      Finset.mem_image.mp combinedStartIsInFamily
    have actualCopiedCluster := (Finset.mem_filter.mp copyIndexIsSelected).2
    rw [copiedStartEqualsCombinedStart] at actualCopiedCluster
    exact List.mem_toFinset.mpr actualCopiedCluster

theorem cyclic_cluster_starts_have_no_duplicates (period : Nat) :
    (cyclicClusterStartsCoprimeToPeriod period).Nodup := by
  unfold cyclicClusterStartsCoprimeToPeriod
  exact List.Nodup.filter _ List.nodup_range

theorem cyclic_cluster_count_multiplies_by_next_prime
    (oldPeriod nextFilter : Nat) (sixDividesOldPeriod : 6 ∣ oldPeriod)
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsPrime : nextFilter.Prime) (filterIsAtLeastFive : 5 ≤ nextFilter) :
    (cyclicClusterStartsCoprimeToPeriod (oldPeriod * nextFilter)).length =
      (cyclicClusterStartsCoprimeToPeriod oldPeriod).length * (nextFilter - 4) := by
  have oldPeriodIsPositive : 0 < oldPeriod := by
    cases oldPeriod with
    | zero =>
      have filterWouldEqualOne := (Nat.coprime_zero_left nextFilter).mp periodIsCoprimeToFilter
      omega
    | succ previousPeriod => exact Nat.succ_pos previousPeriod
  let oldStarts := (cyclicClusterStartsCoprimeToPeriod oldPeriod).toFinset
  let survivingFamily := fun oldStart : Nat =>
    ((Finset.range nextFilter).filter (fun copyIndex : Nat =>
      oldStart + copyIndex * oldPeriod ∈
        cyclicClusterStartsCoprimeToPeriod (oldPeriod * nextFilter))).image
          (fun copyIndex : Nat => oldStart + copyIndex * oldPeriod)
  have actualPopulationIsFamilyUnion :
      (cyclicClusterStartsCoprimeToPeriod (oldPeriod * nextFilter)).toFinset =
        oldStarts.biUnion survivingFamily :=
    combined_period_cluster_starts_are_surviving_lifted_old_starts
      oldPeriod nextFilter oldPeriodIsPositive sixDividesOldPeriod
  have survivingFamiliesAreDisjoint : oldStarts.toSet.PairwiseDisjoint survivingFamily := by
    intro firstStart firstStartOccurs secondStart secondStartOccurs startsAreDistinct
    apply Finset.disjoint_left.mpr
    intro sharedStart sharedStartIsInFirstFamily sharedStartIsInSecondFamily
    obtain ⟨firstCopyIndex, _, firstCopyEqualsSharedStart⟩ :=
      Finset.mem_image.mp sharedStartIsInFirstFamily
    obtain ⟨secondCopyIndex, _, secondCopyEqualsSharedStart⟩ :=
      Finset.mem_image.mp sharedStartIsInSecondFamily
    have firstStartIsBelowPeriod :=
      ((cyclic_cluster_start_membership_iff_coprime_endpoints
        oldPeriod firstStart sixDividesOldPeriod).mp
          (List.mem_toFinset.mp firstStartOccurs)).1
    have secondStartIsBelowPeriod :=
      ((cyclic_cluster_start_membership_iff_coprime_endpoints
        oldPeriod secondStart sixDividesOldPeriod).mp
          (List.mem_toFinset.mp secondStartOccurs)).1
    exact copied_start_families_from_distinct_old_starts_are_disjoint
      firstStart secondStart oldPeriod firstCopyIndex secondCopyIndex
      firstStartIsBelowPeriod secondStartIsBelowPeriod startsAreDistinct
      (firstCopyEqualsSharedStart.trans secondCopyEqualsSharedStart.symm)
  have familyUnionCount :
      (oldStarts.biUnion survivingFamily).card = oldStarts.card * (nextFilter - 4) := by
    rw [Finset.card_biUnion survivingFamiliesAreDisjoint]
    apply Finset.sum_const_nat
    intro oldStart oldStartOccurs
    exact distinct_copied_cyclic_cluster_survivor_count_is_filter_minus_four
      oldStart oldPeriod nextFilter sixDividesOldPeriod
      (List.mem_toFinset.mp oldStartOccurs) periodIsCoprimeToFilter
      filterIsPrime filterIsAtLeastFive
  calc
    (cyclicClusterStartsCoprimeToPeriod (oldPeriod * nextFilter)).length =
        (cyclicClusterStartsCoprimeToPeriod (oldPeriod * nextFilter)).toFinset.card :=
      (List.toFinset_card_of_nodup
        (cyclic_cluster_starts_have_no_duplicates (oldPeriod * nextFilter))).symm
    _ = (oldStarts.biUnion survivingFamily).card :=
      congrArg Finset.card actualPopulationIsFamilyUnion
    _ = oldStarts.card * (nextFilter - 4) := familyUnionCount
    _ = (cyclicClusterStartsCoprimeToPeriod oldPeriod).length * (nextFilter - 4) :=
      congrArg (fun count : Nat => count * (nextFilter - 4))
        (List.toFinset_card_of_nodup (cyclic_cluster_starts_have_no_duplicates oldPeriod))

theorem cyclic_cluster_count_for_prime_batch_after_six
    (incomingPrimes : Finset Nat)
    (everyIncomingFilterIsPrimeAtLeastFive :
      ∀ prime ∈ incomingPrimes, prime.Prime ∧ 5 ≤ prime) :
    (cyclicClusterStartsCoprimeToPeriod (6 * incomingPrimes.prod id)).length =
      incomingPrimes.prod (fun prime => prime - 4) := by
  revert everyIncomingFilterIsPrimeAtLeastFive
  induction incomingPrimes using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty, Nat.mul_one,
      cyclic_cluster_starts_for_period_six, List.length_singleton]
  | @insert nextFilter remainingPrimes filterIsNotAlreadyInstalled productForRemainingPrimes =>
    intro everyIncomingFilterIsPrimeAtLeastFive
    obtain ⟨filterIsPrime, filterIsAtLeastFive⟩ :=
      everyIncomingFilterIsPrimeAtLeastFive nextFilter (Finset.mem_insert_self _ _)
    have everyRemainingFilterIsPrimeAtLeastFive :
        ∀ prime ∈ remainingPrimes, prime.Prime ∧ 5 ≤ prime := by
      intro prime primeIsRemaining
      exact everyIncomingFilterIsPrimeAtLeastFive prime (Finset.mem_insert_of_mem primeIsRemaining)
    have filterDoesNotDivideSix :=
      (prime_filter_at_least_five_does_not_divide_cluster_offset_differences
        nextFilter filterIsPrime filterIsAtLeastFive).2.2.1
    have sixIsCoprimeToFilter : Nat.Coprime 6 nextFilter :=
      (filterIsPrime.coprime_iff_not_dvd.mpr filterDoesNotDivideSix).symm
    have remainingProductIsCoprimeToFilter : (remainingPrimes.prod id).Coprime nextFilter := by
      apply Nat.coprime_prod_left_iff.mpr
      intro remainingPrime remainingPrimeOccurs
      have remainingPrimeIsPrime :=
        (everyRemainingFilterIsPrimeAtLeastFive remainingPrime remainingPrimeOccurs).1
      have primesAreDistinct : remainingPrime ≠ nextFilter := by
        intro samePrime
        apply filterIsNotAlreadyInstalled
        simpa only [samePrime] using remainingPrimeOccurs
      exact (Nat.coprime_primes remainingPrimeIsPrime filterIsPrime).mpr primesAreDistinct
    have oldPeriodIsCoprimeToFilter : (6 * remainingPrimes.prod id).Coprime nextFilter :=
      Nat.coprime_mul_iff_left.mpr ⟨sixIsCoprimeToFilter, remainingProductIsCoprimeToFilter⟩
    have insertedPeriodIsExpandedPeriod :
        6 * (insert nextFilter remainingPrimes).prod id =
          (6 * remainingPrimes.prod id) * nextFilter := by
      rw [Finset.prod_insert filterIsNotAlreadyInstalled]
      calc
        6 * (nextFilter * remainingPrimes.prod id) =
            6 * (remainingPrimes.prod id * nextFilter) :=
          congrArg (fun factor : Nat => 6 * factor) (Nat.mul_comm _ _)
        _ = (6 * remainingPrimes.prod id) * nextFilter := (Nat.mul_assoc _ _ _).symm
    calc
      (cyclicClusterStartsCoprimeToPeriod
          (6 * (insert nextFilter remainingPrimes).prod id)).length =
          (cyclicClusterStartsCoprimeToPeriod
            ((6 * remainingPrimes.prod id) * nextFilter)).length :=
        congrArg (fun period : Nat => (cyclicClusterStartsCoprimeToPeriod period).length)
          insertedPeriodIsExpandedPeriod
      _ = (cyclicClusterStartsCoprimeToPeriod (6 * remainingPrimes.prod id)).length *
          (nextFilter - 4) :=
        cyclic_cluster_count_multiplies_by_next_prime (6 * remainingPrimes.prod id)
          nextFilter (dvd_mul_right 6 _) oldPeriodIsCoprimeToFilter filterIsPrime filterIsAtLeastFive
      _ = remainingPrimes.prod (fun prime => prime - 4) * (nextFilter - 4) :=
        congrArg (fun count : Nat => count * (nextFilter - 4))
          (productForRemainingPrimes everyRemainingFilterIsPrimeAtLeastFive)
      _ = (insert nextFilter remainingPrimes).prod (fun prime => prime - 4) := by
        rw [Finset.prod_insert filterIsNotAlreadyInstalled]
        exact Nat.mul_comm _ _

theorem cyclic_cluster_count_for_installed_primes
    (installedPrimes : Finset Nat)
    (everyInstalledFactorIsPrime : ∀ prime ∈ installedPrimes, prime.Prime)
    (twoIsInstalled : 2 ∈ installedPrimes) (threeIsInstalled : 3 ∈ installedPrimes) :
    (cyclicClusterStartsCoprimeToPeriod (installedPrimes.prod id)).length =
      (installedPrimes.filter (fun prime => 5 ≤ prime)).prod (fun prime => prime - 4) := by
  let largeInstalledPrimes := installedPrimes.filter (fun prime => 5 ≤ prime)
  have everyLargeInstalledFilterIsPrimeAtLeastFive :
      ∀ prime ∈ largeInstalledPrimes, prime.Prime ∧ 5 ≤ prime := by
    intro prime primeIsLargeInstalled
    obtain ⟨primeIsInstalled, primeIsAtLeastFive⟩ := Finset.mem_filter.mp primeIsLargeInstalled
    exact ⟨everyInstalledFactorIsPrime prime primeIsInstalled, primeIsAtLeastFive⟩
  have installedPrimesDecompose : installedPrimes = insert 2 (insert 3 largeInstalledPrimes) := by
    ext prime
    constructor
    · intro primeIsInstalled
      have primeIsPrime := everyInstalledFactorIsPrime prime primeIsInstalled
      have primeIsAtLeastTwo := primeIsPrime.two_le
      have primeIsNotFour : prime ≠ 4 := by
        intro primeEqualsFour
        have fourIsPrime : Nat.Prime 4 := primeEqualsFour ▸ primeIsPrime
        exact (by decide : ¬ Nat.Prime 4) fourIsPrime
      have primeIsTwoThreeOrLarge : prime = 2 ∨ prime = 3 ∨ 5 ≤ prime := by omega
      rcases primeIsTwoThreeOrLarge with rfl | rfl | primeIsAtLeastFive
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨primeIsInstalled, primeIsAtLeastFive⟩))
    · intro primeIsInDecomposition
      rcases Finset.mem_insert.mp primeIsInDecomposition with rfl | primeIsInTail
      · exact twoIsInstalled
      · rcases Finset.mem_insert.mp primeIsInTail with rfl | primeIsLargeInstalled
        · exact threeIsInstalled
        · exact (Finset.mem_filter.mp primeIsLargeInstalled).1
  have twoIsNotLarge : 2 ∉ largeInstalledPrimes := by
    intro twoIsLarge
    have twoWouldBeAtLeastFive := (Finset.mem_filter.mp twoIsLarge).2
    omega
  have threeIsNotLarge : 3 ∉ largeInstalledPrimes := by
    intro threeIsLarge
    have threeWouldBeAtLeastFive := (Finset.mem_filter.mp threeIsLarge).2
    omega
  have twoIsNotInRemainingFactors : 2 ∉ insert 3 largeInstalledPrimes := by
    intro twoIsInRemainingFactors
    rcases Finset.mem_insert.mp twoIsInRemainingFactors with twoWouldEqualThree | twoIsLarge
    · omega
    · exact twoIsNotLarge twoIsLarge
  have installedPeriodFactorization : installedPrimes.prod id = 6 * largeInstalledPrimes.prod id := by
    rw [installedPrimesDecompose, Finset.prod_insert twoIsNotInRemainingFactors,
      Finset.prod_insert threeIsNotLarge]
    change 2 * (3 * largeInstalledPrimes.prod id) = 6 * largeInstalledPrimes.prod id
    rw [← Nat.mul_assoc]
  rw [installedPeriodFactorization]
  exact cyclic_cluster_count_for_prime_batch_after_six
    largeInstalledPrimes everyLargeInstalledFilterIsPrimeAtLeastFive

theorem cyclic_cluster_count_for_primes_below_stage
    (stageHead : Nat) (filterThreeIsBelowStage : 3 < stageHead) :
    (cyclicClusterStartsCoprimeToPeriod
      (((Finset.range stageHead).filter Nat.Prime).prod id)).length =
      ((Finset.range stageHead).filter
        (fun prime => prime.Prime ∧ 5 ≤ prime)).prod (fun prime => prime - 4) := by
  have everyInstalledFactorIsPrime :
      ∀ prime ∈ (Finset.range stageHead).filter Nat.Prime, prime.Prime := by
    intro prime primeIsInstalled
    exact (Finset.mem_filter.mp primeIsInstalled).2
  have filterTwoIsBelowStage : 2 < stageHead := by omega
  have filterTwoIsInstalled : 2 ∈ (Finset.range stageHead).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr filterTwoIsBelowStage, Nat.prime_two⟩
  have filterThreeIsInstalled : 3 ∈ (Finset.range stageHead).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr filterThreeIsBelowStage, by decide⟩
  have cyclicClusterCountFormula := cyclic_cluster_count_for_installed_primes
    ((Finset.range stageHead).filter Nat.Prime) everyInstalledFactorIsPrime
    filterTwoIsInstalled filterThreeIsInstalled
  rw [Finset.filter_filter] at cyclicClusterCountFormula
  exact cyclicClusterCountFormula

theorem cyclic_cluster_count_is_positive_for_installed_primes
    (installedPrimes : Finset Nat)
    (everyInstalledFactorIsPrime : ∀ prime ∈ installedPrimes, prime.Prime)
    (twoIsInstalled : 2 ∈ installedPrimes) (threeIsInstalled : 3 ∈ installedPrimes) :
    0 < (cyclicClusterStartsCoprimeToPeriod (installedPrimes.prod id)).length := by
  rw [cyclic_cluster_count_for_installed_primes
    installedPrimes everyInstalledFactorIsPrime twoIsInstalled threeIsInstalled]
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro prime primeIsInLargePrimeFilter
  have primeIsAtLeastFive : 5 ≤ prime := (Finset.mem_filter.mp primeIsInLargePrimeFilter).2
  omega

theorem cyclic_cluster_count_increases_for_incoming_prime_above_five
    (oldPeriod nextFilter : Nat) (sixDividesOldPeriod : 6 ∣ oldPeriod)
    (periodIsCoprimeToFilter : oldPeriod.Coprime nextFilter)
    (filterIsPrime : nextFilter.Prime) (filterIsAboveFive : 5 < nextFilter)
    (oldClusterCountIsPositive : 0 < (cyclicClusterStartsCoprimeToPeriod oldPeriod).length) :
    (cyclicClusterStartsCoprimeToPeriod oldPeriod).length <
      (cyclicClusterStartsCoprimeToPeriod (oldPeriod * nextFilter)).length := by
  have filterIsAtLeastFive : 5 ≤ nextFilter := Nat.le_of_lt filterIsAboveFive
  have survivorMultiplierExceedsOne : 1 < nextFilter - 4 := by omega
  rw [cyclic_cluster_count_multiplies_by_next_prime
    oldPeriod nextFilter sixDividesOldPeriod periodIsCoprimeToFilter filterIsPrime filterIsAtLeastFive]
  calc
    (cyclicClusterStartsCoprimeToPeriod oldPeriod).length =
        (cyclicClusterStartsCoprimeToPeriod oldPeriod).length * 1 := (Nat.mul_one _).symm
    _ < (cyclicClusterStartsCoprimeToPeriod oldPeriod).length * (nextFilter - 4) :=
      Nat.mul_lt_mul_of_pos_left survivorMultiplierExceedsOne oldClusterCountIsPositive

end PrimeNumbers
