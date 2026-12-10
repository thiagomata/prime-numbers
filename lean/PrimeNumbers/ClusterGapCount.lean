import PrimeNumbers.GlobalGapCount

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

end PrimeNumbers
