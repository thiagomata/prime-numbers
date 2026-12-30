import PrimeNumbers.ClusterGapCount
import PrimeNumbers.GlobalGapCount

namespace PrimeNumbers

/-- Number of accepted positions (units) in one complete period modulo period. -/
def acceptedPositionCount (period : Nat) [NeZero period] : Nat :=
  ((Finset.univ : Finset (ZMod period)).filter IsUnit).card

/-- A value coprime to a prime is positive, since zero shares that prime factor. -/
private theorem coprime_to_prime_is_positive
    (value prime : Nat) (primeIsPrime : prime.Prime) (valueIsCoprime : value.Coprime prime) :
    0 < value := by
  apply Nat.pos_of_ne_zero
  intro valueEqualsZero
  have primeDividesValue : prime ∣ value := by
    rw [valueEqualsZero]
    exact dvd_zero prime
  have primeEqualsOne := Nat.eq_one_of_dvd_coprimes
    valueIsCoprime primeDividesValue (dvd_refl prime)
  exact primeIsPrime.ne_one primeEqualsOne

/-- A prime period r has exactly r - 1 accepted positions. -/
theorem accepted_position_count_for_prime (prime : Nat) [NeZero prime]
    (primeIsPrime : prime.Prime) :
    acceptedPositionCount prime = prime - 1 := by
  unfold acceptedPositionCount
  have primeIsPositive : 0 < prime := primeIsPrime.pos
  have unitsCountEqualsNaturalCoprimeCount :
      ((Finset.univ : Finset (ZMod prime)).filter IsUnit).card =
        ((Finset.range prime).filter (fun value => value.Coprime prime)).card := by
    apply Finset.card_bij (fun (residue : ZMod prime) _ => residue.val)
    · intro residue residueIsUnit
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt residue, ?_⟩
      have castValIsUnit : IsUnit (residue.val : ZMod prime) := by
        simpa only [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp residueIsUnit).2
      exact (ZMod.isUnit_iff_coprime residue.val prime).mp castValIsUnit
    · intro earlierResidue _ laterResidue _ equalValues
      simpa only [ZMod.natCast_zmod_val] using
        congrArg (fun value : Nat => (value : ZMod prime)) equalValues
    · intro value valueIsCoprime
      have valueIsBelowPrime := Finset.mem_range.mp (Finset.mem_filter.mp valueIsCoprime).1
      refine ⟨(value : ZMod prime), ?_, ZMod.val_cast_of_lt valueIsBelowPrime⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      apply (ZMod.isUnit_iff_coprime value prime).mpr
      exact (Finset.mem_filter.mp valueIsCoprime).2
  have coprimeRangeCountEqualsPrimeMinusOne :
      ((Finset.range prime).filter (fun value => value.Coprime prime)).card = prime - 1 := by
    calc
      ((Finset.range prime).filter (fun value => value.Coprime prime)).card =
          (Finset.range (prime - 1)).card := by
        apply Finset.card_bij (fun (value : Nat) _ => value - 1)
        · intro value valueIsCoprime
          apply Finset.mem_range.mpr
          have valueIsBelowPrime := Finset.mem_range.mp (Finset.mem_filter.mp valueIsCoprime).1
          have valueIsCoprimeToPrime := (Finset.mem_filter.mp valueIsCoprime).2
          have valueIsPositive := coprime_to_prime_is_positive
            value prime primeIsPrime valueIsCoprimeToPrime
          omega
        · intro earlierValue earlierValueIsCoprime laterValue laterValueIsCoprime
            equalPredecessors
          have earlierIsCoprime := (Finset.mem_filter.mp earlierValueIsCoprime).2
          have laterIsCoprime := (Finset.mem_filter.mp laterValueIsCoprime).2
          have earlierIsPositive := coprime_to_prime_is_positive
            earlierValue prime primeIsPrime earlierIsCoprime
          have laterIsPositive := coprime_to_prime_is_positive
            laterValue prime primeIsPrime laterIsCoprime
          omega
        · intro predecessor predecessorIsInRange
          refine ⟨predecessor + 1, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_range]
          have predecessorIsBelowPrimeMinusOne := Finset.mem_range.mp predecessorIsInRange
          refine ⟨by omega, ?_⟩
          rw [Nat.coprime_comm, primeIsPrime.coprime_iff_not_dvd]
          intro primeDividesSuccessor
          have successorIsPositive : 0 < predecessor + 1 := Nat.succ_pos _
          have primeIsAtMostSuccessor := Nat.le_of_dvd successorIsPositive primeDividesSuccessor
          omega
      _ = prime - 1 := Finset.card_range (prime - 1)
  rw [unitsCountEqualsNaturalCoprimeCount, coprimeRangeCountEqualsPrimeMinusOne]

/--
Accepted positions multiply across coprime periods by the Chinese remainder
equivalence, which preserves units componentwise.
-/
theorem accepted_position_count_multiplies_for_coprime_periods
    (firstPeriod secondPeriod : Nat) [NeZero firstPeriod] [NeZero secondPeriod]
    (periodsAreCoprime : firstPeriod.Coprime secondPeriod) :
    acceptedPositionCount (firstPeriod * secondPeriod) =
      acceptedPositionCount firstPeriod * acceptedPositionCount secondPeriod := by
  let ringEquivalence := ZMod.chineseRemainder periodsAreCoprime
  have unitsTransport : ∀ residue : ZMod (firstPeriod * secondPeriod),
      IsUnit residue ↔ IsUnit (ringEquivalence residue) := by
    intro residue
    constructor
    · exact fun residueIsUnit => residueIsUnit.map ringEquivalence
    · intro mappedResidueIsUnit
      have transportedBack := mappedResidueIsUnit.map ringEquivalence.symm
      simpa using transportedBack
  unfold acceptedPositionCount
  have unitsCountEqualsProductCount :
      ((Finset.univ : Finset (ZMod (firstPeriod * secondPeriod))).filter IsUnit).card =
        (((Finset.univ : Finset (ZMod firstPeriod)).filter IsUnit) ×ˢ
          ((Finset.univ : Finset (ZMod secondPeriod)).filter IsUnit)).card := by
    apply Finset.card_bij (fun (residue : ZMod (firstPeriod * secondPeriod)) _ =>
      ringEquivalence residue)
    · intro residue residueIsUnit
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      have residueIsUnitAsUnit : IsUnit residue := (Finset.mem_filter.mp residueIsUnit).2
      have mappedIsUnit : IsUnit (ringEquivalence residue) :=
        (unitsTransport residue).mp residueIsUnitAsUnit
      exact Prod.isUnit_iff.mp mappedIsUnit
    · intro earlierResidue _ laterResidue _ equalPairs
      exact ringEquivalence.injective equalPairs
    · intro pair pairIsInProduct
      have pairComponents := Finset.mem_product.mp pairIsInProduct
      have firstIsUnit := (Finset.mem_filter.mp pairComponents.1).2
      have secondIsUnit := (Finset.mem_filter.mp pairComponents.2).2
      refine ⟨ringEquivalence.symm pair, ?_, ringEquivalence.apply_symm_apply pair⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [unitsTransport, RingEquiv.apply_symm_apply]
      exact Prod.isUnit_iff.mpr ⟨firstIsUnit, secondIsUnit⟩
  rw [unitsCountEqualsProductCount, Finset.card_product]

/--
Accepted-position proportion law (article Section 3.4). When an incoming prime
r >= 5 coprime to a period M divisible by 6 is installed, the proportion of
accepted positions carrying a (2,4,2) cluster is multiplied by (r-4)/(r-1).
Stated in cross-multiplied natural form:
C(M*r) * A(M) * (r - 1) = C(M) * A(M*r) * (r - 4).
-/
theorem cluster_accepted_position_proportion_scales_by_prime_ratio
    (oldPeriod incomingPrime : Nat)
    [NeZero oldPeriod] [NeZero incomingPrime]
    (sixDividesOldPeriod : 6 ∣ oldPeriod)
    (periodIsCoprimeToIncomingPrime : oldPeriod.Coprime incomingPrime)
    (incomingPrimeIsPrime : incomingPrime.Prime)
    (incomingPrimeIsAtLeastFive : 5 ≤ incomingPrime) :
    (cyclicClusterStartsCoprimeToPeriod (oldPeriod * incomingPrime)).length *
        acceptedPositionCount oldPeriod * (incomingPrime - 1) =
      (cyclicClusterStartsCoprimeToPeriod oldPeriod).length *
        acceptedPositionCount (oldPeriod * incomingPrime) * (incomingPrime - 4) := by
  have clusterCountScales := cyclic_cluster_count_multiplies_by_next_prime
    oldPeriod incomingPrime sixDividesOldPeriod periodIsCoprimeToIncomingPrime
    incomingPrimeIsPrime incomingPrimeIsAtLeastFive
  have acceptedCountScales :
      acceptedPositionCount (oldPeriod * incomingPrime) =
        acceptedPositionCount oldPeriod * (incomingPrime - 1) := by
    rw [accepted_position_count_multiplies_for_coprime_periods
      oldPeriod incomingPrime periodIsCoprimeToIncomingPrime,
      accepted_position_count_for_prime incomingPrime incomingPrimeIsPrime]
  rw [clusterCountScales, acceptedCountScales]
  ac_rfl

end PrimeNumbers
