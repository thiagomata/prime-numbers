import PrimeNumbers.LocalWindowDeletion
import PrimeNumbers.LocalFilterStrikes

namespace PrimeNumbers

/-- Ordered accepted values below squareBound before installing incomingPrime:
every value coprime to the product of primes strictly below incomingPrime. -/
def preFilterAcceptedValuesBelow (incomingPrime squareBound : Nat) : List Nat :=
  (List.range squareBound).filter (fun value =>
    decide (value.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id)))

/--
Coprimality to the installed primes below an incoming prime at least five
implies survival of both filters two and three.
-/
theorem value_coprime_to_installed_primes_survives_filters_two_and_three
    (incomingPrime value : Nat) (incomingPrimeIsAtLeastFive : 5 ≤ incomingPrime)
    (valueIsCoprime :
      value.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id)) :
    SurvivesFiltersTwoAndThree value := by
  let installedPrimes := (Finset.range incomingPrime).filter Nat.Prime
  have twoIsInstalled : 2 ∈ installedPrimes := by
    simp only [installedPrimes, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by decide⟩
  have threeIsInstalled : 3 ∈ installedPrimes := by
    simp only [installedPrimes, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by decide⟩
  have twoDividesInstalledProduct : 2 ∣ (installedPrimes.prod id) :=
    Finset.dvd_prod_of_mem id twoIsInstalled
  have threeDividesInstalledProduct : 3 ∣ (installedPrimes.prod id) :=
    Finset.dvd_prod_of_mem id threeIsInstalled
  have valueIsCoprimeToProduct : value.Coprime (installedPrimes.prod id) := by
    simpa only [installedPrimes] using valueIsCoprime
  constructor
  · intro twoDividesValue
    have twoEqualsOne := Nat.eq_one_of_dvd_coprimes
      valueIsCoprimeToProduct twoDividesValue twoDividesInstalledProduct
    omega
  · intro threeDividesValue
    have threeEqualsOne := Nat.eq_one_of_dvd_coprimes
      valueIsCoprimeToProduct threeDividesValue threeDividesInstalledProduct
    omega

/-- Two distinct values surviving filters two and three are at least two apart. -/
private theorem eligible_values_are_at_least_two_apart
    {earlierValue laterValue : Nat}
    (earlierIsEligible : SurvivesFiltersTwoAndThree earlierValue)
    (laterIsEligible : SurvivesFiltersTwoAndThree laterValue)
    (earlierPrecedesLater : earlierValue < laterValue) :
    earlierValue + 2 ≤ laterValue := by
  have earlierIsOdd := earlierIsEligible.1
  have laterIsOdd := laterIsEligible.1
  simp only [Nat.dvd_iff_mod_eq_zero] at earlierIsOdd laterIsOdd
  change (HMod.hMod earlierValue (2 : Nat) : Nat) ≠ 0 at earlierIsOdd
  change (HMod.hMod laterValue (2 : Nat) : Nat) ≠ 0 at laterIsOdd
  omega

/--
The ordered pre-filter accepted values below squareBound are separated by at
least two, since both filters two and three are installed before incomingPrime.
-/
theorem pre_filter_accepted_values_below_are_separated
    (incomingPrime squareBound : Nat) (incomingPrimeIsAtLeastFive : 5 ≤ incomingPrime) :
    (preFilterAcceptedValuesBelow incomingPrime squareBound).Pairwise
      (fun earlierValue laterValue => earlierValue + 2 ≤ laterValue) := by
  unfold preFilterAcceptedValuesBelow
  apply List.Pairwise.imp_of_mem
    (fun {earlierValue laterValue} earlierIsInList laterIsInList earlierPrecedesLater => ?_)
    (List.Pairwise.filter _ List.pairwise_lt_range)
  have earlierIsCoprime :
      earlierValue.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id) := by
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp earlierIsInList).2
  have laterIsCoprime :
      laterValue.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id) := by
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp laterIsInList).2
  exact eligible_values_are_at_least_two_apart
    (value_coprime_to_installed_primes_survives_filters_two_and_three
      incomingPrime earlierValue incomingPrimeIsAtLeastFive earlierIsCoprime)
    (value_coprime_to_installed_primes_survives_filters_two_and_three
      incomingPrime laterValue incomingPrimeIsAtLeastFive laterIsCoprime)
    earlierPrecedesLater

/--
The accepted values struck by incomingPrime in [Q, Q^2) inside the ordered
pre-filter list form the Finset acceptedStrikeValues, so their counts agree.
-/
theorem struck_pre_filter_values_count_equals_accepted_strike_values_card
    (incomingPrime cutoffPrime : Nat) :
    (acceptedValuesStruckInEligibleWindow cutoffPrime (cutoffPrime * cutoffPrime)
      incomingPrime (preFilterAcceptedValuesBelow incomingPrime (cutoffPrime * cutoffPrime))).length =
      (acceptedStrikeValues incomingPrime cutoffPrime).card := by
  let struckValues := acceptedValuesStruckInEligibleWindow cutoffPrime
    (cutoffPrime * cutoffPrime) incomingPrime
    (preFilterAcceptedValuesBelow incomingPrime (cutoffPrime * cutoffPrime))
  have coprimeValuesAreDistinct :
      ((List.range (cutoffPrime * cutoffPrime)).filter (fun value =>
        decide (value.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id)))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have struckValuesAreDistinct : struckValues.Nodup := by
    dsimp only [struckValues, acceptedValuesStruckInEligibleWindow,
      preFilterAcceptedValuesBelow]
    exact List.Nodup.filter _ (List.Nodup.filter _ coprimeValuesAreDistinct)
  have struckValuesFinsetEqualsAcceptedStrikeValues :
      struckValues.toFinset = acceptedStrikeValues incomingPrime cutoffPrime := by
    ext value
    simp only [struckValues, acceptedValuesStruckInEligibleWindow,
      preFilterAcceptedValuesBelow, acceptedStrikeValues, List.mem_toFinset,
      List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_Ico,
      decide_eq_true_eq]
    tauto
  rw [← List.toFinset_card_of_nodup struckValuesAreDistinct,
    struckValuesFinsetEqualsAcceptedStrikeValues]

/--
Sharp conditional local survival threshold (article Section 4.4). For an
incoming prime r >= 5 with next prime head Q satisfying Bertrand's bound, if
the square-safe window [Q, Q^2) initially contains more pre-filter two-gaps
than the exact local strike count A(r,Q), at least one two-gap survives filter r
with both endpoints inside that window. The local-abundance antecedent is open.
-/
theorem local_two_gap_survival_threshold
    (incomingPrime cutoffPrime : Nat)
    (incomingPrimeIsPrime : incomingPrime.Prime)
    (incomingPrimeIsAtLeastFive : 5 ≤ incomingPrime)
    (cutoffPrimeIsPrime : cutoffPrime.Prime)
    (incomingPrimePrecedesCutoff : incomingPrime < cutoffPrime)
    (bertrandBound : cutoffPrime < 2 * incomingPrime)
    (localGapsExceedStrikeCount :
      (acceptedStrikeMultipliers incomingPrime cutoffPrime).card <
        (twoGapStartsInEligibleWindow cutoffPrime (cutoffPrime * cutoffPrime)
          (preFilterAcceptedValuesBelow incomingPrime (cutoffPrime * cutoffPrime))).length) :
    0 < (twoGapStartsInEligibleWindow cutoffPrime (cutoffPrime * cutoffPrime)
      ((preFilterAcceptedValuesBelow incomingPrime (cutoffPrime * cutoffPrime)).filter
        (fun value => decide (¬ incomingPrime ∣ value)))).length := by
  let preFilterValues := preFilterAcceptedValuesBelow incomingPrime (cutoffPrime * cutoffPrime)
  let postFilterValues := preFilterValues.filter (fun value => decide (¬ incomingPrime ∣ value))
  let localGaps := twoGapStartsInEligibleWindow cutoffPrime (cutoffPrime * cutoffPrime)
    preFilterValues
  let survivingGaps := twoGapStartsInEligibleWindow cutoffPrime (cutoffPrime * cutoffPrime)
    postFilterValues
  let struckValues := acceptedValuesStruckInEligibleWindow cutoffPrime
    (cutoffPrime * cutoffPrime) incomingPrime preFilterValues
  have valuesAreSeparated := pre_filter_accepted_values_below_are_separated
    incomingPrime (cutoffPrime * cutoffPrime) incomingPrimeIsAtLeastFive
  have everyValueSurvivesFiltersTwoAndThree : ∀ value ∈ preFilterValues,
      SurvivesFiltersTwoAndThree value := by
    intro value valueIsAccepted
    have valueIsCoprime :
        value.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id) := by
      simpa only [preFilterValues, preFilterAcceptedValuesBelow, decide_eq_true_eq] using
        (List.mem_filter.mp valueIsAccepted).2
    exact value_coprime_to_installed_primes_survives_filters_two_and_three
      incomingPrime value incomingPrimeIsAtLeastFive valueIsCoprime
  have deletionCapacity : localGaps.length ≤ survivingGaps.length + struckValues.length :=
    local_two_gap_window_deletion_capacity cutoffPrime (cutoffPrime * cutoffPrime) incomingPrime
      preFilterValues valuesAreSeparated everyValueSurvivesFiltersTwoAndThree
  have struckCountEqualsMultiplierCount :
      struckValues.length = (acceptedStrikeMultipliers incomingPrime cutoffPrime).card := by
    calc
      struckValues.length = (acceptedStrikeValues incomingPrime cutoffPrime).card :=
        struck_pre_filter_values_count_equals_accepted_strike_values_card
          incomingPrime cutoffPrime
      _ = (acceptedStrikeMultipliers incomingPrime cutoffPrime).card :=
        accepted_local_strike_count_equals_prime_multiplier_count
          incomingPrime cutoffPrime incomingPrimeIsPrime incomingPrimeIsAtLeastFive
          cutoffPrimeIsPrime incomingPrimePrecedesCutoff bertrandBound
  change (acceptedStrikeMultipliers incomingPrime cutoffPrime).card < localGaps.length at localGapsExceedStrikeCount
  change 0 < survivingGaps.length
  omega

end PrimeNumbers
