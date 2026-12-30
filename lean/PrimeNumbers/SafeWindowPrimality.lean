import PrimeNumbers.GlobalGapCount

namespace PrimeNumbers

theorem composite_below_square_has_prime_divisor_below_cutoff
    (value cutoff : Nat) (valueIsAtLeastTwo : 2 ≤ value)
    (valueIsBelowSquare : value < cutoff * cutoff) (valueIsNotPrime : ¬ value.Prime) :
    ∃ prime, prime.Prime ∧ prime ∣ value ∧ prime < cutoff := by
  have valueIsNotOne : value ≠ 1 := by omega
  have valueIsPositive : 0 < value := by omega
  have smallestFactorIsPrime := Nat.minFac_prime valueIsNotOne
  have smallestFactorDividesValue := Nat.minFac_dvd value
  have smallestFactorSquareIsBelowValue : Nat.minFac value * Nat.minFac value ≤ value := by
    simpa only [pow_two] using Nat.minFac_sq_le_self valueIsPositive valueIsNotPrime
  refine ⟨Nat.minFac value, smallestFactorIsPrime, smallestFactorDividesValue, ?_⟩
  apply Nat.lt_of_not_ge
  intro cutoffIsAtMostSmallestFactor
  have cutoffSquareIsAtMostFactorSquare :
      cutoff * cutoff ≤ Nat.minFac value * Nat.minFac value :=
    Nat.mul_le_mul cutoffIsAtMostSmallestFactor cutoffIsAtMostSmallestFactor
  exact (not_lt_of_ge (le_trans cutoffSquareIsAtMostFactorSquare
    smallestFactorSquareIsBelowValue)) valueIsBelowSquare

theorem coprime_value_below_square_is_prime_when_smaller_primes_are_installed
    (value cutoff : Nat) (installedPrimes : Finset Nat)
    (valueIsAtLeastTwo : 2 ≤ value) (valueIsBelowSquare : value < cutoff * cutoff)
    (everyPrimeBelowCutoffIsInstalled :
      ∀ prime, prime.Prime → prime < cutoff → prime ∈ installedPrimes)
    (valueIsCoprime : value.Coprime (installedPrimes.prod id)) : value.Prime := by
  by_contra valueIsNotPrime
  obtain ⟨smallPrime, smallFactorIsPrime, smallFactorDividesValue, smallFactorIsBelowCutoff⟩ :=
    composite_below_square_has_prime_divisor_below_cutoff
      value cutoff valueIsAtLeastTwo valueIsBelowSquare valueIsNotPrime
  have smallFactorIsInstalled := everyPrimeBelowCutoffIsInstalled
    smallPrime smallFactorIsPrime smallFactorIsBelowCutoff
  have smallFactorDividesPeriod : smallPrime ∣ installedPrimes.prod id :=
    Finset.dvd_prod_of_mem id smallFactorIsInstalled
  have smallPrimeWouldEqualOne := Nat.eq_one_of_dvd_coprimes
    valueIsCoprime smallFactorDividesValue smallFactorDividesPeriod
  exact smallFactorIsPrime.ne_one smallPrimeWouldEqualOne

theorem safe_window_pair_with_coprime_endpoint_product_is_prime_pair
    (cutoff start : Nat) (cutoffIsPrime : cutoff.Prime)
    (startIsAtLeastCutoff : cutoff ≤ start)
    (rightEndpointIsBelowSquare : start + 2 < cutoff * cutoff)
    (endpointProductIsCoprime : (start * (start + 2)).Coprime
      (((Finset.range cutoff).filter Nat.Prime).prod id)) :
    start.Prime ∧ (start + 2).Prime := by
  have everyPrimeBelowCutoffIsInstalled :
      ∀ prime, prime.Prime → prime < cutoff →
        prime ∈ (Finset.range cutoff).filter Nat.Prime := by
    intro prime primeIsPrime primeIsBelowCutoff
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr primeIsBelowCutoff, primeIsPrime⟩
  have startIsAtLeastTwo : 2 ≤ start := le_trans cutoffIsPrime.two_le startIsAtLeastCutoff
  have rightEndpointIsAtLeastTwo : 2 ≤ start + 2 := by omega
  have startIsBelowSquare : start < cutoff * cutoff := by omega
  obtain ⟨startIsCoprime, rightEndpointIsCoprime⟩ :=
    Nat.coprime_mul_iff_left.mp endpointProductIsCoprime
  constructor
  · exact coprime_value_below_square_is_prime_when_smaller_primes_are_installed
      start cutoff ((Finset.range cutoff).filter Nat.Prime)
      startIsAtLeastTwo startIsBelowSquare everyPrimeBelowCutoffIsInstalled startIsCoprime
  · exact coprime_value_below_square_is_prime_when_smaller_primes_are_installed
      (start + 2) cutoff ((Finset.range cutoff).filter Nat.Prime)
      rightEndpointIsAtLeastTwo rightEndpointIsBelowSquare
      everyPrimeBelowCutoffIsInstalled rightEndpointIsCoprime

end PrimeNumbers
