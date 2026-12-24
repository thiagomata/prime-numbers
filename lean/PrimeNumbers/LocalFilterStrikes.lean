import PrimeNumbers.SafeWindowPrimality

namespace PrimeNumbers

/--
The multiplier of a multiple of the incoming prime in the square-safe window
is at least two: one copy of the incoming prime lies below the next prime head.
-/
theorem accepted_strike_multiplier_is_at_least_two
    (incomingPrime cutoffPrime multiplier : Nat)
    (incomingPrimePrecedesCutoff : incomingPrime < cutoffPrime)
    (productIsAtLeastCutoff : cutoffPrime ≤ incomingPrime * multiplier) :
    2 ≤ multiplier := by
  by_contra multiplierIsBelowTwo
  have multiplierIsAtMostOne : multiplier ≤ 1 := by omega
  have singleCopyIsAtMostIncomingPrime : incomingPrime * multiplier ≤ incomingPrime := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left incomingPrime multiplierIsAtMostOne
  omega

/--
Bertrand's postulate (Q < 2*r, kept here as an explicit external hypothesis)
bounds every multiplier of an accepted multiple of r in [Q, Q^2) strictly
below r*r. Combined with the small-prime-divisor lemma, this forces a composite
multiplier to have a prime divisor below r and hence to be already rejected.
-/
theorem accepted_strike_multiplier_is_below_incoming_prime_square
    (incomingPrime cutoffPrime multiplier : Nat)
    (incomingPrimeIsAtLeastFive : 5 ≤ incomingPrime)
    (bertrandBound : cutoffPrime < 2 * incomingPrime)
    (productIsBelowSquare : incomingPrime * multiplier < cutoffPrime * cutoffPrime) :
    multiplier < incomingPrime * incomingPrime := by
  have cutoffSquareIsAtMostUpperSquare :
      cutoffPrime * cutoffPrime ≤ (2 * incomingPrime - 1) * (2 * incomingPrime - 1) := by
    have firstFactorBound : cutoffPrime ≤ 2 * incomingPrime - 1 := by omega
    have leftBound : cutoffPrime * cutoffPrime ≤ cutoffPrime * (2 * incomingPrime - 1) :=
      Nat.mul_le_mul_left cutoffPrime firstFactorBound
    have rightBound : cutoffPrime * (2 * incomingPrime - 1) ≤
        (2 * incomingPrime - 1) * (2 * incomingPrime - 1) :=
      Nat.mul_le_mul_right (2 * incomingPrime - 1) firstFactorBound
    exact le_trans leftBound rightBound
  have upperSquareIsBelowBertrandSquare :
      (2 * incomingPrime - 1) * (2 * incomingPrime - 1) <
        (2 * incomingPrime) * (2 * incomingPrime) := by
    have rightStep : (2 * incomingPrime - 1) * (2 * incomingPrime - 1) <
        (2 * incomingPrime) * (2 * incomingPrime - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have leftStep : (2 * incomingPrime) * (2 * incomingPrime - 1) <
        (2 * incomingPrime) * (2 * incomingPrime) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact lt_trans rightStep leftStep
  have bertrandSquareIsFourIncomingSquares :
      (2 * incomingPrime) * (2 * incomingPrime) =
        4 * (incomingPrime * incomingPrime) := by
    ac_rfl
  have fourIncomingSquaresAreAtMostIncomingCube :
      4 * (incomingPrime * incomingPrime) ≤
        incomingPrime * (incomingPrime * incomingPrime) := by
    exact Nat.mul_le_mul_right (incomingPrime * incomingPrime) (by omega)
  have productIsBelowIncomingCube :
      incomingPrime * multiplier <
        incomingPrime * (incomingPrime * incomingPrime) := by
    omega
  exact Nat.lt_of_mul_lt_mul_left productIsBelowIncomingCube

/--
Every multiple of incomingPrime below cutoffPrime^2 has multiplier at most
K = floor((cutoffPrime^2 - 1) / incomingPrime).
-/
theorem accepted_strike_multiplier_is_at_most_floor_bound
    (incomingPrime cutoffPrime multiplier : Nat)
    (incomingPrimeIsPositive : 0 < incomingPrime)
    (productIsBelowSquare : incomingPrime * multiplier < cutoffPrime * cutoffPrime) :
    multiplier ≤ (cutoffPrime * cutoffPrime - 1) / incomingPrime := by
  apply (Nat.le_div_iff_mul_le incomingPrimeIsPositive).mpr
  have multiplierTimesIncomingPrime : multiplier * incomingPrime < cutoffPrime * cutoffPrime := by
    simpa only [Nat.mul_comm] using productIsBelowSquare
  omega

/--
A prime at least the cutoff is coprime to the product of all primes strictly
below the cutoff, the installed-prime period at that stage.
-/
theorem prime_at_least_cutoff_is_coprime_to_primes_below_cutoff
    (prime cutoff : Nat) (primeIsPrime : prime.Prime) (cutoffIsAtMostPrime : cutoff ≤ prime) :
    prime.Coprime (((Finset.range cutoff).filter Nat.Prime).prod id) := by
  apply Nat.Coprime.prod_right
  intro installedPrime installedPrimeIsInstalled
  have installedPrimeIsPrime : installedPrime.Prime :=
    (Finset.mem_filter.mp installedPrimeIsInstalled).2
  have installedPrimeIsBelowCutoff : installedPrime < cutoff :=
    Finset.mem_range.mp (Finset.mem_filter.mp installedPrimeIsInstalled).1
  rw [Nat.coprime_comm]
  change installedPrime.Coprime prime
  rw [installedPrimeIsPrime.coprime_iff_not_dvd]
  intro installedPrimeDividesPrime
  rcases (Nat.dvd_prime primeIsPrime).mp installedPrimeDividesPrime with
    installedPrimeIsOne | installedPrimeEqualsPrime
  · exact installedPrimeIsPrime.ne_one installedPrimeIsOne
  · omega

/--
Exact accepted local filter strikes. For an incoming prime r >= 5 with next
prime head Q satisfying Bertrand's bound Q < 2*r (an explicit external
hypothesis), a value n in [Q, Q^2) is divisible by r and coprime to the product
of primes strictly below r if and only if n = r * ell for a prime multiplier
ell with r <= ell <= floor((Q^2 - 1)/r).
-/
theorem accepted_local_strike_iff_prime_multiplier_between_incoming_prime_and_floor
    (incomingPrime cutoffPrime value : Nat)
    (incomingPrimeIsPrime : incomingPrime.Prime)
    (incomingPrimeIsAtLeastFive : 5 ≤ incomingPrime)
    (cutoffPrimeIsPrime : cutoffPrime.Prime)
    (incomingPrimePrecedesCutoff : incomingPrime < cutoffPrime)
    (bertrandBound : cutoffPrime < 2 * incomingPrime) :
    cutoffPrime ≤ value ∧ value < cutoffPrime * cutoffPrime ∧
      incomingPrime ∣ value ∧
        value.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id) ↔
    ∃ multiplier, multiplier.Prime ∧ incomingPrime ≤ multiplier ∧
      multiplier ≤ (cutoffPrime * cutoffPrime - 1) / incomingPrime ∧
      value = incomingPrime * multiplier := by
  let installedPrimes := (Finset.range incomingPrime).filter Nat.Prime
  have incomingPrimeIsPositive : 0 < incomingPrime := by omega
  constructor
  · rintro ⟨valueIsAtLeastCutoff, valueIsBelowSquare, incomingPrimeDividesValue,
        valueIsCoprimeToInstalledPrimes⟩
    obtain ⟨multiplier, valueEqualsProduct⟩ := incomingPrimeDividesValue
    have productIsAtLeastCutoff : cutoffPrime ≤ incomingPrime * multiplier := by
      simpa only [← valueEqualsProduct] using valueIsAtLeastCutoff
    have productIsBelowSquare : incomingPrime * multiplier < cutoffPrime * cutoffPrime := by
      simpa only [← valueEqualsProduct] using valueIsBelowSquare
    have multiplierIsAtLeastTwo := accepted_strike_multiplier_is_at_least_two
      incomingPrime cutoffPrime multiplier incomingPrimePrecedesCutoff productIsAtLeastCutoff
    have multiplierIsBelowIncomingPrimeSquare :=
      accepted_strike_multiplier_is_below_incoming_prime_square
        incomingPrime cutoffPrime multiplier incomingPrimeIsAtLeastFive
        bertrandBound productIsBelowSquare
    have multiplierIsAtMostFloor := accepted_strike_multiplier_is_at_most_floor_bound
      incomingPrime cutoffPrime multiplier incomingPrimeIsPositive productIsBelowSquare
    have productIsCoprimeToInstalledPrimes :
        (incomingPrime * multiplier).Coprime (installedPrimes.prod id) := by
      simpa only [installedPrimes, ← valueEqualsProduct] using valueIsCoprimeToInstalledPrimes
    have multiplierIsCoprimeToInstalledPrimes :
        multiplier.Coprime (installedPrimes.prod id) :=
      (Nat.coprime_mul_iff_left.mp productIsCoprimeToInstalledPrimes).2
    have everyPrimeBelowIncomingPrimeIsInstalled :
        ∀ smallPrime, smallPrime.Prime → smallPrime < incomingPrime →
          smallPrime ∈ installedPrimes := by
      intro smallPrime smallPrimeIsPrime smallPrimeIsBelowIncomingPrime
      simp only [installedPrimes, Finset.mem_filter, Finset.mem_range]
      exact ⟨smallPrimeIsBelowIncomingPrime, smallPrimeIsPrime⟩
    have multiplierIsPrime : multiplier.Prime :=
      coprime_value_below_square_is_prime_when_smaller_primes_are_installed
        multiplier incomingPrime installedPrimes multiplierIsAtLeastTwo
        multiplierIsBelowIncomingPrimeSquare everyPrimeBelowIncomingPrimeIsInstalled
        multiplierIsCoprimeToInstalledPrimes
    have incomingPrimeIsAtMostMultiplier : incomingPrime ≤ multiplier := by
      apply Nat.le_of_not_gt
      intro multiplierIsBelowIncomingPrime
      have multiplierIsInstalled : multiplier ∈ installedPrimes :=
        everyPrimeBelowIncomingPrimeIsInstalled multiplier multiplierIsPrime
          multiplierIsBelowIncomingPrime
      have multiplierDividesProduct : multiplier ∣ (installedPrimes.prod id) :=
        Finset.dvd_prod_of_mem id multiplierIsInstalled
      have multiplierEqualsOne := Nat.eq_one_of_dvd_coprimes
        multiplierIsCoprimeToInstalledPrimes (dvd_refl multiplier) multiplierDividesProduct
      exact multiplierIsPrime.ne_one multiplierEqualsOne
    exact ⟨multiplier, multiplierIsPrime, incomingPrimeIsAtMostMultiplier,
      multiplierIsAtMostFloor, valueEqualsProduct⟩
  · rintro ⟨multiplier, multiplierIsPrime, incomingPrimeIsAtMostMultiplier,
        multiplierIsAtMostFloor, valueEqualsProduct⟩
    have incomingPrimeDividesValue : incomingPrime ∣ value := ⟨multiplier, valueEqualsProduct⟩
    have incomingPrimeIsCoprimeToInstalledPrimes :=
      prime_at_least_cutoff_is_coprime_to_primes_below_cutoff
        incomingPrime incomingPrime incomingPrimeIsPrime (le_refl incomingPrime)
    have multiplierIsCoprimeToInstalledPrimes :=
      prime_at_least_cutoff_is_coprime_to_primes_below_cutoff
        multiplier incomingPrime multiplierIsPrime incomingPrimeIsAtMostMultiplier
    have valueIsCoprimeToInstalledPrimes :
        value.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id) := by
      rw [valueEqualsProduct, Nat.coprime_mul_iff_left]
      exact ⟨incomingPrimeIsCoprimeToInstalledPrimes, multiplierIsCoprimeToInstalledPrimes⟩
    have multiplierTimesIncomingPrimeAtMostFloorNumerator :
        multiplier * incomingPrime ≤ cutoffPrime * cutoffPrime - 1 :=
      (Nat.le_div_iff_mul_le incomingPrimeIsPositive).mp multiplierIsAtMostFloor
    have productIsAtMostFloorNumerator :
        incomingPrime * multiplier ≤ cutoffPrime * cutoffPrime - 1 := by
      simpa only [Nat.mul_comm] using multiplierTimesIncomingPrimeAtMostFloorNumerator
    have cutoffIsAtLeastTwo : 2 ≤ cutoffPrime := cutoffPrimeIsPrime.two_le
    have cutoffSquareIsPositive : 0 < cutoffPrime * cutoffPrime :=
      Nat.mul_pos (by omega) (by omega)
    have productIsBelowSquare : incomingPrime * multiplier < cutoffPrime * cutoffPrime := by
      omega
    have multiplierIsAtLeastTwo : 2 ≤ multiplier := by omega
    have twoCopiesAreAtLeastCutoff :
        cutoffPrime < incomingPrime * 2 := by
      simpa only [Nat.mul_comm] using bertrandBound
    have productIsAtLeastCutoff : cutoffPrime ≤ incomingPrime * multiplier := by
      have twoCopiesAreAtMostMultiplierCopies :
          incomingPrime * 2 ≤ incomingPrime * multiplier :=
        Nat.mul_le_mul_left incomingPrime multiplierIsAtLeastTwo
      omega
    exact ⟨by simpa only [valueEqualsProduct] using productIsAtLeastCutoff,
      by simpa only [valueEqualsProduct] using productIsBelowSquare,
      incomingPrimeDividesValue, valueIsCoprimeToInstalledPrimes⟩

/-- Accepted values struck by the incoming prime in the square-safe window
[Q, Q^2), before that prime is installed. -/
def acceptedStrikeValues (incomingPrime cutoffPrime : Nat) : Finset Nat :=
  (Finset.Ico cutoffPrime (cutoffPrime * cutoffPrime)).filter (fun value =>
    incomingPrime ∣ value ∧
      value.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id))

/-- Prime multipliers ell with r <= ell <= floor((Q^2 - 1)/r), counted by
A(r,Q) = pi(K) - pi(r - 1) in the article. -/
def acceptedStrikeMultipliers (incomingPrime cutoffPrime : Nat) : Finset Nat :=
  (Finset.range ((cutoffPrime * cutoffPrime - 1) / incomingPrime + 1)).filter
    (fun multiplier => incomingPrime ≤ multiplier ∧ multiplier.Prime)

/--
Exact accepted local strike count. Division by the incoming prime is a
bijection from accepted struck values in [Q, Q^2) onto prime multipliers in
[r, floor((Q^2 - 1)/r)], so the local strike count is the cardinality of that
multiplier set, i.e. A(r,Q) = pi(K) - pi(r - 1). Bertrand's bound is an
explicit external hypothesis.
-/
theorem accepted_local_strike_count_equals_prime_multiplier_count
    (incomingPrime cutoffPrime : Nat)
    (incomingPrimeIsPrime : incomingPrime.Prime)
    (incomingPrimeIsAtLeastFive : 5 ≤ incomingPrime)
    (cutoffPrimeIsPrime : cutoffPrime.Prime)
    (incomingPrimePrecedesCutoff : incomingPrime < cutoffPrime)
    (bertrandBound : cutoffPrime < 2 * incomingPrime) :
    (acceptedStrikeValues incomingPrime cutoffPrime).card =
      (acceptedStrikeMultipliers incomingPrime cutoffPrime).card := by
  have incomingPrimeIsPositive : 0 < incomingPrime := by omega
  apply Finset.card_bij (fun value _ => value / incomingPrime)
  · intro value valueIsStruck
    have valueIsInWindow : value ∈ Finset.Ico cutoffPrime (cutoffPrime * cutoffPrime) :=
      (Finset.mem_filter.mp valueIsStruck).1
    have valueIsCoprime :
        value.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id) :=
      (Finset.mem_filter.mp valueIsStruck).2.2
    have strikeCharacterization :=
      (accepted_local_strike_iff_prime_multiplier_between_incoming_prime_and_floor
        incomingPrime cutoffPrime value incomingPrimeIsPrime incomingPrimeIsAtLeastFive
        cutoffPrimeIsPrime incomingPrimePrecedesCutoff bertrandBound).mp
        ⟨Finset.mem_Ico.mp valueIsInWindow |>.1,
          Finset.mem_Ico.mp valueIsInWindow |>.2,
          (Finset.mem_filter.mp valueIsStruck).2.1, valueIsCoprime⟩
    obtain ⟨multiplier, multiplierIsPrime, incomingPrimeIsAtMostMultiplier,
        multiplierIsAtMostFloor, valueEqualsProduct⟩ := strikeCharacterization
    have quotientEqualsMultiplier : value / incomingPrime = multiplier := by
      rw [valueEqualsProduct, Nat.mul_div_cancel_left multiplier incomingPrimeIsPositive]
    rw [acceptedStrikeMultipliers, Finset.mem_filter, Finset.mem_range, quotientEqualsMultiplier]
    exact ⟨Nat.lt_succ_of_le multiplierIsAtMostFloor,
      incomingPrimeIsAtMostMultiplier, multiplierIsPrime⟩
  · intro firstValue firstIsStruck secondValue secondIsStruck quotientsAreEqual
    have firstCoprime :
        firstValue.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id) :=
      (Finset.mem_filter.mp firstIsStruck).2.2
    have secondCoprime :
        secondValue.Coprime (((Finset.range incomingPrime).filter Nat.Prime).prod id) :=
      (Finset.mem_filter.mp secondIsStruck).2.2
    obtain ⟨firstMultiplier, firstMultiplierIsPrime, firstLowerBound,
        firstUpperBound, firstValueEqualsProduct⟩ :=
      (accepted_local_strike_iff_prime_multiplier_between_incoming_prime_and_floor
        incomingPrime cutoffPrime firstValue incomingPrimeIsPrime incomingPrimeIsAtLeastFive
        cutoffPrimeIsPrime incomingPrimePrecedesCutoff bertrandBound).mp
        ⟨Finset.mem_Ico.mp (Finset.mem_filter.mp firstIsStruck).1 |>.1,
          Finset.mem_Ico.mp (Finset.mem_filter.mp firstIsStruck).1 |>.2,
          (Finset.mem_filter.mp firstIsStruck).2.1, firstCoprime⟩
    obtain ⟨secondMultiplier, secondMultiplierIsPrime, secondLowerBound,
        secondUpperBound, secondValueEqualsProduct⟩ :=
      (accepted_local_strike_iff_prime_multiplier_between_incoming_prime_and_floor
        incomingPrime cutoffPrime secondValue incomingPrimeIsPrime incomingPrimeIsAtLeastFive
        cutoffPrimeIsPrime incomingPrimePrecedesCutoff bertrandBound).mp
        ⟨Finset.mem_Ico.mp (Finset.mem_filter.mp secondIsStruck).1 |>.1,
          Finset.mem_Ico.mp (Finset.mem_filter.mp secondIsStruck).1 |>.2,
          (Finset.mem_filter.mp secondIsStruck).2.1, secondCoprime⟩
    have firstQuotient : firstValue / incomingPrime = firstMultiplier := by
      rw [firstValueEqualsProduct, Nat.mul_div_cancel_left firstMultiplier incomingPrimeIsPositive]
    have secondQuotient : secondValue / incomingPrime = secondMultiplier := by
      rw [secondValueEqualsProduct, Nat.mul_div_cancel_left secondMultiplier incomingPrimeIsPositive]
    rw [firstQuotient, secondQuotient] at quotientsAreEqual
    rw [firstValueEqualsProduct, secondValueEqualsProduct, quotientsAreEqual]
  · intro multiplier multiplierIsA_strike_multiplier
    have multiplierIsBelowFloor :
        multiplier < (cutoffPrime * cutoffPrime - 1) / incomingPrime + 1 :=
      Finset.mem_range.mp (Finset.mem_filter.mp multiplierIsA_strike_multiplier).1
    have multiplierIsAtMostFloor :
        multiplier ≤ (cutoffPrime * cutoffPrime - 1) / incomingPrime := by omega
    have incomingPrimeIsAtMostMultiplier :
        incomingPrime ≤ multiplier := (Finset.mem_filter.mp multiplierIsA_strike_multiplier).2.1
    have multiplierIsPrime : multiplier.Prime :=
      (Finset.mem_filter.mp multiplierIsA_strike_multiplier).2.2
    refine ⟨incomingPrime * multiplier, ?_, ?_⟩
    · rw [acceptedStrikeValues, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have twoCopiesAreAtLeastCutoff : cutoffPrime < incomingPrime * 2 := by
          simpa only [Nat.mul_comm] using bertrandBound
        have twoCopiesAreAtMostMultiplierCopies :
            incomingPrime * 2 ≤ incomingPrime * multiplier :=
          Nat.mul_le_mul_left incomingPrime (by omega)
        omega
      · have multiplierTimesIncomingPrimeAtMostFloorNumerator :
            multiplier * incomingPrime ≤ cutoffPrime * cutoffPrime - 1 :=
          (Nat.le_div_iff_mul_le incomingPrimeIsPositive).mp multiplierIsAtMostFloor
        have productIsAtMostFloorNumerator :
            incomingPrime * multiplier ≤ cutoffPrime * cutoffPrime - 1 := by
          simpa only [Nat.mul_comm] using multiplierTimesIncomingPrimeAtMostFloorNumerator
        have cutoffIsAtLeastTwo : 2 ≤ cutoffPrime := cutoffPrimeIsPrime.two_le
        have cutoffSquareIsPositive : 0 < cutoffPrime * cutoffPrime :=
          Nat.mul_pos (by omega) (by omega)
        omega
      · exact ⟨multiplier, rfl⟩
      · rw [Nat.coprime_mul_iff_left]
        exact ⟨
          prime_at_least_cutoff_is_coprime_to_primes_below_cutoff
            incomingPrime incomingPrime incomingPrimeIsPrime (le_refl incomingPrime),
          prime_at_least_cutoff_is_coprime_to_primes_below_cutoff
            multiplier incomingPrime multiplierIsPrime incomingPrimeIsAtMostMultiplier⟩
    · exact Nat.mul_div_cancel_left multiplier incomingPrimeIsPositive

end PrimeNumbers
