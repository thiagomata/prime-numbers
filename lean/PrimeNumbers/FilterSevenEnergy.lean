import PrimeNumbers.FilterSevenIntervalBound
import Mathlib.Data.Nat.Cast.Basic

namespace PrimeNumbers

/-- The scaled filter-seven discrepancy on any signed finite interval has
squared natural magnitude at most 324. -/
theorem filter_seven_signed_interval_squared_magnitude_is_at_most_324
    (startValue : Int) (intervalLength : Nat) :
    ((Finset.range intervalLength).sum
      (fun offsetFromStart => filterSevenIntWeight (startValue + offsetFromStart))).natAbs ^ 2 ≤
      324 := by
  let scaledIntervalSum : Int := (Finset.range intervalLength).sum
    (fun offsetFromStart => filterSevenIntWeight (startValue + offsetFromStart))
  have signedIntervalBounds : -18 ≤ scaledIntervalSum ∧ scaledIntervalSum ≤ 18 :=
    filter_seven_int_interval_weight_stays_between_minus_eighteen_and_eighteen
      startValue intervalLength
  have castMagnitudeIsAtMostEighteen : (scaledIntervalSum.natAbs : Int) ≤ 18 := by
    by_cases intervalSumIsNonnegative : 0 ≤ scaledIntervalSum
    · have magnitudeEqualsIntervalSum : (scaledIntervalSum.natAbs : Int) = scaledIntervalSum :=
        Int.natAbs_of_nonneg intervalSumIsNonnegative
      calc
        (scaledIntervalSum.natAbs : Int) = scaledIntervalSum := magnitudeEqualsIntervalSum
        _ ≤ 18 := signedIntervalBounds.2
    · have intervalSumIsNonpositive : scaledIntervalSum ≤ 0 := by
        omega
      have magnitudeEqualsNegatedSum : (scaledIntervalSum.natAbs : Int) = -scaledIntervalSum :=
        Int.ofNat_natAbs_of_nonpos intervalSumIsNonpositive
      have negatedSumIsAtMostEighteen : -scaledIntervalSum ≤ 18 := by
        omega
      calc
        (scaledIntervalSum.natAbs : Int) = -scaledIntervalSum := magnitudeEqualsNegatedSum
        _ ≤ 18 := negatedSumIsAtMostEighteen
  have magnitudeIsAtMostEighteen : scaledIntervalSum.natAbs ≤ 18 := by
    omega
  have squaredMagnitudeBound :
      scaledIntervalSum.natAbs * scaledIntervalSum.natAbs ≤ 18 * 18 :=
    Nat.mul_le_mul magnitudeIsAtMostEighteen magnitudeIsAtMostEighteen
  change scaledIntervalSum.natAbs ^ 2 ≤ 324
  simpa only [pow_two] using squaredMagnitudeBound

/-- Denominator-cleared Section 7 energy estimate for a nonnegative numerator
scale. Transport to the article's rational coefficients is a separate step. -/
theorem filter_seven_signed_interval_energy_bound_cleared_denominators
    (startValue : Int) (intervalLength populationScale : Nat) :
    5 * (populationScale * ((Finset.range intervalLength).sum
      (fun offsetFromStart => filterSevenIntWeight (startValue + offsetFromStart))).natAbs ^ 2) ≤
      (30 * 54) * populationScale := by
  let intervalMagnitude : Nat := ((Finset.range intervalLength).sum
    (fun offsetFromStart => filterSevenIntWeight (startValue + offsetFromStart))).natAbs
  have squaredMagnitudeBound : intervalMagnitude ^ 2 ≤ 324 :=
    filter_seven_signed_interval_squared_magnitude_is_at_most_324 startValue intervalLength
  have populationWeightedBound : populationScale * intervalMagnitude ^ 2 ≤ populationScale * 324 :=
    Nat.mul_le_mul_left populationScale squaredMagnitudeBound
  have fiveTimesWeightedBound :
      5 * (populationScale * intervalMagnitude ^ 2) ≤ 5 * (populationScale * 324) :=
    Nat.mul_le_mul_left 5 populationWeightedBound
  have energyConstantsAgree : 5 * 324 = 30 * 54 := by
    decide
  have boundHasArticleConstants : 5 * (populationScale * 324) = (30 * 54) * populationScale := by
    calc
      5 * (populationScale * 324) = populationScale * (5 * 324) :=
        Nat.mul_left_comm 5 populationScale 324
      _ = populationScale * (30 * 54) :=
        congrArg (fun coefficient : Nat => populationScale * coefficient) energyConstantsAgree
      _ = (30 * 54) * populationScale := Nat.mul_comm populationScale (30 * 54)
  change 5 * (populationScale * intervalMagnitude ^ 2) ≤ (30 * 54) * populationScale
  calc
    5 * (populationScale * intervalMagnitude ^ 2) ≤ 5 * (populationScale * 324) :=
      fiveTimesWeightedBound
    _ = (30 * 54) * populationScale := boundHasArticleConstants

/-- Cleared coefficient algebra for filter seven. The two weight relations
must separately be established for the article's actual chain coefficients. -/
theorem filter_seven_energy_coefficient_identity_cleared_denominators
    {coefficientType : Type*} [CommRing coefficientType]
    (layerWeight populationScale energyCoefficient : coefficientType)
    (layerWeightRelation : (3 : coefficientType) * layerWeight = 7 * populationScale)
    (energyCoefficientRelation : (10 : coefficientType) * energyCoefficient = 7 * layerWeight) :
    (30 : coefficientType) * energyCoefficient = 49 * populationScale := by
  have thirtyFactorization : (30 : coefficientType) = 3 * 10 :=
    Nat.cast_mul 3 10
  have fortyNineFactorization : (49 : coefficientType) = 7 * 7 :=
    Nat.cast_mul 7 7
  calc
    (30 : coefficientType) * energyCoefficient = (3 * 10) * energyCoefficient :=
      congrArg (fun coefficient : coefficientType => coefficient * energyCoefficient)
        thirtyFactorization
    _ = 3 * (10 * energyCoefficient) := mul_assoc 3 10 energyCoefficient
    _ = 3 * (7 * layerWeight) :=
      congrArg (fun weightedValue : coefficientType => 3 * weightedValue) energyCoefficientRelation
    _ = 7 * (3 * layerWeight) := mul_left_comm 3 7 layerWeight
    _ = 7 * (7 * populationScale) :=
      congrArg (fun weightedValue : coefficientType => 7 * weightedValue) layerWeightRelation
    _ = (7 * 7) * populationScale := (mul_assoc 7 7 populationScale).symm
    _ = 49 * populationScale :=
      congrArg (fun coefficient : coefficientType => coefficient * populationScale)
        fortyNineFactorization.symm

end PrimeNumbers
