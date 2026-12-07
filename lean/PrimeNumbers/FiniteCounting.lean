import Init

namespace PrimeNumbers

/--
An injection from a duplicate-free finite list into another list bounds its
length. The target may contain duplicates, so its length can overcount a set.
-/
theorem distinct_source_length_is_at_most_target_length_of_injective_mapping
    (sourceValues targetValues : List Nat) (mapping : Nat → Nat) :
    sourceValues.Nodup →
    (∀ sourceValue ∈ sourceValues, mapping sourceValue ∈ targetValues) →
    (∀ firstSourceValue ∈ sourceValues, ∀ secondSourceValue ∈ sourceValues,
      mapping firstSourceValue = mapping secondSourceValue → firstSourceValue = secondSourceValue) →
    sourceValues.length ≤ targetValues.length := by
  induction sourceValues generalizing targetValues with
  | nil =>
    intro sourceValuesAreDistinct mappingSendsSourceValuesIntoTarget mappingIsInjectiveOnSourceValues
    simp
  | cons firstSourceValue remainingSourceValues remainingDistinctSourcesFitSmallerTarget =>
    intro sourceValuesAreDistinct mappingSendsSourceValuesIntoTarget mappingIsInjectiveOnSourceValues
    have firstMappedValueOccursInTarget : mapping firstSourceValue ∈ targetValues :=
      mappingSendsSourceValuesIntoTarget firstSourceValue (by simp)
    have remainingSourceValuesAreDistinct : remainingSourceValues.Nodup :=
      (List.nodup_cons.mp sourceValuesAreDistinct).2
    have remainingSourceLengthFitsTargetWithoutFirstImage :
        remainingSourceValues.length ≤ (targetValues.erase (mapping firstSourceValue)).length := by
      apply remainingDistinctSourcesFitSmallerTarget _ remainingSourceValuesAreDistinct
      · intro sourceValue sourceValueOccursInTail
        have differentMappedValues : mapping sourceValue ≠ mapping firstSourceValue := by
          intro equalMappedValues
          have equalSourceValues : sourceValue = firstSourceValue :=
            mappingIsInjectiveOnSourceValues sourceValue (by simp [sourceValueOccursInTail])
              firstSourceValue (by simp) equalMappedValues
          apply (List.nodup_cons.mp sourceValuesAreDistinct).1
          simpa only [equalSourceValues] using sourceValueOccursInTail
        exact (List.mem_erase_of_ne differentMappedValues).mpr
          (mappingSendsSourceValuesIntoTarget sourceValue (by simp [sourceValueOccursInTail]))
      · intro firstValue firstValueOccursInTail secondValue secondValueOccursInTail equalMappedValues
        exact mappingIsInjectiveOnSourceValues
          firstValue (by simp [firstValueOccursInTail])
          secondValue (by simp [secondValueOccursInTail]) equalMappedValues
    have targetLengthAfterRemovingFirstImage :
        (targetValues.erase (mapping firstSourceValue)).length = targetValues.length - 1 :=
      List.length_erase_of_mem firstMappedValueOccursInTarget
    have targetIsNonempty : 0 < targetValues.length :=
      List.length_pos_of_mem firstMappedValueOccursInTarget
    simp only [List.length_cons]
    omega

end PrimeNumbers
