import Init

namespace PrimeNumbers

/--
Rotation preserves the multiplicity of every gap value, including duplicates.

Property: properties/sieve-sequence/rotation-preserves-cyclic-gap-counts.md.
Article: articles/chapter6/gap-dynamics.md, section 3.5.
The article assumes a nonempty cycle; this statement also covers empty lists.
`rotateLeft` moves the initial segment to the end, matching the article's
leftward cyclic indexing. This is a mathematical model, not a refinement proof
of the Scala implementation.
-/
theorem rotation_preserves_cyclic_gap_counts
    (cycleGaps : List Int) (rotationOffset : Nat) (gapValue : Int) :
    (cycleGaps.rotateLeft rotationOffset).count gapValue = cycleGaps.count gapValue := by
  unfold List.rotateLeft
  dsimp only
  split
  · rfl
  · rw [List.count_append, Nat.add_comm, ← List.count_append,
      List.take_append_drop]

end PrimeNumbers
