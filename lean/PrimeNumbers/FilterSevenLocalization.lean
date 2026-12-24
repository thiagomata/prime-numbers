import Mathlib.Data.Finset.Card

namespace PrimeNumbers

/-- Admissible pre-filter-7 two-gap start residues in one period 210:
residues below 210 whose class mod 30 is 11, 17, or 29. -/
def filterSevenAdmissibleResidues : Finset Nat :=
  ((Finset.range 210).filter (fun value => value % 30 = 11 ∨ value % 30 = 17 ∨ value % 30 = 29))

/--
Article Section 7: the 21 admissible start residues in increasing order are
exactly the three classes 11,17,29 mod 30 inside one period 210.
-/
theorem filter_seven_admissible_residues_eq_explicit_list :
    filterSevenAdmissibleResidues =
      ({11, 17, 29, 41, 47, 59, 71, 77, 89, 101, 107, 119, 131, 137, 149, 161, 167, 179, 191, 197,
        209} : Finset Nat) := by
  decide

/--
Article Section 7: centered weights (scaled by 7) at admissible residues in
increasing order are 5 at harmful classes 0,5 mod 7 and -2 at harmless classes.
-/
theorem filter_seven_centered_weights_eq_explicit_list :
    (([11, 17, 29, 41, 47, 59, 71, 77, 89, 101, 107, 119, 131, 137, 149, 161, 167, 179, 191, 197,
        209] : List Nat).map (fun value => if value % 7 = 0 ∨ value % 7 = 5 then (5 : Int) else -2)) =
      [-2, -2, -2, -2, 5, -2, -2, 5, 5, -2, -2, 5, 5, -2, -2, 5, -2, -2, -2, -2, -2] := by
  decide

end PrimeNumbers
