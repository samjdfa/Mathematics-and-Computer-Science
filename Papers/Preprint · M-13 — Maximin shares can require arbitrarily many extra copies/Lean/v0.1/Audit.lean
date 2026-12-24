import MMS
namespace MMS
-- Explicit dependency audit. No user-defined axioms or admitted proofs.
#print axioms mms_from_average
#print axioms sameBag_sound
#print axioms crossing_count
#print axioms toy_tree_conflict
#print axioms exact_label_forms
#print axioms necessary_budget
#print axioms budget_elimination
#print axioms final_constant
#print axioms ordinal_budget
#print axioms checkForm_sound
#print axioms dual_obstruction
#print axioms Nine.mms1
#print axioms Nine.mms2
#print axioms Nine.fair
#print axioms Nine.copies
#print axioms FiftyEight.mms1
#print axioms FiftyEight.mms2
#print axioms FiftyEight.fair
#print axioms FiftyEight.copies
#print axioms FiftyEightDual.weight1_total
#print axioms FiftyEightDual.weight2_total
#print axioms FiftyEightDual.check_1_2_z1
#print axioms FiftyEightDual.check_2_1_z2

example (d : ℕ) (hd : 1 ≤ d) : Nonempty (Trees.Pair d) := Trees.competing_trees d hd
example : MainTheoremTarget := MMS.main

#print MainTheoremTarget
#print axioms Trees.competing_trees
#print axioms realization
#print axioms MMS.main
#check Paper.theorem_one
#print axioms Paper.theorem_one
example : FiftyEightLowerTarget := Finite.minimum
#print axioms Finite.minimum
end MMS
