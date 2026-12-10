module

public import LeanSphincsFv

/-!
# The axioms of the main theorems

The build fails if a main theorem rests on anything but Lean's three standard axioms.
-/

/--
info: 'LeanSphincsFv.answers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanSphincsFv.answers

/--
info: 'LeanSphincsFv.answers_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanSphincsFv.answers_of_accepted

/--
info: 'LeanSphincsFv.keccak256_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanSphincsFv.keccak256_eq
