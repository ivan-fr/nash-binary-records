import NashBinary.Game
import NashBinary.Record43
import NashBinary.UpperBound

/-!
# Sharp Bounds on Mixed Nash Equilibria in Generic Binary-Action Games (`43 <= mu(4; 2,2,2,2) <= 45`)

Root module re-exporting all formal results:
- `NashBinary.G43_has_43_regular_nash_equilibria`: Explicit `C_4 × Z_2` integer `2 x 2 x 2 x 2`
  game `G43` with `43` pairwise distinct strictly regular mixed Nash equilibria and exact
  Shapley index sum `+1` (improving Hertling & Vujic, *Int. J. Game Theory* Sept 2026 = `37`).
- `NashBinary.C4xZ2_interior_obstruction`: Exact algebraic proof of the `n4 <= 7` obstruction
  inside the 4-parameter `C_4 × Z_2` symmetry slice.
- `NashBinary.det_jac_eq_neg_deriv_q` and `NashBinary.opposite_index_lemma`: Exact polynomial
  derivative identity `det J(x,y,z) = -q'(x)` and opposite-index theorem for `2 x 2 x 2` games.
- `NashBinary.cube3_universal_bounds`: Kernel-verified (`decide`) 4096-sign-pattern certificate
  proving `mu(3; 2,2,2) <= 9` and the universal 3-cube face-weight bounds.
- `NashBinary.upper_bound_m4_45`: Universal upper bound `mu(4; 2,2,2,2) <= 45` (improving
  Vidunas 2017 = `65` by `20`).
- `NashBinary.upper_bound_general_m`: Closed-form universal improvement over Vidunas `V(m)`
  for all `m >= 5`.
-/

#print axioms NashBinary.G43_has_43_regular_nash_equilibria
#print axioms NashBinary.C4xZ2_interior_obstruction
#print axioms NashBinary.det_jac_eq_neg_deriv_q
#print axioms NashBinary.opposite_index_lemma
#print axioms NashBinary.signBit_signPattern3
#print axioms NashBinary.face2_mix_index_iff_signs
#print axioms NashBinary.face2_negJacDet_sign
#print axioms NashBinary.cube3_universal_bounds
#print axioms NashBinary.upper_bound_m4_45
#print axioms NashBinary.upper_bound_general_m
