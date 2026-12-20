import Cubes114.Final2

namespace Cubes114
open ConjectureMachines

/-- The 512-state machine `M` (plus its halt state) halts exactly when `x³ + y³ + z³ = 114` has an integer solution. -/
theorem halts_iff : Halts M ↔ ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = 114 := by
  rw [three_cubes_iff]
  constructor
  · intro h
    by_contra hno
    exact not_halts_of_no_sol hno h
  · exact halts_of_sol

#print axioms halts_iff

end Cubes114
