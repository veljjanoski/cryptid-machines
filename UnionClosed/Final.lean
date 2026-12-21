/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.Transfer

/-!
# The theorem

The 249-state, 2-symbol machine `m249` halts on the blank tape if and only if the union-closed sets conjecture is false.
-/
namespace ConjectureMachines.UC

theorem exists_cex_iff_not_conj : (∃ F, Counterexample F) ↔ ¬ UnionClosedConjecture := by
  constructor
  · intro hF hU
    exact (conj_iff.1 hU) hF
  · intro hU
    by_contra h
    exact hU (conj_iff.2 h)

/-- **Main theorem.** `m249` halts on the blank tape if and only if Frankl's union-closed sets conjecture is false. -/
theorem m249_halts_iff : ConjectureMachines.Halts m249 ↔ ¬ UnionClosedConjecture :=
  halts249_iff.trans (pass_iff.trans exists_cex_iff_not_conj)

/-- info: 'ConjectureMachines.UC.m249_halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m249_halts_iff

end ConjectureMachines.UC
