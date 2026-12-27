/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.Final

/-!
# The machine and Lehmer's conjecture on `τ`

`τ(n)` is the `n`-th coefficient of the `q`-expansion of the discriminant `Δ`. Lehmer's conjecture says that
`τ(n) ≠ 0` for every `n ≥ 1`.

`m133_halts_iff`: the machine `m133` halts on the blank tape if and only if Lehmer's conjecture is false.
-/
namespace ConjectureMachines.LehmerTau

/-- Lehmer's conjecture: Ramanujan's `τ` has no zero. -/
def LehmerConjecture : Prop := ∀ n, 1 ≤ n → tau n ≠ 0

/-- **The machine halts on the blank tape if and only if Lehmer's conjecture on `τ` is false.** -/
theorem m133_halts_iff : ConjectureMachines.Halts m133 ↔ ¬ LehmerConjecture := by
  rw [halts133_iff, LehmerConjecture]
  have h := exists_tau_eq_zero_iff
  constructor
  · rintro ⟨n, hn, h0⟩ hL
    obtain ⟨n', hn', h0'⟩ := h.mpr ⟨n, hn, h0⟩
    exact hL n' hn' h0'
  · intro hL
    push_neg at hL
    obtain ⟨n, hn, h0⟩ := hL
    obtain ⟨n', hn', h0'⟩ := h.mp ⟨n, hn, h0⟩
    exact ⟨n', hn', h0'⟩

/-- info: 'ConjectureMachines.LehmerTau.m133_halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m133_halts_iff

end ConjectureMachines.LehmerTau
