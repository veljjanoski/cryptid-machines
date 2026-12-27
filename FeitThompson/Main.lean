/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.Final
import FeitThompson.Loop

/-!
# The main theorem

The machine `m73` (73 states, 2 symbols) halts on the blank tape if and only if the Feit–Thompson
conjecture is false.

The conjecture (W. Feit and J. G. Thompson, 1962): there are no distinct primes `p` and `q` such that
`(p ^ q - 1) / (p - 1)` divides `(q ^ p - 1) / (q - 1)`.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The Feit–Thompson conjecture. -/
def FeitThompsonConjecture : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ¬ (p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1)

/-- The sum `1 + b + … + b ^ (n - 1)` is the quotient `(b ^ n - 1) / (b - 1)`. -/
theorem gsum_eq_div (b n : ℕ) (hb : 2 ≤ b) : gsum b n = (b ^ n - 1) / (b - 1) :=
  Nat.geomSum_eq hb n

theorem counter_iff_not : Counter ↔ ¬ FeitThompsonConjecture := by
  unfold Counter FeitThompsonConjecture
  constructor
  · rintro ⟨p, q, hp, hq, hne, hd⟩ hall
    rw [gsum_eq_div p q hp.two_le, gsum_eq_div q p hq.two_le] at hd
    exact hall p q hp hq hne hd
  · intro h
    by_contra hc
    apply h
    intro p q hp hq hne hd
    apply hc
    refine ⟨p, q, hp, hq, hne, ?_⟩
    rw [gsum_eq_div p q hp.two_le, gsum_eq_div q p hq.two_le]
    exact hd

/-- **Main theorem.** The machine `m73` halts on the blank tape if and only if the Feit–Thompson
conjecture is false: there are distinct primes `p`, `q` such that `(p ^ q - 1) / (p - 1)` divides
`(q ^ p - 1) / (q - 1)`. -/
theorem m73_halts_iff : ConjectureMachines.Halts m73 ↔ ¬ FeitThompsonConjecture := by
  rw [halts73_iff_counter loop, counter_iff_not]

/-- info: 'ConjectureMachines.FeitThompson.m73_halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m73_halts_iff

end ConjectureMachines.FeitThompson
