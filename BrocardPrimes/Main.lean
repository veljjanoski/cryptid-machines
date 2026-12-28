/-
Copyright (c) 2026 Daniel Veljjanoski. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Daniel Veljjanoski
-/
import BrocardPrimes.Abstract
import BrocardPrimes.Start

/-!
# The 27-state machine halts exactly if Brocard's conjecture is false

`m27_halts_iff : Halts m27 ↔ ¬ BrocardConjecture`, where `BrocardConjecture` (`NT.lean`) says that for
every `n ≥ 1` at least four primes lie strictly between the squares of the `n`-th and the `(n + 1)`-th
prime (`Nat.nth Nat.Prime 0 = 2`).
-/

namespace ConjectureMachines.BrocardPrimes

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The machine's work, number by number, from `13` on (`Abstract.lean`). The last argument of `entry`
is the number of junk cells. -/
def counts : Counts m27 ℕ where
  entry := entry
  m₀ := 13
  g₀ := 0
  lo := by norm_num
  hi := by
    have h1 : P 1 < P 2 := P_lt_succ 1
    rw [P_one] at h1
    have h2 : 4 * 4 ≤ P 2 * P 2 := Nat.mul_le_mul h1 h1
    omega
  start := start_run
  prime := fun m k g hm hp => by
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 2 := ⟨m - 2, by omega⟩
    exact ⟨g, num_prime b k g hp (by omega)⟩
  other := fun m k g hm hnp hns => by
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 2 := ⟨m - 2, by omega⟩
    exact ⟨g, num_other b k g hnp hns⟩
  square := fun m k g hm hs hk => by
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 2 := ⟨m - 2, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
    exact ⟨k' + g, num_square_pass b k' g (by omega) hs⟩
  halt := fun m k g hm hs hk => by
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 2 := ⟨m - 2, by omega⟩
    exact num_square_halt b k g hk (by omega) hs

/-- **Main theorem.** The 27-state machine halts on the blank tape if and only if Brocard's conjecture
is false. -/
theorem m27_halts_iff : ConjectureMachines.Halts m27 ↔ ¬ BrocardConjecture :=
  counts.halts_iff

/-- The same with the conjecture written out for two consecutive primes: the machine halts if and only
if there are consecutive primes `3 ≤ p < q` with fewer than four primes strictly between `p ^ 2` and
`q ^ 2`. -/
theorem m27_halts_iff_consecutive : ConjectureMachines.Halts m27 ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ (∀ r, p < r → r < q → ¬ r.Prime) ∧
      ((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card < 4 := by
  rw [m27_halts_iff, brocard_iff_consecutive]
  unfold BrocardConsecutive
  push Not
  rfl

/-- info: 'ConjectureMachines.BrocardPrimes.m27_halts_iff_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m27_halts_iff_consecutive

/-- info: 'ConjectureMachines.BrocardPrimes.m27_halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m27_halts_iff

end ConjectureMachines.BrocardPrimes
