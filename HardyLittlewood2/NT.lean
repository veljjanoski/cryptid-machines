/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Mathlib.NumberTheory.PrimeCounting

/-!
# The second Hardy-Littlewood conjecture as a statement about the sequence of primes

The conjecture says `π (x + y) ≤ π x + π y` for all `x, y ≥ 2`. With `p 0 = 2, p 1 = 3, …` the primes
in order (`Nat.nth Nat.Prime`), it fails exactly when `p (a + b) + 1 < p a + p b` for some `a, b ≥ 1`.
This is the form the machine tests.
-/
namespace ConjectureMachines.HardyLittlewood2

open Nat

/-- The `k`-th prime, counted from `p 0 = 2`. -/
noncomputable abbrev p (k : ℕ) : ℕ := nth Nat.Prime k

/-- The form the machine tests: two indices `a, b ≥ 1` with `p (a + b) + 1 < p a + p b`. -/
def Crit : Prop := ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ p (a + b) + 1 < p a + p b

/-- A counterexample to the second Hardy-Littlewood conjecture. -/
def Violation : Prop := ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ primeCounting x + primeCounting y < primeCounting (x + y)

theorem p_lt_iff (k n : ℕ) : p k < n ↔ k < count Nat.Prime n :=
  (lt_nth_iff_count_lt infinite_setOfPred_prime).symm

theorem count_p (k : ℕ) : count Nat.Prime (p k) = k := count_nth_of_infinite infinite_setOfPred_prime k

theorem p_strictMono : StrictMono p := nth_strictMono infinite_setOfPred_prime

theorem two_lt_p {a : ℕ} (ha : 1 ≤ a) : 2 < p a := by
  have h : p 0 < p a := p_strictMono (by omega)
  have h0 : p 0 = 2 := nth_prime_zero_eq_two
  omega

theorem crit_imp_violation (h : Crit) : Violation := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have h2 := two_lt_p ha
  have hlt : p a < p (a + b) := p_strictMono (by omega)
  refine ⟨p (a + b) - p a + 1, p a - 1, by omega, by omega, ?_⟩
  have hsum : p (a + b) - p a + 1 + (p a - 1) = p (a + b) := by omega
  rw [hsum]
  unfold primeCounting primeCounting'
  have h1 : count Nat.Prime (p a - 1 + 1) = a := by
    rw [show p a - 1 + 1 = p a by omega, count_p]
  have h3 : count Nat.Prime (p (a + b) - p a + 1 + 1) ≤ b := by
    calc count Nat.Prime (p (a + b) - p a + 1 + 1) ≤ count Nat.Prime (p b) := count_monotone _ (by omega)
      _ = b := count_p b
  have h4 : a + b < count Nat.Prime (p (a + b) + 1) := (p_lt_iff _ _).1 (by omega)
  omega

theorem violation_imp_crit (h : Violation) : Crit := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  unfold primeCounting primeCounting' at hxy
  have hprime2 : Nat.Prime 2 := prime_two
  have hb : 1 ≤ count Nat.Prime (x + 1) := by
    have : count Nat.Prime 3 ≤ count Nat.Prime (x + 1) := count_monotone _ (by omega)
    have h3 : 1 ≤ count Nat.Prime 3 := by
      have : 0 < count Nat.Prime 3 := (p_lt_iff 0 3).1 (by rw [show p 0 = 2 from nth_prime_zero_eq_two]; omega)
      omega
    omega
  have ha : 1 ≤ count Nat.Prime (y + 1) := by
    have : count Nat.Prime 3 ≤ count Nat.Prime (y + 1) := count_monotone _ (by omega)
    have h3 : 1 ≤ count Nat.Prime 3 := by
      have : 0 < count Nat.Prime 3 := (p_lt_iff 0 3).1 (by rw [show p 0 = 2 from nth_prime_zero_eq_two]; omega)
      omega
    omega
  refine ⟨count Nat.Prime (y + 1), count Nat.Prime (x + 1), ha, hb, ?_⟩
  have h1 : ¬ p (count Nat.Prime (x + 1)) < x + 1 := fun hlt => by
    have := (p_lt_iff _ _).1 hlt
    omega
  have h2 : ¬ p (count Nat.Prime (y + 1)) < y + 1 := fun hlt => by
    have := (p_lt_iff _ _).1 hlt
    omega
  have h3 : p (count Nat.Prime (y + 1) + count Nat.Prime (x + 1)) < x + y + 1 := (p_lt_iff _ _).2 (by omega)
  omega

/-- The second Hardy-Littlewood conjecture fails exactly when the machine's criterion holds. -/
theorem crit_iff_violation : Crit ↔ Violation := ⟨crit_imp_violation, violation_imp_crit⟩

end ConjectureMachines.HardyLittlewood2
