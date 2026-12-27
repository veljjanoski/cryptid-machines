/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.Round
import LehmerTau.TauFormula

/-!
# The piles and the formula for `τ`

The sums of the two passes are the convolution sums `U₂(n)` and `U₀(n)`, and the boundary term carries `σ(n)`.
With `X = 1^23 H 1^(4 n - 4)` the two piles end together exactly if `τ(n) = 0`:
`(P2 - 1) - 2 (P1 - 1) = 6 τ(n)`.
-/
namespace ConjectureMachines.LehmerTau

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

/-- A convolution sum without its two end terms. -/
theorem conv_sum (F G : ℕ → ℕ) (hF : F 0 = 0) (hG : G 0 = 0) (j : ℕ) :
    ∑ ij ∈ Finset.antidiagonal (j + 2), F ij.1 * G ij.2
      = F 1 * G (j + 1) + ∑ i ∈ Finset.range j, F (i + 2) * G (j - i) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ]
  have e1 : j + 2 - (j + 1 + 1) = 0 := by omega
  have e2 : j + 2 - (0 + 1) = j + 1 := by omega
  simp only [hF, e1, hG, e2, mul_zero, zero_mul, add_zero, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e3 : j + 2 - (i + 1 + 1) = j - i := by omega
  rw [e3]

theorem dS (k : ℕ) : divSum (k + 1) k = σ 1 (k + 1) := divSum_sigma (k + 1) (by omega)

theorem sumN_eq : ∀ j m, sumN m j = ∑ i ∈ Finset.range j, σ 1 (m + 2 + i) * σ 1 (j - i) := by
  intro j
  induction j with
  | zero => intro m; rfl
  | succ j ih =>
    intro m
    rw [sumN, ih (m + 1), Finset.sum_range_succ', dS (m + 1), dS j]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : m + 1 + 2 + i = m + 2 + (i + 1) := by omega
    have e2 : j - i = j + 1 - (i + 1) := by omega
    rw [e1, e2]

theorem sumP_eq : ∀ j m, sumP m j
    = ∑ i ∈ Finset.range j, ((m + 2 + i) ^ 2 * σ 1 (m + 2 + i)) * ((j - i) ^ 2 * σ 1 (j - i)) := by
  intro j
  induction j with
  | zero => intro m; rfl
  | succ j ih =>
    intro m
    rw [sumP, ih (m + 1), Finset.sum_range_succ', dS (m + 1), dS j]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : m + 1 + 2 + i = m + 2 + (i + 1) := by omega
      have e2 : j - i = j + 1 - (i + 1) := by omega
      rw [e1, e2]
    · simp only [Nat.add_zero, Nat.sub_zero]
      ring

/-- The sum of pass N is `U₀(n)`. -/
theorem totN_eq (j : ℕ) : totN j = U0 (j + 2) := by
  rw [U0, conv_sum (fun k => σ 1 k) (fun k => σ 1 k) (by simp) (by simp), totN, sumN_eq, dS j]
  simp only [sigma_one_apply, Nat.divisors_one, Finset.sum_singleton, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : 0 + 2 + i = i + 2 := by omega
  rw [e]

/-- The sum of pass P is `U₂(n)`. -/
theorem totP_eq (j : ℕ) : totP j = U2 (j + 2) := by
  rw [U2, conv_sum (fun k => k ^ 2 * σ 1 k) (fun k => k ^ 2 * σ 1 k) (by simp) (by simp), totP, sumP_eq, dS j]
  simp only [sigma_one_apply, Nat.divisors_one, Finset.sum_singleton, one_pow, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : 0 + 2 + i = i + 2 := by omega
  rw [e]

/-- **The two piles and `τ`.** For `n = j + 2` and `X = 1^23 H 1^(4 n - 4)` (that is `y = 4 j + 1`):
`(P2 - 1) - 2 (P1 - 1) = 6 τ(n)`. -/
theorem piles_tau (j : ℕ) :
    ((P2 (4 * j + 1) j - 1 : ℕ) : ℤ) - 2 * ((P1 j - 1 : ℕ) : ℤ) = 6 * tauZ (j + 2) := by
  have h1 : P1 j - 1 = 2520 * U2 (j + 2) := by rw [P1, totP_eq]; omega
  have h2 : P2 (4 * j + 1) j - 1
      = 6 * (4 * j + 1 + 4) * (j + 2) ^ 4 * σ 1 (j + 2) + 216 * (j + 2) ^ 4 * U0 (j + 2) := by
    rw [P2, totN_eq, show divSum (j + 2) (j + 1) = σ 1 (j + 2) from dS (j + 1)]
    omega
  rw [h1, h2, tauZ]
  push_cast
  ring

/-- The halting test of the round is the test `τ(n) = 0`. -/
theorem halt_iff_tau (j : ℕ) : 2 * (P1 j - 1) = P2 (4 * j + 1) j - 1 ↔ tauZ (j + 2) = 0 := by
  have h := piles_tau j
  constructor
  · intro he
    have : ((P2 (4 * j + 1) j - 1 : ℕ) : ℤ) = 2 * ((P1 j - 1 : ℕ) : ℤ) := by
      rw [← he]
      push_cast
      ring
    omega
  · intro ht
    rw [ht] at h
    have : ((P2 (4 * j + 1) j - 1 : ℕ) : ℤ) = ((2 * (P1 j - 1) : ℕ) : ℤ) := by
      push_cast
      omega
    exact_mod_cast this.symm

end ConjectureMachines.LehmerTau
