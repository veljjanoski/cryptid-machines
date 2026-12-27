/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# The Feit–Thompson conjecture, the number theory

`gsum b n = 1 + b + … + b ^ (n - 1)`. The conjecture says that for distinct primes `p`, `q` the number
`gsum p q` never divides `gsum q p`.

The machine only tests the pairs `3 ≤ x < y` of primes, and only whether `gsum y x ∣ gsum x y`. That this is
enough (`counter_iff`): for `x < y` the number `gsum x y` is the larger one, so it cannot divide `gsum y x`
(`gsum_lt_rep`), and for `x = 2` the number `gsum y 2 = y + 1` is even while `gsum 2 y` is odd.
-/
namespace ConjectureMachines.FeitThompson

open Finset

/-- `gsum b n = 1 + b + … + b ^ (n - 1)`. -/
def gsum (b n : ℕ) : ℕ := ∑ i ∈ range n, b ^ i

/-- A counterexample to the Feit–Thompson conjecture. -/
def Counter : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ gsum p q ∣ gsum q p

/-- What the machine looks for. -/
def Hit : Prop := ∃ x y : ℕ, 3 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ gsum y x ∣ gsum x y

theorem gsum_zero (b : ℕ) : gsum b 0 = 0 := rfl

theorem gsum_succ (b n : ℕ) : gsum b (n + 1) = gsum b n + b ^ n := sum_range_succ _ _

/-- `gsum b (n + 1) = b * gsum b n + 1` (Horner). -/
theorem gsum_succ_mul (b n : ℕ) : gsum b (n + 1) = b * gsum b n + 1 := by
  induction n with
  | zero => simp [gsum]
  | succ n ih =>
    have h2 : gsum b (n + 1) = gsum b n + b ^ n := gsum_succ b n
    rw [gsum_succ b (n + 1), pow_succ]
    conv_rhs => rw [h2]
    rw [ih]
    ring

theorem gsum_pos (b : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < gsum b n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp [gsum]
  | succ m ih => rw [gsum_succ]; have := ih (by omega); omega

/-- `(b - 1) * gsum b n + 1 = b ^ n`, written without subtraction. -/
theorem mul_gsum (c n : ℕ) : c * gsum (c + 1) n + 1 = (c + 1) ^ n := by
  induction n with
  | zero => simp [gsum]
  | succ n ih =>
    rw [gsum_succ, mul_add, pow_succ]
    nlinarith [ih]

/-- `y ^ x ≤ x ^ y` for `3 ≤ x ≤ y`. -/
theorem pow_le_pow_swap {x y : ℕ} (hx : 3 ≤ x) (hxy : x ≤ y) : y ^ x ≤ x ^ y := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have he : Real.exp 1 ≤ (x : ℝ) := by
    have h3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
    have := Real.exp_one_lt_three
    linarith
  have hxy' : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have h := Real.log_div_self_antitoneOn (a := (x : ℝ)) (b := (y : ℝ)) he (le_trans he hxy') hxy'
  have h2 : Real.log y * x ≤ Real.log x * y := by
    have := (div_le_div_iff₀ hy0 hx0).mp h
    linarith
  have h3 : Real.log ((y : ℝ) ^ x) ≤ Real.log ((x : ℝ) ^ y) := by
    rw [Real.log_pow, Real.log_pow]
    linarith
  have h4 : (y : ℝ) ^ x ≤ (x : ℝ) ^ y := (Real.log_le_log_iff (by positivity) (by positivity)).mp h3
  exact_mod_cast h4

theorem four_add_le_two_pow {b : ℕ} (hb : 2 ≤ b) : b + 4 ≤ 2 ^ (b + 1) := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

/-- For `2 ≤ x < y` the number `gsum x y` is the larger one. -/
theorem gsum_lt_rep {x y : ℕ} (hx : 2 ≤ x) (hxy : x < y) : gsum y x < gsum x y := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
  have h1 := mul_gsum a (b + 1)
  have h2 := mul_gsum b (a + 1)
  have hpos : 0 < gsum (b + 1) (a + 1) := gsum_pos _ (by omega)
  by_cases h3 : 3 ≤ a + 1
  · have hle := pow_le_pow_swap h3 (le_of_lt hxy)
    by_contra hcon
    rw [not_lt] at hcon
    have : a * gsum (a + 1) (b + 1) ≤ a * gsum (b + 1) (a + 1) := Nat.mul_le_mul_left _ hcon
    have : a * gsum (b + 1) (a + 1) < b * gsum (b + 1) (a + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    omega
  · -- `x = 2`: `gsum y 2 = y + 1 < 2 ^ y - 1 = gsum 2 y`
    obtain rfl : a = 1 := by omega
    have e1 : gsum (b + 1) 2 = b + 2 := by simp [gsum, sum_range_succ]; omega
    have e2 : gsum 2 (b + 1) + 1 = 2 ^ (b + 1) := by simpa using mul_gsum 1 (b + 1)
    have hb := four_add_le_two_pow (b := b) (by omega)
    show gsum (b + 1) 2 < gsum 2 (b + 1)
    omega

/-- `gsum 2 n` is odd for `n ≥ 1`. -/
theorem gsum_two_odd {n : ℕ} (hn : 1 ≤ n) : gsum 2 n % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp [gsum]
  | succ m ih =>
    rw [gsum_succ, pow_succ]
    have := ih (by omega)
    omega

theorem gsum_self_two (y : ℕ) : gsum y 2 = y + 1 := by
  simp [gsum, sum_range_succ]; omega

/-- The machine's search is the conjecture. -/
theorem counter_iff : Counter ↔ Hit := by
  constructor
  · rintro ⟨p, q, hp, hq, hne, hdvd⟩
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · -- `p < q`: `gsum p q` is too large to divide `gsum q p`
      exfalso
      have h1 := gsum_lt_rep hp.two_le h
      have h2 := Nat.le_of_dvd (gsum_pos _ hp.one_le) hdvd
      omega
    · -- `q < p`
      refine ⟨q, p, ?_, h, hq, hp, hdvd⟩
      by_contra h3
      have hq2 : q = 2 := by have := hq.two_le; omega
      subst hq2
      rw [gsum_self_two] at hdvd
      have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h' | h'
        · omega
        · exact h'
      have h4 := gsum_two_odd hp.one_le
      have : 2 ∣ gsum 2 p := Dvd.dvd.trans ⟨(p + 1) / 2, by omega⟩ hdvd
      omega
  · rintro ⟨x, y, _, hxy, hx, hy, hdvd⟩
    exact ⟨y, x, hy, hx, by omega, hdvd⟩

end ConjectureMachines.FeitThompson
