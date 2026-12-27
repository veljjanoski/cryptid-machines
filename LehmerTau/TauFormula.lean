/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.Ramanujan
import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# A formula for Ramanujan's tau function with divisor sums only

`τ(n)` is the `n`-th q-expansion coefficient of the modular discriminant `Δ` (Mathlib's
`ModularForm.discriminant`). This file proves, for every `n`,

`τ(n) = n⁴ (36 U₀(n) + (4n - 3) σ(n)) - 840 U₂(n)`,

where `U₀(n) = ∑_{i + j = n} σ(i) σ(j)` and `U₂(n) = ∑_{i + j = n} i² σ(i) j² σ(j)` (`σ(0) = 0`).
-/

open UpperHalfPlane hiding I
open Real Complex
open scoped ModularForm ArithmeticFunction.sigma
open Derivative ModularForm

namespace ConjectureMachines.LehmerTau

/-- Iterated derivative of a q-series. -/
theorem HasQ.iter {F : ℍ → ℂ} {c : ℕ → ℂ} (hF : HasQ F c) (k : ℕ) :
    HasQ (D^[k] F) (fun m ↦ (m : ℂ) ^ k * c m) := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.normDeriv.congr fun n ↦ by ring

/-- The coefficients of `T = 1 - E₂`. -/
noncomputable def tq (n : ℕ) : ℂ := 24 * (σ 1 n : ℂ)

theorem hasQ_T : HasQ T tq := hasQ_one_sub_E2

/-- `U₀(n) = ∑_{i + j = n} σ(i) σ(j)`. -/
def U0 (n : ℕ) : ℕ := ∑ ij ∈ Finset.antidiagonal n, σ 1 ij.1 * σ 1 ij.2

/-- `U₂(n) = ∑_{i + j = n} i² σ(i) j² σ(j)`. -/
def U2 (n : ℕ) : ℕ := ∑ ij ∈ Finset.antidiagonal n, (ij.1 ^ 2 * σ 1 ij.1) * (ij.2 ^ 2 * σ 1 ij.2)

/-- The formula for `τ(n)`, as an integer. -/
def tauZ (n : ℕ) : ℤ := (n : ℤ) ^ 4 * (36 * U0 n + (4 * n - 3) * σ 1 n) - 840 * U2 n

theorem hasQ_discriminant : HasQ (discriminant : ℍ → ℂ) (fun n ↦ (tauZ n : ℂ)) := by
  have h1 := ((hasQ_T.mul hasQ_T).iter 4).smul 9
  have h2 := (hasQ_T.iter 5).smul 24
  have h3 := (hasQ_T.iter 4).smul 18
  have h4 := ((hasQ_T.iter 2).mul (hasQ_T.iter 2)).smul 210
  have h := (((h1.add h2).sub h3).sub h4).smul (1 / 144)
  rw [← discriminant_identity, smul_smul] at h
  have e : ((1 / 144 : ℂ) * 144) • (discriminant : ℍ → ℂ) = discriminant := by norm_num
  rw [e] at h
  refine h.congr fun n ↦ ?_
  have e1 : ∑ ij ∈ Finset.antidiagonal n, tq ij.1 * tq ij.2 = 576 * (U0 n : ℂ) := by
    simp only [U0, tq]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  have e2 : ∑ ij ∈ Finset.antidiagonal n, ((ij.1 : ℂ) ^ 2 * tq ij.1) * ((ij.2 : ℂ) ^ 2 * tq ij.2)
      = 576 * (U2 n : ℂ) := by
    simp only [U2, tq]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  simp only [e1, e2]
  simp only [tq, tauZ]
  push_cast
  ring

/-- Ramanujan's tau function: the q-expansion coefficients of the modular discriminant. -/
noncomputable def tau (n : ℕ) : ℂ := (qExpansion 1 (discriminant : ℍ → ℂ)).coeff n

/-- **The formula for `τ(n)`.** -/
theorem tau_eq (n : ℕ) : tau n = (tauZ n : ℂ) := by
  have h : ∀ τ : ℍ, HasSum (fun m ↦ (tauZ m : ℂ) • Function.Periodic.qParam (1 : ℝ) τ ^ m)
      (CuspForm.discriminant τ) := fun τ ↦ by
    have h0 := hasQ_discriminant τ
    simp only [smul_eq_mul]
    exact h0
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL h n).symm

theorem tau_eq_zero_iff (n : ℕ) : tau n = 0 ↔ tauZ n = 0 := by
  rw [tau_eq]
  exact_mod_cast Iff.rfl

theorem tauZ_one : tauZ 1 = 1 := by decide +kernel
theorem tauZ_two : tauZ 2 = -24 := by decide +kernel
theorem tauZ_three : tauZ 3 = 252 := by decide +kernel

/-- Lehmer's question for `n ≥ 1` is the same as for `n ≥ 4`. -/
theorem exists_tau_eq_zero_iff : (∃ n ≥ 1, tau n = 0) ↔ ∃ n ≥ 4, tauZ n = 0 := by
  constructor
  · rintro ⟨n, hn, h⟩
    rw [tau_eq_zero_iff] at h
    refine ⟨n, ?_, h⟩
    by_contra hlt
    have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [tauZ_one] at h; exact absurd h (by decide)
    · rw [tauZ_two] at h; exact absurd h (by decide)
    · rw [tauZ_three] at h; exact absurd h (by decide)
  · rintro ⟨n, hn, h⟩
    exact ⟨n, by omega, (tau_eq_zero_iff n).mpr h⟩

end ConjectureMachines.LehmerTau
