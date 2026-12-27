/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Functions given by a q-series

`HasQ F c` says that `F τ = ∑ c m * q ^ m` at every point of the upper half plane (`q = exp (2 π i τ)`).
The class is closed under sums, products and the normalised derivative `D = (2 π i)⁻¹ d/dτ`.
-/

open UpperHalfPlane hiding I
open Real Complex Filter Topology
open scoped ModularForm
open Derivative

namespace ConjectureMachines.LehmerTau

local notation "𝕢" => Function.Periodic.qParam

/-- `F` is the sum of the q-series with coefficients `c` at every point. -/
def HasQ (F : ℍ → ℂ) (c : ℕ → ℂ) : Prop := ∀ τ : ℍ, HasSum (fun m : ℕ ↦ c m * 𝕢 1 τ ^ m) (F τ)

theorem hasDerivAt_qParam_one (w : ℂ) : HasDerivAt (𝕢 1) (2 * π * I * 𝕢 1 w) w := by
  have h := ((hasDerivAt_id' w).const_mul (2 * π * I)).cexp
  have e : 𝕢 1 = fun x : ℂ ↦ cexp (2 * π * I * x) := by
    funext x
    simp [Function.Periodic.qParam]
  rw [e]
  convert h using 1
  ring

/-- Termwise derivative of a q-series. -/
theorem HasQ.normDeriv {F : ℍ → ℂ} {c : ℕ → ℂ} (hF : HasQ F c) : HasQ (D F) (fun m ↦ m * c m) := by
  intro τ
  have hy0 : 0 < τ.im := τ.im_pos
  set y := τ.im with hy
  let τ₁ : ℍ := ⟨(y / 4 : ℝ) * I, by simpa using by positivity⟩
  have hq1 : ‖𝕢 1 (τ₁ : ℂ)‖ = Real.exp (-(π * y / 2)) := by
    rw [Function.Periodic.norm_qParam]
    congr 1
    simp [τ₁]
    ring
  obtain ⟨C, hC⟩ := ((hF τ₁).summable.tendsto_atTop_zero.norm).bddAbove_range
  have hC' : ∀ m, ‖c m‖ * Real.exp (-(π * y / 2)) ^ m ≤ C := fun m ↦ by
    have := hC (Set.mem_range_self m)
    simpa [norm_mul, norm_pow, hq1] using this
  set ρ := Real.exp (-(π * y / 2)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := by
    have h0 : -(π * y / 2) < 0 := by
      have : 0 < π * y / 2 := by positivity
      linarith
    simpa [hρ] using Real.exp_lt_exp.mpr h0
  let U : Set ℂ := {w | y / 2 < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτU : (τ : ℂ) ∈ U := by
    show y / 2 < (τ : ℂ).im
    rw [UpperHalfPlane.coe_im]; linarith
  let f : ℕ → ℂ → ℂ := fun m w ↦ c m * 𝕢 1 w ^ m
  have hfd : ∀ m w, HasDerivAt (f m) (c m * (m * 𝕢 1 w ^ (m - 1) * (2 * π * I * 𝕢 1 w))) w :=
    fun m w ↦ ((hasDerivAt_qParam_one w).pow m).const_mul (c m)
  have hu : Summable fun m : ℕ ↦ C * ρ ^ m := (summable_geometric_of_lt_one hρ0.le hρ1).mul_left C
  have hle : ∀ (m : ℕ) (w : ℂ), w ∈ U → ‖f m w‖ ≤ C * ρ ^ m := by
    intro m w hw
    have hw' : y / 2 < w.im := hw
    have hqw : ‖𝕢 1 w‖ ≤ ρ * ρ := by
      rw [Function.Periodic.norm_qParam, hρ, ← Real.exp_add, Real.exp_le_exp]
      have : π * (y / 2) < π * w.im := by gcongr
      simp only [div_one]
      nlinarith [Real.pi_pos]
    calc ‖f m w‖ = ‖c m‖ * ‖𝕢 1 w‖ ^ m := by simp [f, norm_pow]
      _ ≤ ‖c m‖ * (ρ * ρ) ^ m := by gcongr
      _ = (‖c m‖ * ρ ^ m) * ρ ^ m := by rw [mul_pow]; ring
      _ ≤ C * ρ ^ m := by gcongr; exact hC' m
  have hsum := hasSum_deriv_of_summable_norm hu (fun m ↦ fun w _ ↦ (hfd m w).differentiableAt.differentiableWithinAt)
    hU hle hτU
  have heq : (F ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] fun w ↦ ∑' m, f m w := by
    filter_upwards [hU.mem_nhds hτU] with w hw
    have hw0 : 0 < w.im := lt_trans (by positivity) (show y / 2 < w.im from hw)
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw0]
    exact (hF ⟨w, hw0⟩).tsum_eq.symm
  have hD : D F τ = (2 * π * I)⁻¹ * deriv (fun w ↦ ∑' m, f m w) (τ : ℂ) := by
    simp only [normalizedDerivOfComplex]
    rw [heq.deriv_eq]
  rw [hD]
  have h2 := hsum.mul_left ((2 * π * I)⁻¹)
  convert h2 using 2 with m
  rw [(hfd m (τ : ℂ)).deriv]
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rcases m with _ | k
  · simp
  · field_simp
    simp [pow_succ]
    ring

/-- A q-series that converges on the whole upper half plane converges absolutely there. -/
theorem HasQ.summable_norm {F : ℍ → ℂ} {c : ℕ → ℂ} (hF : HasQ F c) (τ : ℍ) :
    Summable fun m : ℕ ↦ ‖c m * 𝕢 1 τ ^ m‖ := by
  have hy0 : 0 < τ.im := τ.im_pos
  set y := τ.im with hy
  let τ₁ : ℍ := ⟨(y / 2 : ℝ) * I, by simpa using by positivity⟩
  have hq1 : ‖𝕢 1 (τ₁ : ℂ)‖ = Real.exp (-(π * y)) := by
    rw [Function.Periodic.norm_qParam]
    congr 1
    simp [τ₁]
    ring
  obtain ⟨C, hC⟩ := ((hF τ₁).summable.tendsto_atTop_zero.norm).bddAbove_range
  set ρ := Real.exp (-(π * y)) with hρ
  have hC' : ∀ m, ‖c m‖ * ρ ^ m ≤ C := fun m ↦ by
    have := hC (Set.mem_range_self m)
    simpa [norm_mul, norm_pow, hq1] using this
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := by
    have h0 : -(π * y) < 0 := by
      have : 0 < π * y := by positivity
      linarith
    simpa [hρ] using Real.exp_lt_exp.mpr h0
  have hqτ : ‖𝕢 1 (τ : ℂ)‖ = ρ * ρ := by
    rw [Function.Periodic.norm_qParam, hρ, ← Real.exp_add]
    congr 1
    simp only [UpperHalfPlane.coe_im, div_one]
    ring
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left C)
  calc ‖c m * 𝕢 1 (τ : ℂ) ^ m‖ = ‖c m‖ * (ρ * ρ) ^ m := by rw [norm_mul, norm_pow, hqτ]
    _ = (‖c m‖ * ρ ^ m) * ρ ^ m := by rw [mul_pow]; ring
    _ ≤ C * ρ ^ m := by gcongr; exact hC' m

theorem HasQ.add {F G : ℍ → ℂ} {a b : ℕ → ℂ} (hF : HasQ F a) (hG : HasQ G b) :
    HasQ (F + G) (fun n ↦ a n + b n) := fun τ ↦ by
  simpa [add_mul] using (hF τ).add (hG τ)

theorem HasQ.sub {F G : ℍ → ℂ} {a b : ℕ → ℂ} (hF : HasQ F a) (hG : HasQ G b) :
    HasQ (F - G) (fun n ↦ a n - b n) := fun τ ↦ by
  simpa [sub_mul] using (hF τ).sub (hG τ)

theorem HasQ.smul {F : ℍ → ℂ} {a : ℕ → ℂ} (hF : HasQ F a) (k : ℂ) :
    HasQ (k • F) (fun n ↦ k * a n) := fun τ ↦ by
  simpa [mul_assoc] using (hF τ).mul_left k

/-- The product of two q-series is the Cauchy product. -/
theorem HasQ.mul {F G : ℍ → ℂ} {a b : ℕ → ℂ} (hF : HasQ F a) (hG : HasQ G b) :
    HasQ (F * G) (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2) := by
  intro τ
  have h1 := hF.summable_norm τ
  have h2 := hG.summable_norm τ
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2
  rw [(hF τ).tsum_eq, (hG τ).tsum_eq] at ht
  have h3 := hs.hasSum
  rw [← ht] at h3
  convert h3 using 2 with n
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

theorem HasQ.congr {F : ℍ → ℂ} {a b : ℕ → ℂ} (hF : HasQ F a) (h : ∀ n, a n = b n) : HasQ F b := by
  have : a = b := funext h
  rwa [← this]

open scoped ArithmeticFunction.sigma

/-- `E₂ = 1 - 24 ∑ σ(n) qⁿ`. -/
theorem hasQ_E2 : HasQ EisensteinSeries.E2 (fun m ↦ if m = 0 then 1 else -24 * (σ 1 m : ℂ)) :=
  fun z ↦ by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one, smul_eq_mul] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := z)

/-- `1 - E₂ = 24 ∑ σ(n) qⁿ`. -/
theorem hasQ_one_sub_E2 : HasQ (1 - EisensteinSeries.E2) (fun m ↦ 24 * (σ 1 m : ℂ)) := by
  intro z
  have h := (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).sub (hasQ_E2 z)
  convert h using 2 with m
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm]

end ConjectureMachines.LehmerTau
