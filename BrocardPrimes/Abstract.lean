/-
Copyright (c) 2026 Daniel Veljjanoski. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Daniel Veljjanoski
-/
import Core12.Core
import BrocardPrimes.NT

/-!
# From the work on one number to the halting statement

`Counts M γ` lists what a machine `M` does number by number, in terms of a family of configurations
`entry m k g`: the test of `m` begins, `k` primes have been counted since the last square of a prime,
and `g : γ` is whatever else the tape holds. A prime adds one to the count, the square of a prime
halts if the count is below four and else resets it, any other number changes nothing.

`Counts.halts_iff`: such a machine halts from the blank tape exactly if Brocard's conjecture is false.
The machine-specific work is to build a `Counts`.
-/

namespace ConjectureMachines.BrocardPrimes

open StateTransition
open ConjectureMachines.Core12

variable {n : ℕ} [NeZero n]

/-- What the machine does, number by number. -/
structure Counts (M : Machine n 2) (γ : Type) where
  /-- The test of `m` begins; `k` primes counted since the last square of a prime. -/
  entry : ℕ → ℕ → γ → Cfg n 2
  /-- The first number whose test begins with the true count: it lies between `9` and the square of the
  third prime. -/
  m₀ : ℕ
  /-- The tape state at that moment. -/
  g₀ : γ
  lo : 10 ≤ m₀
  hi : m₀ ≤ P 2 * P 2
  start : Run M init (entry m₀ (cnt 9 m₀) g₀)
  prime : ∀ m k g, 10 ≤ m → m.Prime → ∃ g', Run1 M (entry m k g) (entry (m + 1) (k + 1) g')
  other : ∀ m k g, 10 ≤ m → ¬ m.Prime → (¬ ∃ p : ℕ, p.Prime ∧ m = p * p) →
    ∃ g', Run1 M (entry m k g) (entry (m + 1) k g')
  square : ∀ m k g, 10 ≤ m → (∃ p : ℕ, p.Prime ∧ m = p * p) → 4 ≤ k →
    ∃ g', Run1 M (entry m k g) (entry (m + 1) 0 g')
  halt : ∀ m k g, 10 ≤ m → (∃ p : ℕ, p.Prime ∧ m = p * p) → k < 4 →
    ∃ c, Run M (entry m k g) c ∧ step M c = none

namespace Counts

variable {M : Machine n 2} {γ : Type} (C : Counts M γ)

/-- The square of the `(w + 1)`-th prime. -/
noncomputable def sq (w : ℕ) : ℕ := P (w + 1) * P (w + 1)

theorem nine_le_sq (w : ℕ) : 9 ≤ sq w := by
  have h := three_le_P (n := w + 1) (by omega)
  have h2 : 3 * 3 ≤ P (w + 1) * P (w + 1) := Nat.mul_le_mul h h
  unfold sq
  omega

theorem sq_lt_sq (w : ℕ) : sq w < sq (w + 1) :=
  Nat.mul_self_lt_mul_self (P_lt_succ (w + 1))

/-- Interval `w` is good: at least four primes between the squares of the primes `w + 1`, `w + 2`. -/
def Good (w : ℕ) : Prop := 4 ≤ cnt (sq w) (sq (w + 1))

/-- The numbers of interval `w`, from any one of them up to the next square: the count follows `cnt`. -/
theorem walk (w : ℕ) (g : γ) (m₁ : ℕ) (h₁ : sq w + 1 ≤ m₁) : ∀ m, m₁ ≤ m → m ≤ sq (w + 1) →
    ∃ g', Run M (C.entry m₁ (cnt (sq w) m₁) g) (C.entry m (cnt (sq w) m) g') := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    exact ⟨g, Run.refl _⟩
  | succ m hm ih =>
    intro hle
    obtain ⟨g1, h1⟩ := ih (by omega)
    have h9 := nine_le_sq w
    have hnsq : ¬ ∃ p : ℕ, p.Prime ∧ m = p * p := not_sq_between (n := w + 1) (by unfold sq at h₁; omega)
      (by unfold sq at hle; omega)
    by_cases hp : m.Prime
    · obtain ⟨g2, h2⟩ := C.prime m (cnt (sq w) m) g1 (by omega) hp
      rw [cnt_succ_prime (by omega) hp]
      exact ⟨g2, Run.trans h1 h2.run⟩
    · obtain ⟨g2, h2⟩ := C.other m (cnt (sq w) m) g1 (by omega) hp hnsq
      rw [cnt_succ_not_prime (by omega) hp]
      exact ⟨g2, Run.trans h1 h2.run⟩

/-- The start of interval `w`: the test of the number after the square of the `(w + 1)`-th prime, the
count at zero. -/
noncomputable def stage (w : ℕ) (g : γ) : Cfg n 2 := C.entry (sq w + 1) 0 g

/-- From the test of a number of a good interval, with the true count, to the start of the next one. -/
theorem advance_from (w : ℕ) (g : γ) (m₁ : ℕ) (h₁ : sq w + 1 ≤ m₁) (h₂ : m₁ ≤ sq (w + 1)) (h : Good w) :
    ∃ g', Run1 M (C.entry m₁ (cnt (sq w) m₁) g) (C.stage (w + 1) g') := by
  obtain ⟨g1, h1⟩ := C.walk w g m₁ h₁ (sq (w + 1)) h₂ (Nat.le_refl _)
  have h9 := nine_le_sq w
  have hlt := sq_lt_sq w
  obtain ⟨g2, h2⟩ := C.square (sq (w + 1)) (cnt (sq w) (sq (w + 1))) g1 (by omega)
    ⟨P (w + 2), P_prime _, rfl⟩ h
  exact ⟨g2, Run.trans_run1 h1 h2⟩

/-- From the test of a number of an interval that is not good, with the true count, to a halt. -/
theorem halt_from (w : ℕ) (g : γ) (m₁ : ℕ) (h₁ : sq w + 1 ≤ m₁) (h₂ : m₁ ≤ sq (w + 1)) (h : ¬ Good w) :
    ∃ c, Run M (C.entry m₁ (cnt (sq w) m₁) g) c ∧ step M c = none := by
  obtain ⟨g1, h1⟩ := C.walk w g m₁ h₁ (sq (w + 1)) h₂ (Nat.le_refl _)
  have h9 := nine_le_sq w
  have hlt := sq_lt_sq w
  obtain ⟨c, h2, h3⟩ := C.halt (sq (w + 1)) (cnt (sq w) (sq (w + 1))) g1 (by omega)
    ⟨P (w + 2), P_prime _, rfl⟩ (by unfold Good at h; omega)
  exact ⟨c, Run.trans h1 h2, h3⟩

theorem sq_zero : sq 0 = 9 := by
  unfold sq
  rw [P_one]

/-- Where the run stands in interval `w`: for `w = 0` the first test with the true count (the number
`m₀`), for a later interval its start. -/
noncomputable def st (w : ℕ) (g : γ) : Cfg n 2 :=
  match w with
  | 0 => C.entry C.m₀ (cnt (sq 0) C.m₀) g
  | w + 1 => C.stage (w + 1) g

theorem st_advance (w : ℕ) (g : γ) (h : Good w) : ∃ g', Run1 M (C.st w g) (C.st (w + 1) g') := by
  cases w with
  | zero =>
    have hlo := C.lo
    exact C.advance_from 0 g C.m₀ (by rw [sq_zero]; omega) C.hi h
  | succ w =>
    have h1 := C.advance_from (w + 1) g (sq (w + 1) + 1) (Nat.le_refl _) (sq_lt_sq (w + 1)) h
    rw [cnt_succ_self] at h1
    exact h1

theorem st_halt (w : ℕ) (g : γ) (h : ¬ Good w) : ∃ c, Run M (C.st w g) c ∧ step M c = none := by
  cases w with
  | zero =>
    have hlo := C.lo
    exact C.halt_from 0 g C.m₀ (by rw [sq_zero]; omega) C.hi h
  | succ w =>
    have h1 := C.halt_from (w + 1) g (sq (w + 1) + 1) (Nat.le_refl _) (sq_lt_sq (w + 1)) h
    rw [cnt_succ_self] at h1
    exact h1

theorem start_st : ∃ s₀, nSteps M s₀ init = some (C.st 0 C.g₀) := by
  show ∃ s₀, nSteps M s₀ init = some (C.entry C.m₀ (cnt (sq 0) C.m₀) C.g₀)
  rw [sq_zero]
  exact C.start

theorem empty_or_all (N : ℕ) : (∃ w, ¬ Good w) ∨ ∀ w, w < N → Good w := by
  classical
  induction N with
  | zero => exact Or.inr (fun w hw => absurd hw (Nat.not_lt_zero w))
  | succ N ih =>
    rcases ih with hce | hall
    · exact Or.inl hce
    · by_cases hN : Good N
      · refine Or.inr (fun w hw => ?_)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw with h | h
        · exact hall w h
        · subst h; exact hN
      · exact Or.inl ⟨N, hN⟩

theorem stage_iter_bounded (N : ℕ) (hall : ∀ w, w < N → Good w) :
    ∃ s g, N ≤ s ∧ nSteps M s (C.st 0 C.g₀) = some (C.st N g) := by
  induction N with
  | zero => exact ⟨0, C.g₀, Nat.le_refl 0, rfl⟩
  | succ N ih =>
    obtain ⟨s₁, g₁, _, hs₁⟩ := ih (fun w hw => hall w (Nat.lt_succ_of_lt hw))
    obtain ⟨g₂, s₂, _, hs₂⟩ := C.st_advance N g₁ (hall N (Nat.lt_succ_self N))
    exact ⟨s₁ + s₂, g₂, by omega, nSteps_bind_eq hs₁ hs₂⟩

theorem stage_reach_or_halt (w : ℕ) :
    (∃ g, Run M (C.st 0 C.g₀) (C.st w g)) ∨
      ∃ c, Run M (C.st 0 C.g₀) c ∧ step M c = none := by
  classical
  induction w with
  | zero => exact Or.inl ⟨C.g₀, Run.refl _⟩
  | succ w ih =>
    rcases ih with ⟨g, h1⟩ | hhalt
    · by_cases hw : Good w
      · obtain ⟨g', h2⟩ := C.st_advance w g hw
        exact Or.inl ⟨g', Run.trans h1 h2.run⟩
      · obtain ⟨c, h2, hnone⟩ := C.st_halt w g hw
        exact Or.inr ⟨c, Run.trans h1 h2, hnone⟩
    · exact Or.inr hhalt

include C in
/-- The machine halts on the blank tape exactly if some interval is not good. -/
theorem halts_iff_not_good : ConjectureMachines.Halts M ↔ ∃ w : ℕ, ¬ Good w := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    obtain ⟨s₀, hs₀⟩ := C.start_st
    rcases empty_or_all (k + 1) with hce | hall
    · exact hce
    · obtain ⟨s, g, hks, hs⟩ := C.stage_iter_bounded (k + 1) hall
      have h2 := nSteps_bind_eq hs₀ hs
      rw [nSteps_eq_none_of_step_none (s₀ + s) hk hnone (by omega)] at h2
      cases h2
  · rintro ⟨w, hw⟩
    have h_halt : ∃ c, Run M (C.st 0 C.g₀) c ∧ step M c = none := by
      rcases C.stage_reach_or_halt w with ⟨g, h1⟩ | hhalt
      · obtain ⟨c, h2, hnone⟩ := C.st_halt w g hw
        exact ⟨c, Run.trans h1 h2, hnone⟩
      · exact hhalt
    obtain ⟨c, ⟨s, hs⟩, hnone⟩ := h_halt
    obtain ⟨s₀, hs₀⟩ := C.start_st
    rw [Part.dom_iff_mem]
    exact ⟨c, mem_eval'.mpr ⟨nSteps_reaches (nSteps_bind_eq hs₀ hs), hnone⟩⟩

include C in
/-- **A machine with a `Counts` halts on the blank tape exactly if Brocard's conjecture is false.** -/
theorem halts_iff : ConjectureMachines.Halts M ↔ ¬ BrocardConjecture := by
  rw [C.halts_iff_not_good]
  have hsq : ∀ w, sq w = Nat.nth Nat.Prime (w + 1) ^ 2 := fun w => by
    unfold sq P
    exact (Nat.pow_two _).symm
  constructor
  · rintro ⟨w, hw⟩ hB
    apply hw
    have h := hB (w + 1) (by omega)
    unfold Good cnt
    rw [hsq w, hsq (w + 1)]
    exact h
  · intro h
    by_contra hne
    apply h
    intro m hm
    obtain ⟨w, rfl⟩ : ∃ w, m = w + 1 := ⟨m - 1, by omega⟩
    by_contra hbad
    apply hne
    refine ⟨w, fun hg => hbad ?_⟩
    unfold Good cnt at hg
    rw [hsq w, hsq (w + 1)] at hg
    exact hg

end Counts

end ConjectureMachines.BrocardPrimes
