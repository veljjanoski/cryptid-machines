/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.Seed

/-!
# From the design to the final machine

The rounds of the design `m128`: round `k` is the round of `n = k + 4`; it halts if `τ(n) = 0` and goes on to the
next round otherwise. Every step of `m128` is a step of the final machine `m133` under the state map `fmap`, and the
halting cell of `m128` is the halting cell of `m133`. With the start-up: `m133` halts on the blank tape exactly if
`τ(n) = 0` for some `n ≥ 4`.
-/
namespace ConjectureMachines.LehmerTau

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The start of the round of `n = k + 4`. -/
def roundCfg (k : ℕ) : Cfg ND 2 := startCfg (4 * k + 9) (k + 2)

theorem round_iff (k : ℕ) : 2 * (P1 (k + 2) - 1) = P2 (4 * k + 9) (k + 2) - 1 ↔ tauZ (k + 4) = 0 := by
  have h := halt_iff_tau (k + 2)
  rw [show 4 * (k + 2) + 1 = 4 * k + 9 by ring] at h
  exact h

/-- Without a zero of `τ` below `k + 4`, the design reaches the round of `k + 4`, after at least `k` steps. -/
theorem reach : ∀ k, (∀ i < k, tauZ (i + 4) ≠ 0) → ∃ s, k ≤ s ∧ nSteps m128 s (roundCfg 0) = some (roundCfg k) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    intro h
    obtain ⟨s, hs, hr⟩ := ih fun i hi => h i (by omega)
    have hne : 2 * (P1 (k + 2) - 1) ≠ P2 (4 * k + 9) (k + 2) - 1 := fun he => h k (by omega) ((round_iff k).mp he)
    obtain ⟨s2, hs2, hr2⟩ := round_next (4 * k + 9) k hne
    refine ⟨s + s2, by omega, ?_⟩
    have e : roundCfg (k + 1) = startCfg (4 * k + 9 + 4) (k + 3) := by
      unfold roundCfg
      rw [show 4 * (k + 1) + 9 = 4 * k + 9 + 4 by ring]
    rw [e]
    exact nSteps_bind_eq hr hr2

/-- With a zero of `τ`, the design reaches its halting cell. -/
theorem halts128 (hq : ∃ n, 4 ≤ n ∧ tauZ n = 0) :
    ∃ s c, nSteps m128 s (roundCfg 0) = some c ∧ c.state = qHalt ∧ c.tape.head = 0 := by
  classical
  have hq' : ∃ k, tauZ (k + 4) = 0 := by
    obtain ⟨n, hn, h⟩ := hq
    exact ⟨n - 4, by rwa [Nat.sub_add_cancel hn]⟩
  obtain ⟨s, -, hr⟩ := reach (Nat.find hq') fun i hi => Nat.find_min hq' hi
  obtain ⟨c, ⟨s2, hr2⟩, hst, hh⟩ := round_halt (4 * Nat.find hq' + 9) (Nat.find hq')
    ((round_iff _).mpr (Nat.find_spec hq'))
  exact ⟨s + s2, c, nSteps_bind_eq hr hr2, hst, hh⟩

/-- Without a zero of `τ`, the design runs for ever. -/
theorem runs128 (hq : ¬ ∃ n, 4 ≤ n ∧ tauZ n = 0) (N : ℕ) : ∃ s, N ≤ s ∧ ∃ c, nSteps m128 s (roundCfg 0) = some c := by
  obtain ⟨s, hs, hr⟩ := reach N fun i _ h0 => hq ⟨i + 4, by omega, h0⟩
  exact ⟨s, hs, _, hr⟩

theorem sim_step {c c' : Cfg ND 2} (h : step m128 c = some c') : step m133 (mapC c) = some (mapC c') := by
  obtain ⟨s, T⟩ := c
  have hk := sim_ok s T.head
  unfold step at h ⊢
  unfold mapC
  cases ht : m128.transition s T.head with
  | none => simp [ht] at h
  | some x =>
    obtain ⟨w, d, j⟩ := x
    simp only [cellOk, ht] at hk
    cases ht2 : m133.transition (fmap s) T.head with
    | none => simp [ht2] at hk
    | some y =>
      obtain ⟨w', d', j'⟩ := y
      simp only [ht2, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hw, hd⟩, hj⟩ := hk
      subst hw hd hj
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      simp [ht2]

theorem sim_run {k : ℕ} {c c' : Cfg ND 2} (h : nSteps m128 k c = some c') :
    nSteps m133 k (mapC c) = some (mapC c') := by
  induction k generalizing c with
  | zero => simp only [nSteps_zero, Option.some.injEq] at h; rw [h]; rfl
  | succ k ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    rw [nSteps_succ, sim_step h1, Option.bind_some]
    exact ih h2

theorem sim_halt (c : Cfg ND 2) (hs : c.state = qHalt) (hh : c.tape.head = 0) : step m133 (mapC c) = none := by
  obtain ⟨s, T⟩ := c
  simp only at hs hh
  subst hs
  unfold step mapC
  simp only [hh, m133_halt, Option.map_none]

/-- The final machine halts on the blank tape exactly if `τ(n) = 0` for some `n ≥ 4`. -/
theorem halts133_iff : ConjectureMachines.Halts m133 ↔ ∃ n, 4 ≤ n ∧ tauZ n = 0 := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    by_contra hq
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨e, he⟩ := hdom
    rw [mem_eval'] at he
    obtain ⟨hreach, hnone⟩ := he
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    obtain ⟨s, hks, c, hs⟩ := runs128 hq (k + 1)
    have h1 := nSteps_bind_eq seed (sim_run hs)
    rw [nSteps_eq_none_of_step_none (seedSteps + s) hk hnone (by omega)] at h1
    cases h1
  · intro hq
    obtain ⟨s, c, hs, hst, hh⟩ := halts128 hq
    have h1 := nSteps_bind_eq seed (sim_run hs)
    rw [Part.dom_iff_mem]
    exact ⟨mapC c, mem_eval'.mpr ⟨nSteps_reaches h1, sim_halt c hst hh⟩⟩

end ConjectureMachines.LehmerTau
