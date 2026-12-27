/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.Seed

/-!
# From the design to the final machine

Every step of the design `m97` is a step of the final machine `m73` under the state map `fmap`, and the
halting cell of `m97` is the halting cell of `m73`. With the start-up this gives: `m73` halts on the blank
tape exactly if there is a hit.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

theorem sim_step {c c' : Cfg ND 2} (h : step m97 c = some c') : step m73 (mapC c) = some (mapC c') := by
  obtain ⟨s, T⟩ := c
  have hk := sim_ok s T.head
  unfold step at h ⊢
  unfold mapC
  cases ht : m97.transition s T.head with
  | none => simp [ht] at h
  | some x =>
    obtain ⟨w, d, j⟩ := x
    simp only [cellOk, ht] at hk
    cases ht2 : m73.transition (fmap s) T.head with
    | none => simp [ht2] at hk
    | some y =>
      obtain ⟨w', d', j'⟩ := y
      simp only [ht2, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hw, hd⟩, hj⟩ := hk
      subst hw hd hj
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      simp [ht2]

theorem sim_run {k : ℕ} {c c' : Cfg ND 2} (h : nSteps m97 k c = some c') :
    nSteps m73 k (mapC c) = some (mapC c') := by
  induction k generalizing c with
  | zero => simp only [nSteps_zero, Option.some.injEq] at h; rw [h]; rfl
  | succ k ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    rw [nSteps_succ, sim_step h1, Option.bind_some]
    exact ih h2

theorem sim_halt (c : Cfg ND 2) (hs : c.state = qP) (hh : c.tape.head = 1) : step m73 (mapC c) = none := by
  obtain ⟨s, T⟩ := c
  simp only at hs hh
  subst hs
  unfold step mapC
  simp only [hh, m73_halt, Option.map_none]

/-- The final machine halts on the blank tape exactly if some pair is a hit. -/
theorem halts73_iff (lp : Loop) : ConjectureMachines.Halts m73 ↔ ∃ y x, HitAt x y := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    by_contra hq
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨e, he⟩ := hdom
    rw [mem_eval'] at he
    obtain ⟨hreach, hnone⟩ := he
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    obtain ⟨s, hks, c, hs⟩ := runs97 lp hq (k + 1)
    have h1 := nSteps_bind_eq seed (sim_run hs)
    rw [nSteps_eq_none_of_step_none (seedSteps + s) hk hnone (by omega)] at h1
    cases h1
  · intro hq
    obtain ⟨s, c, hs, hst, hh⟩ := halts97 lp hq
    have h1 := nSteps_bind_eq seed (sim_run hs)
    rw [Part.dom_iff_mem]
    exact ⟨mapC c, mem_eval'.mpr ⟨nSteps_reaches h1, sim_halt c hst hh⟩⟩

/-- The final machine halts on the blank tape exactly if the Feit–Thompson conjecture is false. -/
theorem halts73_iff_counter (lp : Loop) : ConjectureMachines.Halts m73 ↔ Counter := by
  rw [halts73_iff lp, ← hit_iff, counter_iff]

end ConjectureMachines.FeitThompson
