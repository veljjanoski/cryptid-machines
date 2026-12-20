/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Wieferich.Main

namespace ConjectureMachines.Wieferich

open Turing (Dir)
open StateTransition

/-- The configuration of `m43` that corresponds to a configuration of `m68`: the state is mapped, the tape is kept. -/
def mapC (c : Cfg 68 2) : Cfg 43 2 := ⟨fmap c.state, c.tape⟩

theorem sim_step {c c' : Cfg 68 2} (h : step m68 c = some c') : step m43 (mapC c) = some (mapC c') := by
  obtain ⟨q, T⟩ := c
  have hk := sim_ok q T.head
  unfold step at h ⊢
  unfold mapC
  cases ht : m68.transition q T.head with
  | none => simp [ht] at h
  | some x =>
    obtain ⟨w, d, j⟩ := x
    simp only [cellOk, ht] at hk
    cases ht2 : m43.transition (fmap q) T.head with
    | none => simp [ht2] at hk
    | some y =>
      obtain ⟨w', d', j'⟩ := y
      simp only [ht2, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hw, hd⟩, hj⟩ := hk
      subst hw hd hj
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      simp [ht2]

theorem sim_run {k : ℕ} {c c' : Cfg 68 2} (h : nSteps m68 k c = some c') :
    nSteps m43 k (mapC c) = some (mapC c') := by
  induction k generalizing c with
  | zero => simp only [nSteps_zero, Option.some.injEq] at h; rw [h]; rfl
  | succ k ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    rw [nSteps_succ, sim_step h1, Option.bind_some]
    exact ih h2

theorem m43_halt : m43.transition (fmap qDH4) 0 = none := by decide

theorem sim_halt (c : Cfg 68 2) (hs : c.state = qDH4) (hh : c.tape.head = 0) : step m43 (mapC c) = none := by
  obtain ⟨q, T⟩ := c
  simp only at hs hh
  subst hs
  unfold step mapC
  simp only [hh, m43_halt, Option.map_none]

theorem init43 : (init : Cfg 43 2) = mapC ⟨qSd1, ⟨0, B0, B0⟩⟩ := rfl

/-- The 43-state machine halts on the blank tape exactly when four rounds `k` (counting `k = 0`) satisfy
`(k + 1)² ∣ 2^k - 1`. -/
theorem halts43_iff : ConjectureMachines.Halts m43 ↔ Q := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    by_contra hq
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    obtain ⟨s, hks, hs⟩ := reach (k + 1) (hc_le_three hq (k + 1))
    have h1 := sim_run hs
    rw [← init43] at h1
    rw [nSteps_eq_none_of_step_none s hk hnone (by omega)] at h1
    cases h1
  · intro hq
    obtain ⟨s, c, hs, hn, hst, hh⟩ := halts68 hq
    have h1 := sim_run hs
    rw [← init43] at h1
    rw [Part.dom_iff_mem]
    exact ⟨mapC c, mem_eval'.mpr ⟨nSteps_reaches h1, sim_halt c hst hh⟩⟩

end ConjectureMachines.Wieferich
