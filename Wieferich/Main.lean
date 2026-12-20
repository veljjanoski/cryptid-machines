/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Wieferich.Seed

namespace ConjectureMachines.Wieferich

open Turing (Dir)
open StateTransition
open Classical

theorem run1_of_ne {c c' : Cfg 68 2} (h : Run m68 c c') (hne : c.state ≠ c'.state) : Run1 m68 c c' := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero =>
    simp only [nSteps_zero, Option.some.injEq] at hk
    exact absurd (by rw [hk]) hne
  | succ k => exact ⟨k + 1, by omega, hk⟩

/-- A round as at least one step. -/
theorem round_nohit1 (k t : ℕ) (h : ¬ Hit k) :
    Run1 m68 (RStart k (rep 1 t B0)) (RStart (k + 1) (rep 1 t B0)) := by
  have h1 := to_overflow k (rep 1 t B0)
  refine Run1.trans_run (run1_of_ne h1 (by show qK0 ≠ qG1; decide)) ?_
  obtain ⟨ha, hc, hb, hd, hn⟩ := Inv_cc k (2 ^ k - 1)
  refine end_nohit k _ _ _ _ t ha hc hb hd ?_
  by_contra hne
  exact h ((hit_iff k).2 ⟨not_not.mp (not_or.mp hne).1, not_not.mp (not_or.mp hne).2⟩)

theorem round_hit1 (k t : ℕ) (h : Hit k) :
    Run1 m68 (RStart k (rep 1 (t + 1) B0)) (RStart (k + 1) (rep 1 t B0)) := by
  have h1 := to_overflow k (rep 1 (t + 1) B0)
  refine Run1.trans_run (run1_of_ne h1 (by show qK0 ≠ qG1; decide)) ?_
  obtain ⟨ha, hc, hb, hd, hn⟩ := Inv_cc k (2 ^ k - 1)
  obtain ⟨h1, h2⟩ := (hit_iff k).1 h
  have hb' : (cc k (2 ^ k - 1)).2.1 = k := by rw [hb, h1]; simp
  have hd' : (cc k (2 ^ k - 1)).2.2.2 = k := by rw [hd, h2]; simp
  rw [h1, h2, hb', hd']
  exact end_hit k t

/-- The number of hits among the rounds `0, …, j - 1`. -/
noncomputable def hc (j : ℕ) : ℕ := ((Finset.range j).filter (fun i => Hit i)).card

theorem hc_succ (j : ℕ) : hc (j + 1) = hc j + if Hit j then 1 else 0 := by
  unfold hc
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : Hit j
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h, if_neg h]; rfl

theorem hc_zero : hc 0 = 0 := by simp [hc]

/-- The machine, started on the blank tape, reaches the start of every round as long as at most three hits have been
seen, and takes at least `j` steps to do so. -/
theorem reach (j : ℕ) (hj : hc j ≤ 3) :
    ∃ k, j ≤ k ∧ nSteps m68 k ⟨qSd1, ⟨0, B0, B0⟩⟩ = some (RStart j (rep 1 (3 - hc j) B0)) := by
  induction j with
  | zero =>
    obtain ⟨k, hk⟩ := seed
    exact ⟨k, by omega, by rw [hc_zero]; exact hk⟩
  | succ j ih =>
    rw [hc_succ] at hj
    have hj' : hc j ≤ 3 := by split_ifs at hj <;> omega
    obtain ⟨k, hk, hr⟩ := ih hj'
    by_cases h : Hit j
    · rw [if_pos h] at hj
      have h3 : 3 - hc j = (3 - (hc j + 1)) + 1 := by omega
      rw [h3] at hr
      obtain ⟨k2, hk2, hr2⟩ := round_hit1 j (3 - (hc j + 1)) h
      refine ⟨k + k2, by omega, ?_⟩
      rw [nSteps_bind_eq hr hr2, hc_succ, if_pos h]
    · rw [if_neg h] at hj
      obtain ⟨k2, hk2, hr2⟩ := round_nohit1 j (3 - hc j) h
      refine ⟨k + k2, by omega, ?_⟩
      rw [nSteps_bind_eq hr hr2, hc_succ, if_neg h]
      simp only [Nat.add_zero]

/-! ## The fourth hit -/

/-- The machine has seen four hits: the fourth round that is a hit finds the tally empty. -/
def Q : Prop := ∃ j, Hit j ∧ hc j = 3

theorem hc_le_three (hq : ¬ Q) : ∀ j, hc j ≤ 3 := by
  intro j
  induction j with
  | zero => rw [hc_zero]; omega
  | succ j ih =>
    rw [hc_succ]
    by_cases h : Hit j
    · rw [if_pos h]
      have : hc j ≠ 3 := fun h3 => hq ⟨j, h, h3⟩
      omega
    · rw [if_neg h]; omega

/-- If there is a fourth hit, `m68` reaches the undefined cell. -/
theorem halts68 (hq : Q) :
    ∃ s c, nSteps m68 s ⟨qSd1, ⟨0, B0, B0⟩⟩ = some c ∧ step m68 c = none ∧ c.state = qDH4 ∧ c.tape.head = 0 := by
  obtain ⟨j, hj, h3⟩ := hq
  obtain ⟨k, -, hk⟩ := reach j (by omega)
  rw [h3, show 3 - 3 = 0 from rfl] at hk
  obtain ⟨L, ⟨k2, hk2⟩⟩ := round_halt j hj
  refine ⟨k + k2, _, nSteps_bind_eq hk hk2, sDH4_0 L B0, rfl, rfl⟩

/-- Without a fourth hit, `m68` never stops. -/
theorem runs68 (hq : ¬ Q) (n : ℕ) : nSteps m68 n ⟨qSd1, ⟨0, B0, B0⟩⟩ ≠ none := by
  intro hn
  obtain ⟨k, hk, hr⟩ := reach n (hc_le_three hq n)
  have : k = n + (k - n) := by omega
  rw [this, nSteps_add, hn] at hr
  simp at hr

end ConjectureMachines.Wieferich
