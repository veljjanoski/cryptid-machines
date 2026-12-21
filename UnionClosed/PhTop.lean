/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhStr

/-!
# The logical machine halts iff some string passes
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

theorem tr_HALT : ∀ a, mU.transition qHALT a = none := by decide

theorem step_halt (L R : List Cell) : step mU (cfg qHALT L R) = none := by
  cases R with
  | nil => rw [cfg_nil_R]; exact stepN' (tr_HALT yB) L []
  | cons a R => exact stepN' (tr_HALT a) L R

theorem reaches_nSteps {n m : ℕ} [NeZero n] [NeZero m] {M : Machine n m} {c c' : Cfg n m}
    (h : Reaches (step M) c c') : ∃ k, nSteps M k c = some c' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, nSteps_cons hab hk⟩

theorem run1_of_ne {M : Machine 67 17} {c c' : Cfg 67 17} (h : Run M c c') (hne : c.state ≠ c'.state) :
    Run1 M c c' := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero =>
    simp only [nSteps_zero, Option.some.injEq] at hk
    exact absurd (by rw [hk]) hne
  | succ k => exact ⟨k + 1, by omega, hk⟩

theorem strs_one : strs 1 = [Tok.z] := rfl

theorem run_start : Run mU init (CRE (strs 1)) := by
  rw [init_eq]
  exact inc_run_blank

theorem idle_next (s : Str) : Run1 mU (idle s) (CRE (succStr s)) := by
  have := inc_run s [] (by simp)
  simp only [List.nil_append, List.reverse_nil] at this
  exact run1_of_ne this (by show qINC ≠ qCREATE0; decide)

theorem passStr_nil : ¬ PassStr [] := by
  intro h
  have := h.1
  simp [strW, splitWords] at this

theorem strs_ne_nil (n : ℕ) (hn : 1 ≤ n) : strs n ≠ [] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [strs]
  generalize strs m = t
  cases t with
  | nil => simp [succStr]
  | cons d t => cases d <;> simp [succStr]

theorem run_halt_of_pass (h : ∃ s, PassStr s) : ∃ L' R', Run mU init (cfg qHALT L' R') := by
  classical
  have hex : ∃ n, PassStr (strs n) := by
    obtain ⟨s, hs⟩ := h
    obtain ⟨n, rfl⟩ := strs_surj s
    exact ⟨n, hs⟩
  let n0 := Nat.find hex
  have h0 : PassStr (strs n0) := Nat.find_spec hex
  have hmin : ∀ m < n0, ¬ PassStr (strs m) := fun m hm => Nat.find_min hex hm
  have n0pos : 1 ≤ n0 := by
    by_contra hc
    have : n0 = 0 := by omega
    rw [this] at h0
    exact passStr_nil h0
  have reach : ∀ m, 1 ≤ m → m ≤ n0 → Run mU init (CRE (strs m)) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hm
      by_cases hm0 : m = 0
      · subst hm0; exact run_start
      · have r1 := ih (by omega) (by omega)
        have r2 := (str_run (strs m) (strs_ne_nil m (by omega))).2 (hmin m (by omega))
        exact Run.trans r1 (Run.trans r2 (idle_next (strs m)).run)
  obtain ⟨L', R', r⟩ := (str_run (strs n0) (strs_ne_nil n0 n0pos)).1 h0
  exact ⟨L', R', Run.trans (reach n0 n0pos le_rfl) r⟩

theorem halts_of_pass (h : ∃ s, PassStr s) : ConjectureMachines.Halts mU := by
  obtain ⟨L', R', rr⟩ := run_halt_of_pass h
  obtain ⟨k, hk⟩ := rr
  rw [ConjectureMachines.Halts, Part.dom_iff_mem]
  exact ⟨_, mem_eval.2 ⟨nSteps_reaches hk, step_halt L' R'⟩⟩

theorem chain_of_nopass (hn : ∀ s, ¬ PassStr s) :
    ∀ n, ∃ k, n ≤ k ∧ nSteps mU k init = some (CRE (strs (n + 1))) := by
  intro n
  induction n with
  | zero =>
    obtain ⟨k, hk⟩ := run_start
    exact ⟨k, by omega, hk⟩
  | succ n ih =>
    obtain ⟨k, hk, h⟩ := ih
    obtain ⟨j1, h1⟩ := (str_run (strs (n + 1)) (strs_ne_nil _ (by omega))).2 (hn _)
    obtain ⟨j2, hj2, h2⟩ := idle_next (strs (n + 1))
    refine ⟨k + j1 + j2, by omega, ?_⟩
    exact nSteps_bind_eq (nSteps_bind_eq h h1) h2

theorem pass_of_halts (hH : ConjectureMachines.Halts mU) : ∃ s, PassStr s := by
  by_contra hn
  push_neg at hn
  have chain := chain_of_nopass hn
  rw [ConjectureMachines.Halts, Part.dom_iff_mem] at hH
  obtain ⟨b, hb⟩ := hH
  obtain ⟨hr, hnone⟩ := mem_eval.1 hb
  obtain ⟨m, hm⟩ := reaches_nSteps hr
  obtain ⟨k, hk, h⟩ := chain (m + 1)
  have hsplit : nSteps mU k init = (nSteps mU m init).bind (nSteps mU (k - m)) := by
    rw [← nSteps_add]; congr 1; omega
  rw [hm, Option.bind_some] at hsplit
  obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
  rw [hj, nSteps_succ, hnone] at hsplit
  rw [hsplit] at h
  simp at h

theorem halts_iff : ConjectureMachines.Halts mU ↔ ∃ s, PassStr s := ⟨pass_of_halts, halts_of_pass⟩

end ConjectureMachines.UC
