/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.CompileSpec
import UnionClosed.PhTop

/-!
# `mU` halts iff `m249` halts

`φ` translates a configuration of `mU` into one of `m249`. Every step of `mU` is simulated by at least one step of
`m249` (`CompileSpec.lean`); a step into `HALT` ends in the halting state of `m249`.
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

/-! ## `φl` only depends on the cells up to blanks -/

theorem flatL_append (A B : List Cell) : flatL (A ++ B) = flatL A ++ flatL B := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [flatL, ih]

theorem flatR_append (A B : List Cell) : flatR (A ++ B) = flatR A ++ flatR B := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [flatR, ih]

theorem mk_zero3 (X : List (Fin 2)) : ListBlank.mk (X ++ [0, 0, 0]) = ListBlank.mk X :=
  ListBlank.mk_append_replicate_default X 3

theorem mk_flatL_pad (T : List Cell) : ∀ n : ℕ,
    ListBlank.mk (flatL (T ++ List.replicate n default)) = ListBlank.mk (flatL T) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc, flatL_append]
    have : flatL [(default : Cell)] = [0, 0, 0] := by decide
    rw [this, mk_zero3, ih]

theorem mk_flatR_pad (T : List Cell) : ∀ n : ℕ,
    ListBlank.mk (flatR (T ++ List.replicate n default)) = ListBlank.mk (flatR T) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc, flatR_append]
    have : flatR [(default : Cell)] = [0, 0, 0] := by decide
    rw [this, mk_zero3, ih]

theorem mk_flatL (L : List Cell) : ListBlank.mk (flatL L) = ListBlank.mk (flatL (ListBlank.mk L).toList) := by
  obtain ⟨n, hn⟩ := ListBlank.blankExtends_toList_mk L
  conv_lhs => rw [hn]
  exact mk_flatL_pad _ n

theorem mk_flatR (L : List Cell) : ListBlank.mk (flatR L) = ListBlank.mk (flatR (ListBlank.mk L).toList) := by
  obtain ⟨n, hn⟩ := ListBlank.blankExtends_toList_mk L
  conv_lhs => rw [hn]
  exact mk_flatR_pad _ n

theorem mk_flatL_congr {L L' : List Cell} (h : ListBlank.mk L = ListBlank.mk L') :
    ListBlank.mk (flatL L) = ListBlank.mk (flatL L') := by
  rw [mk_flatL L, mk_flatL L', h]

theorem mk_flatR_congr {L L' : List Cell} (h : ListBlank.mk L = ListBlank.mk L') :
    ListBlank.mk (flatR L) = ListBlank.mk (flatR L') := by
  rw [mk_flatR L, mk_flatR L', h]

theorem pcfg_congr (s : Fin 250) {A A' B B' : List (Fin 2)} (hA : ListBlank.mk A = ListBlank.mk A')
    (hB : ListBlank.mk B = ListBlank.mk B') : pcfg s A B = pcfg s A' B' := by
  unfold pcfg; rw [hA, hB]

theorem φl_ext (q : Fin 67) {L L' R R' : List Cell} (hL : ListBlank.mk L = ListBlank.mk L')
    (hR : ListBlank.mk R = ListBlank.mk R') : φl q L R = φl q L' R' := by
  unfold φl
  have hh : R.headI = R'.headI := by
    have := congrArg ListBlank.head hR
    simpa using this
  have ht : ListBlank.mk R.tail = ListBlank.mk R'.tail := by
    have := congrArg ListBlank.tail hR
    simpa using this
  have hfl := mk_flatL_congr hL
  have e1 : ∀ (x y : Fin 2) (l : List (Fin 2)),
      ListBlank.mk (x :: y :: l) = ListBlank.cons x (ListBlank.cons y (ListBlank.mk l)) := by
    intro x y l; rw [← ListBlank.cons_mk, ← ListBlank.cons_mk]
  have e2 : ∀ (x : Fin 2) (l : List (Fin 2)), ListBlank.mk (x :: l) = ListBlank.cons x (ListBlank.mk l) := by
    intro x l; rw [← ListBlank.cons_mk]
  split_ifs with h0
  · exact pcfg_congr _ hfl (mk_flatR_congr hR)
  · refine pcfg_congr _ ?_ ?_
    · rw [e1, e1, hfl, hh]
    · rw [e2, e2, mk_flatR_congr ht, hh]

/-- The translation of a configuration of `mU`. -/
def φ (c : Cfg 67 17) : Cfg 250 2 := φl c.state c.tape.left.toList (c.tape.head :: c.tape.right.toList)

theorem φ_cfg (q : Fin 67) (L R : List Cell) : φ (cfg q L R) = φl q L R := by
  unfold φ cfg
  simp only [Tape.mk']
  apply φl_ext
  · simp
  · have key : ∀ l : ListBlank Cell, ListBlank.mk (l.head :: l.tail.toList) = l := by
      intro l
      rw [← ListBlank.cons_mk, ListBlank.mk_toList, ListBlank.cons_head_tail]
    exact key (ListBlank.mk R)

/-! ## One step -/

theorem sim_step {c c' : Cfg 67 17} (h : step mU c = some c') :
    (c'.state ≠ qHALT → Run1 m249 (φ c) (φ c')) ∧
    (c'.state = qHALT → ∃ L R : List (Fin 2), Run1 m249 (φ c) (pcfg 249 L R)) := by
  obtain ⟨q, ⟨a, L, R⟩⟩ := c
  obtain ⟨L0, rfl⟩ : ∃ L0, L = ListBlank.mk L0 := ⟨L.toList, (ListBlank.mk_toList L).symm⟩
  obtain ⟨R0, rfl⟩ : ∃ R0, R = ListBlank.mk R0 := ⟨R.toList, (ListBlank.mk_toList R).symm⟩
  have hc : (⟨q, ⟨a, ListBlank.mk L0, ListBlank.mk R0⟩⟩ : Cfg 67 17) =
      cfg q (L0 ++ [yB]) (a :: (R0 ++ [yB])) := by
    rw [← cfg_cons, cfg_padL]
    exact (cfg_padR q L0 (a :: R0)).symm
  obtain ⟨l1, ls, hl⟩ : ∃ l1 ls, L0 ++ [yB] = l1 :: ls := by cases L0 <;> simp
  obtain ⟨r1, rs, hr⟩ : ∃ r1 rs, R0 ++ [yB] = r1 :: rs := by cases R0 <;> simp
  rw [hc, hl, hr] at h ⊢
  cases ht : mU.transition q a with
  | none => rw [stepN' ht] at h; cases h
  | some x =>
    obtain ⟨w, d, q'⟩ := x
    have hs := spec_all q a w d q' ht l1 ls r1 rs
    cases d with
    | right =>
      have e := stepR' ht (l1 :: ls) (r1 :: rs)
      rw [e] at h
      obtain rfl := Option.some.inj h
      rw [φ_cfg, φ_cfg]
      exact hs
    | left =>
      have e := stepL' ht l1 ls (r1 :: rs)
      rw [e] at h
      obtain rfl := Option.some.inj h
      rw [φ_cfg, φ_cfg]
      exact hs

theorem mU_halt_step (c : Cfg 67 17) (hs : c.state = qHALT) : step mU c = none := by
  obtain ⟨q, ⟨a, L, R⟩⟩ := c
  simp only at hs
  subst hs
  apply stepN
  revert a
  decide

/-! ## Runs -/

theorem sim_nSteps : ∀ (k : ℕ) (c c' : Cfg 67 17), nSteps mU k c = some c' → c'.state ≠ qHALT →
    ∃ j, k ≤ j ∧ nSteps m249 j (φ c) = some (φ c') := by
  intro k
  induction k with
  | zero =>
    intro c c' h _
    simp only [nSteps_zero, Option.some.injEq] at h
    subst h
    exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    intro c c' h hne
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    have hc1 : c1.state ≠ qHALT := by
      intro hh
      cases k with
      | zero =>
        simp only [nSteps_zero, Option.some.injEq] at h2
        subst h2
        exact hne hh
      | succ k =>
        rw [nSteps_succ, mU_halt_step c1 hh] at h2
        cases h2
    obtain ⟨j1, hj1, hn1⟩ := (sim_step h1).1 hc1
    obtain ⟨j2, hj2, hn2⟩ := ih c1 c' h2 hne
    exact ⟨j1 + j2, by omega, nSteps_bind_eq hn1 hn2⟩

theorem sim_nSteps_halt : ∀ (k : ℕ) (c c' : Cfg 67 17), nSteps mU (k + 1) c = some c' → c'.state = qHALT →
    ∃ L R : List (Fin 2), Run m249 (φ c) (pcfg 249 L R) := by
  intro k
  induction k with
  | zero =>
    intro c c' h hs
    simp only [nSteps_succ, nSteps_zero, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c1, h1, rfl⟩ := h
    obtain ⟨L, R, hr⟩ := (sim_step h1).2 hs
    exact ⟨L, R, hr.run⟩
  | succ k ih =>
    intro c c' h hs
    rw [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    have hc1 : c1.state ≠ qHALT := by
      intro hh
      rw [nSteps_succ, mU_halt_step c1 hh] at h2
      cases h2
    have r1 := ((sim_step h1).1 hc1).run
    obtain ⟨L, R, r2⟩ := ih c1 c' h2 hs
    exact ⟨L, R, Run.trans r1 r2⟩

theorem pcfg_nil_R (s : Fin 250) (L : List (Fin 2)) : pcfg s L [] = pcfg s L [0] := by
  unfold pcfg
  have : ListBlank.mk ([0] : List (Fin 2)) = ListBlank.mk [] :=
    ListBlank.mk_append_replicate_default ([] : List (Fin 2)) 1
  rw [this]

theorem step_pHALT (L R : List (Fin 2)) : step m249 (pcfg 249 L R) = none := by
  cases R with
  | nil => rw [pcfg_nil_R]; exact pstepN' (m249_halt 0) L []
  | cons a R => exact pstepN' (m249_halt a) L R

theorem φ_init : φ (init : Cfg 67 17) = (init : Cfg 250 2) := by
  rw [init_eq, φ_cfg]
  have h0 : off qINC = 0 := rfl
  have h1 : ent qINC = 0 := rfl
  unfold φl
  rw [if_pos h0, h1]
  have e : flatL [yB] = [0, 0, 0] := rfl
  have e' : flatR [yB] = [0, 0, 0] := rfl
  rw [e, e']
  unfold pcfg init Tape.mk₁ Tape.mk₂
  have := mk_zero3 []
  simp only [List.nil_append] at this
  rw [this]

theorem halts249_of_pass (h : ∃ s, PassStr s) : ConjectureMachines.Halts m249 := by
  obtain ⟨L', R', rr⟩ := run_halt_of_pass h
  obtain ⟨k, hk⟩ := rr
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero =>
      simp only [nSteps_zero, Option.some.injEq] at hk
      have := congrArg Cfg.state hk
      exact absurd this (by show qINC ≠ qHALT; decide)
    | succ k => exact ⟨k, rfl⟩
  obtain ⟨L, R, r⟩ := sim_nSteps_halt k' _ _ hk rfl
  rw [φ_init] at r
  obtain ⟨j, hj⟩ := r
  rw [ConjectureMachines.Halts, Part.dom_iff_mem]
  exact ⟨_, mem_eval.2 ⟨nSteps_reaches hj, step_pHALT L R⟩⟩

theorem pass_of_halts249 (hH : ConjectureMachines.Halts m249) : ∃ s, PassStr s := by
  by_contra hn
  push_neg at hn
  have chain := chain_of_nopass hn
  rw [ConjectureMachines.Halts, Part.dom_iff_mem] at hH
  obtain ⟨b, hb⟩ := hH
  obtain ⟨hr, hnone⟩ := mem_eval.1 hb
  obtain ⟨m, hm⟩ := reaches_nSteps hr
  obtain ⟨k, hk, h⟩ := chain (m + 1)
  obtain ⟨j, hj, hn2⟩ := sim_nSteps k _ _ h (by show qCREATE0 ≠ qHALT; decide)
  rw [φ_init] at hn2
  have hsplit : nSteps m249 j init = (nSteps m249 m init).bind (nSteps m249 (j - m)) := by
    rw [← nSteps_add]; congr 1; omega
  rw [hm, Option.bind_some] at hsplit
  obtain ⟨i, hi⟩ : ∃ i, j - m = i + 1 := ⟨j - m - 1, by omega⟩
  rw [hi, nSteps_succ, hnone] at hsplit
  rw [hsplit] at hn2
  simp at hn2

theorem halts249_iff : ConjectureMachines.Halts m249 ↔ ∃ s, PassStr s :=
  ⟨pass_of_halts249, halts249_of_pass⟩

end ConjectureMachines.UC
