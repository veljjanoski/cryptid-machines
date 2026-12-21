/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.Go

/-!
# Phase lemmas: scans and the increment of the string
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

/-- The cell of a character of the string. -/
def encTok : Tok → Cell
  | Tok.z => ys0
  | Tok.o => ys1
  | Tok.sc => ysp

/-- The cells of a string. -/
def enc (s : Str) : List Cell := s.map encTok

@[simp] theorem enc_nil : enc [] = [] := rfl
@[simp] theorem enc_cons (d : Tok) (t : Str) : enc (d :: t) = encTok d :: enc t := rfl
@[simp] theorem enc_append (s t : Str) : enc (s ++ t) = enc s ++ enc t := List.map_append

/-- Scan left over non-blank cells in state `q` (`q` reads any non-blank cell, keeps it and moves left; on a
blank it moves right into `nxt`). Starts on the non-blank cell `a`, with the cells `l` to its left, then a blank. -/
theorem gol {q nxt : Fin 67} (hs : ∀ a, a ≠ yB → mU.transition q a = some (a, .left, q))
    (hb : mU.transition q yB = some (yB, .right, nxt)) (l : List Cell) (hl : ∀ a ∈ l, a ≠ yB)
    (a : Cell) (ha : a ≠ yB) (r : List Cell) :
    Run mU (cfg q (l ++ [yB]) (a :: r)) (cfg nxt [yB] (l.reverse ++ a :: r)) := by
  have h1 := sweepL' (q := q) id (fun x => x ≠ yB) hs l hl a ha yB [] r
  simp only [List.map_id] at h1
  refine Run.trans h1 ?_
  refine Run.step (stepR' hb [] _) ?_
  exact Run.refl _

/-- A left scan started right after a left move: `c :: L'` is the left list `P ++ [yB]` before the move. -/
theorem goBack {q nxt : Fin 67} (hs : ∀ a, a ≠ yB → mU.transition q a = some (a, .left, q))
    (hb : mU.transition q yB = some (yB, .right, nxt)) (P : List Cell) (hP : ∀ a ∈ P, a ≠ yB)
    (c : Cell) (L' r : List Cell) (e : c :: L' = P ++ [yB]) :
    Run mU (cfg q L' (c :: r)) (cfg nxt [yB] (P.reverse ++ r)) := by
  cases P with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine Run.step (stepR' hb [] r) ?_
    exact Run.refl _
  | cons p P' =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have := gol hs hb P' (fun a ha => hP a (List.mem_cons_of_mem _ ha)) c (hP c List.mem_cons_self) r
    simpa using this

theorem tr_GOL1_nb : ∀ a, a ≠ yB → mU.transition qGOL1 a = some (a, .left, qGOL1) := by decide
theorem tr_GOL1_b : mU.transition qGOL1 yB = some (yB, .right, qCREATE0) := by decide

/-- The increment of the string: `P` are the cells already passed (they are written `s0` by the carry),
the head is on the rest of the string. -/
theorem inc_run (s : Str) : ∀ (P : List Cell), (∀ a ∈ P, a ≠ yB) →
    Run mU (cfg qINC (P ++ [yB]) (enc s ++ [yG]))
      (cfg qCREATE0 [yB] (P.reverse ++ enc (succStr s) ++ [yG])) := by
  induction s with
  | nil =>
    intro P hP
    refine Run.step (d_INC_G _ _) ?_
    rw [cfg_nil_R]
    refine Run.step (d_INCG_B ys0 _ _) ?_
    have := gol tr_GOL1_nb tr_GOL1_b P hP ys0 (by decide) [yG]
    simpa [succStr, encTok] using this
  | cons d t ih =>
    intro P hP
    cases d with
    | z =>
      obtain ⟨c, L', e⟩ : ∃ c L', (P ++ [yB]) = c :: L' := by cases P <;> simp
      rw [e]
      refine Run.step (d_INC_s0 c L' _) ?_
      have := goBack tr_GOL1_nb tr_GOL1_b P hP c L' (ys1 :: (enc t ++ [yG])) e.symm
      have e2 : P.reverse ++ enc (succStr (Tok.z :: t)) ++ [yG] = P.reverse ++ ys1 :: (enc t ++ [yG]) := by
        simp [succStr, enc, encTok]
      rw [e2]
      exact this
    | o =>
      obtain ⟨c, L', e⟩ : ∃ c L', (P ++ [yB]) = c :: L' := by cases P <;> simp
      rw [e]
      refine Run.step (d_INC_s1 c L' _) ?_
      have := goBack tr_GOL1_nb tr_GOL1_b P hP c L' (ysp :: (enc t ++ [yG])) e.symm
      have e2 : P.reverse ++ enc (succStr (Tok.o :: t)) ++ [yG] = P.reverse ++ ysp :: (enc t ++ [yG]) := by
        simp [succStr, enc, encTok]
      rw [e2]
      exact this
    | sc =>
      refine Run.step (d_INC_sp _ _) ?_
      have hP' : ∀ a ∈ ys0 :: P, a ≠ yB := by
        intro a ha
        rcases List.mem_cons.1 ha with h | h
        · subst h; decide
        · exact hP a h
      have := ih (ys0 :: P) hP'
      have e2 : P.reverse ++ enc (succStr (Tok.sc :: t)) ++ [yG] =
          (ys0 :: P).reverse ++ enc (succStr t) ++ [yG] := by
        simp [succStr, enc, encTok]
      rw [e2]
      exact this

/-- The first increment, from the blank tape. -/
theorem inc_run_blank :
    Run mU (cfg qINC [yB] [yB]) (cfg qCREATE0 [yB] ([ys0, yG])) := by
  refine Run.step (d_INC_B _ _) ?_
  rw [cfg_nil_R]
  refine Run.step (d_INCG_B ys0 _ _) ?_
  have := gol tr_GOL1_nb tr_GOL1_b [] (by simp) ys0 (by decide) [yG]
  simpa using this

/-- The start configuration of the machine. -/
theorem init_eq : (init : Cfg 67 17) = cfg qINC [yB] [yB] := by
  rw [← cfg_nil_L, ← cfg_nil_R]
  rfl

end ConjectureMachines.UC
