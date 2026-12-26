/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import HardyLittlewood2.Table

/-!
# Blocks, walkers and searches

A gap `g` is stored as a block of `g + 1` ones; blocks are separated by `00`. `RW gs R` is a right half
tape that starts with the blocks of `gs`, `LW gs L` a left half tape (nearest cell first). A cursor is a
single `0` inside a block. This file has the lemmas for one walk over full blocks (the walkers `H1a..H3a`
and `H1s..H3s` to the right, the searches `AR`, `AQ`, `SR` to the left), for a block with a cursor mark
on its 2nd cell, for the counter at the right end, and for one move of a cursor.
-/
namespace ConjectureMachines.HardyLittlewood2

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-! ## Words of blocks -/

/-- Right half tape: the blocks of the gaps `gs`, each followed by `00`, then `R`. -/
def RW : List ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], R => R
  | g :: gs, R => rep 1 (g + 1) (((RW gs R).cons 0).cons 0)

/-- Left half tape, nearest cell first: for each gap `00` and then its block; then `L`. -/
def LW : List ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], L => L
  | g :: gs, L => ((rep 1 (g + 1) (LW gs L)).cons 0).cons 0

theorem RW_nil (R : ListBlank (Fin 2)) : RW [] R = R := rfl

theorem RW_cons (g : ℕ) (gs : List ℕ) (R : ListBlank (Fin 2)) :
    RW (g :: gs) R = rep 1 (g + 1) (((RW gs R).cons 0).cons 0) := rfl

theorem RW_single (g : ℕ) (R : ListBlank (Fin 2)) : RW [g] R = rep 1 (g + 1) ((R.cons 0).cons 0) := rfl

theorem LW_nil (L : ListBlank (Fin 2)) : LW [] L = L := rfl

theorem LW_cons (g : ℕ) (gs : List ℕ) (L : ListBlank (Fin 2)) :
    LW (g :: gs) L = ((rep 1 (g + 1) (LW gs L)).cons 0).cons 0 := rfl

theorem LW_single (g : ℕ) (L : ListBlank (Fin 2)) : LW [g] L = ((rep 1 (g + 1) L).cons 0).cons 0 := rfl

theorem RW_append (a b : List ℕ) (R : ListBlank (Fin 2)) : RW (a ++ b) R = RW a (RW b R) := by
  induction a with
  | nil => rfl
  | cons g a ih => rw [List.cons_append, RW_cons, RW_cons, ih]

theorem LW_append (a b : List ℕ) (L : ListBlank (Fin 2)) : LW (a ++ b) L = LW a (LW b L) := by
  induction a with
  | nil => rfl
  | cons g a ih => rw [List.cons_append, LW_cons, LW_cons, ih]

theorem head_cons' (a : Fin 2) (L : ListBlank (Fin 2)) : (L.cons a).head = a := ListBlank.head_cons a L

theorem LW_head (hs : List ℕ) (L : ListBlank (Fin 2)) (h : L.head = 0) : (LW hs L).head = 0 := by
  cases hs with
  | nil => exact h
  | cons g hs => rw [LW_cons]; exact head_cons' 0 _

/-- A block with its cursor mark on the 2nd cell, `1 0 1^(b+1)`, and its `00` (the gap is `b + 2`). -/
def MB (b : ℕ) (R : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ((rep 1 (b + 1) ((R.cons 0).cons 0)).cons 0).cons 1

/-- The same block seen from its right (nearest cell first): `00`, `b + 1` ones, the mark, the first cell. -/
def MBL (b : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ((rep 1 (b + 1) ((L.cons 1).cons 0)).cons 0).cons 0

/-- The end of the tape: the second `00` and the counter of `e` cells. -/
def ER (e : ℕ) : ListBlank (Fin 2) := ((rep 1 e B0).cons 0).cons 0

theorem ER_zero : ER 0 = B0 := by
  unfold ER
  rw [rep_zero, B0_cons_zero, B0_cons_zero]

theorem MBL_head (b : ℕ) (L : ListBlank (Fin 2)) : (MBL b L).head = 0 := head_cons' 0 _

/-! ## Sweeps -/

theorem H1a_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m50 k ⟨qH1a, Tape.mk' L (rep 1 k R)⟩ = some ⟨qH1a, Tape.mk' (rep 1 k L) R⟩ := sweepR sH1a_1 k L R

theorem H1s_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m50 k ⟨qH1s, Tape.mk' L (rep 1 k R)⟩ = some ⟨qH1s, Tape.mk' (rep 1 k L) R⟩ := sweepR sH1s_1 k L R

theorem Xa_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m50 k ⟨qXa, Tape.mk' L (rep 1 k R)⟩ = some ⟨qXa, Tape.mk' (rep 1 k L) R⟩ := sweepR sXa_1 k L R

theorem Xs_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m50 k ⟨qXs, Tape.mk' L (rep 1 k R)⟩ = some ⟨qXs, Tape.mk' (rep 1 k L) R⟩ := sweepR sXs_1 k L R

theorem PR_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m50 k ⟨qPR, Tape.mk' L (rep 1 k R)⟩ = some ⟨qPR, Tape.mk' (rep 1 k L) R⟩ := sweepR sPR_1 k L R

theorem RR_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m50 k ⟨qRR, Tape.mk' L (rep 1 k R)⟩ = some ⟨qRR, Tape.mk' (rep 1 k L) R⟩ := sweepR sRR_1 k L R

theorem LL_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m50 k ⟨qLL, mkL (rep 1 k L) R⟩ = some ⟨qLL, mkL L (rep 1 k R)⟩ := sweepL sLL_1 k L R

theorem AR1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m50 k ⟨qAR1, mkL (rep 1 k L) R⟩ = some ⟨qAR1, mkL L (rep 1 k R)⟩ := sweepL sAR1_1 k L R

theorem AQ1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m50 k ⟨qAQ1, mkL (rep 1 k L) R⟩ = some ⟨qAQ1, mkL L (rep 1 k R)⟩ := sweepL sAQ1_1 k L R

theorem SR1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m50 k ⟨qSR1, mkL (rep 1 k L) R⟩ = some ⟨qSR1, mkL L (rep 1 k R)⟩ := sweepL sSR1_1 k L R

/-! ## The walkers, to the right -/

/-- `H1a` runs over the rest of a block and its `00`. -/
theorem H1a_block (k : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qH1a, Tape.mk' L (rep 1 k ((R.cons 0).cons 0))⟩
      ⟨qH3a, Tape.mk' (((rep 1 k L).cons 0).cons 0) R⟩ := by
  refine Run.sweep (H1a_ones k _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH1a_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH2a_0 _ _) ?_
  exact Run.refl _

/-- `H1s` runs over the rest of a block and its `00`. -/
theorem H1s_block (k : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qH1s, Tape.mk' L (rep 1 k ((R.cons 0).cons 0))⟩
      ⟨qH3s, Tape.mk' (((rep 1 k L).cons 0).cons 0) R⟩ := by
  refine Run.sweep (H1s_ones k _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH1s_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH2s_0 _ _) ?_
  exact Run.refl _

/-- The walker of kind `a` crosses full blocks. -/
theorem walkA (gs : List ℕ) : ∀ (L R : ListBlank (Fin 2)),
    Run m50 ⟨qH3a, Tape.mk' L (RW gs R)⟩ ⟨qH3a, Tape.mk' (LW gs.reverse L) R⟩ := by
  induction gs with
  | nil => intro L R; exact Run.refl _
  | cons g gs ih =>
    intro L R
    rw [RW_cons, rep_succ, mk'_cons]
    refine Run.step (sH3a_1 _ _) ?_
    refine Run.trans (H1a_block g _ _) ?_
    refine Run.trans (ih _ _) (Run.eq ?_)
    rw [List.reverse_cons, LW_append, LW_single, rep_succ']

/-- The walker of kind `s` crosses full blocks (it looks at the 2nd cell of each). -/
theorem walkS (gs : List ℕ) (h : ∀ g ∈ gs, 1 ≤ g) : ∀ (L R : ListBlank (Fin 2)),
    Run m50 ⟨qH3s, Tape.mk' L (RW gs R)⟩ ⟨qH3s, Tape.mk' (LW gs.reverse L) R⟩ := by
  induction gs with
  | nil => intro L R; exact Run.refl _
  | cons g gs ih =>
    intro L R
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by have := h g (List.mem_cons_self ..); omega⟩
    rw [RW_cons, rep_succ, mk'_cons]
    refine Run.step (sH3s_1 _ _) ?_
    rw [rep_succ, mk'_cons]
    refine Run.step (sH2a_1 _ _) ?_
    refine Run.trans (H1s_block g' _ _) ?_
    refine Run.trans (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _ _) (Run.eq ?_)
    rw [List.reverse_cons, LW_append, LW_single, rep_succ', rep_succ']

/-- Kind `a` meets a block with a mark on its 2nd cell: it goes on as kind `s`. -/
theorem passA_mark (b : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qH3a, Tape.mk' L (MB b R)⟩ ⟨qH3s, Tape.mk' (MBL b L) R⟩ := by
  unfold MB MBL
  rw [mk'_cons]
  refine Run.step (sH3a_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH1a_0 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sH2a_1 _ _) ?_
  refine Run.trans (H1s_block b _ _) (Run.eq ?_)
  rw [rep_succ']

/-- Kind `s` meets a block with a mark on its 2nd cell: it goes on as kind `a`. -/
theorem passS_mark (b : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qH3s, Tape.mk' L (MB b R)⟩ ⟨qH3a, Tape.mk' (MBL b L) R⟩ := by
  unfold MB MBL
  rw [mk'_cons]
  refine Run.step (sH3s_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH2a_0 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sH3a_1 _ _) ?_
  refine Run.trans (H1a_block b _ _) (Run.eq ?_)
  rw [rep_succ']

/-! ## The counter -/

/-- An add trip at the counter: one more cell, and `AR1` starts back. -/
theorem addEnd (e : ℕ) (L : ListBlank (Fin 2)) :
    Run m50 ⟨qH3a, Tape.mk' L (ER (e + 1))⟩ ⟨qAR1, mkL (rep 1 (e + 1) ((L.cons 0).cons 0)) (B0.cons 1)⟩ := by
  unfold ER
  rw [mk'_cons]
  refine Run.step (sH3a_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH4a_0 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sH5a_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sBn1_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBn2_0 _ _) ?_
  refine Run.sweep (Xa_ones e _ _) ?_
  rw [mk'_B0]
  refine Run.step (sXa_0 _ _) (Run.eq ?_)
  rw [rep_succ']

/-- A sub trip at a counter of at least two cells: one cell less, and `SR1` starts back. -/
theorem subEnd (e : ℕ) (L : ListBlank (Fin 2)) :
    Run m50 ⟨qH3s, Tape.mk' L (ER (e + 2))⟩ ⟨qSR1, mkL (rep 1 e ((L.cons 0).cons 0)) (B0.cons 1)⟩ := by
  unfold ER
  rw [mk'_cons]
  refine Run.step (sH3s_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH4s_0 _ _) ?_
  refine Run.sweep (Xs_ones (e + 2) _ _) ?_
  rw [mk'_B0]
  refine Run.step (sXs_0 _ _) ?_
  rw [rep_succ, mkL_cons]
  refine Run.step (sYs_1 _ _) ?_
  rw [rep_succ, mkL_cons]
  refine Run.step (sZs_1 _ _) (Run.eq ?_)
  rw [B0_cons_zero, B0_cons_zero]

/-- A sub trip at a counter of one cell: the machine reaches its halting cell (`Zs` reading `0`). -/
theorem subHalt (L : ListBlank (Fin 2)) :
    Run m50 ⟨qH3s, Tape.mk' L (ER 1)⟩ ⟨qZs, ⟨0, L.cons 0, (B0.cons 0).cons 0⟩⟩ := by
  unfold ER
  rw [mk'_cons]
  refine Run.step (sH3s_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH4s_0 _ _) ?_
  refine Run.sweep (Xs_ones 1 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sXs_0 _ _) ?_
  rw [rep_succ, rep_zero, mkL_cons]
  refine Run.step (sYs_1 _ _) ?_
  rw [mkL_cons]
  exact Run.refl _

/-- The first trip of a check, at the empty counter: one cell is written, and `AQ1` starts back. -/
theorem firstEnd (L : ListBlank (Fin 2)) :
    Run m50 ⟨qH3s, Tape.mk' L (ER 0)⟩ ⟨qAQ1, mkL ((L.cons 0).cons 0) (B0.cons 1)⟩ := by
  unfold ER
  rw [rep_zero, mk'_cons]
  refine Run.step (sH3s_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH4s_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sXs_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sYs_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sp4_0 _ _) ?_
  exact Run.refl _

/-! ## The searches, to the left -/

theorem AR_back (k : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qAR1, mkL (rep 1 k ((L.cons 0).cons 0)) R⟩ ⟨qAR1, mkL L (((rep 1 k R).cons 0).cons 0)⟩ := by
  refine Run.sweep (AR1_ones k _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAR1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAR2_0 _ _) ?_
  exact Run.refl _

theorem AQ_back (k : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qAQ1, mkL (rep 1 k ((L.cons 0).cons 0)) R⟩ ⟨qAQ1, mkL L (((rep 1 k R).cons 0).cons 0)⟩ := by
  refine Run.sweep (AQ1_ones k _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAQ1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAQ2_0 _ _) ?_
  exact Run.refl _

theorem SR_back (k : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qSR1, mkL (rep 1 k ((L.cons 0).cons 0)) R⟩ ⟨qSR1, mkL L (((rep 1 k R).cons 0).cons 0)⟩ := by
  refine Run.sweep (SR1_ones k _ _) ?_
  rw [mkL_cons]
  refine Run.step (sSR1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sSR2_0 _ _) ?_
  exact Run.refl _

/-- `AR` crosses full blocks to the left. -/
theorem searchAR (hs : List ℕ) : ∀ (L R : ListBlank (Fin 2)),
    Run m50 ⟨qAR1, mkL (LW hs L) R⟩ ⟨qAR1, mkL L (RW hs.reverse R)⟩ := by
  induction hs with
  | nil => intro L R; exact Run.refl _
  | cons g hs ih =>
    intro L R
    rw [LW_cons, mkL_cons]
    refine Run.step (sAR1_0 _ _) ?_
    rw [mkL_cons]
    refine Run.step (sAR2_0 _ _) ?_
    refine Run.sweep (AR1_ones (g + 1) _ _) ?_
    refine Run.trans (ih _ _) (Run.eq ?_)
    rw [List.reverse_cons, RW_append, RW_single]

/-- `AQ` crosses full blocks to the left. -/
theorem searchAQ (hs : List ℕ) : ∀ (L R : ListBlank (Fin 2)),
    Run m50 ⟨qAQ1, mkL (LW hs L) R⟩ ⟨qAQ1, mkL L (RW hs.reverse R)⟩ := by
  induction hs with
  | nil => intro L R; exact Run.refl _
  | cons g hs ih =>
    intro L R
    rw [LW_cons, mkL_cons]
    refine Run.step (sAQ1_0 _ _) ?_
    rw [mkL_cons]
    refine Run.step (sAQ2_0 _ _) ?_
    refine Run.sweep (AQ1_ones (g + 1) _ _) ?_
    refine Run.trans (ih _ _) (Run.eq ?_)
    rw [List.reverse_cons, RW_append, RW_single]

/-- `SR` crosses full blocks to the left. -/
theorem searchSR (hs : List ℕ) : ∀ (L R : ListBlank (Fin 2)),
    Run m50 ⟨qSR1, mkL (LW hs L) R⟩ ⟨qSR1, mkL L (RW hs.reverse R)⟩ := by
  induction hs with
  | nil => intro L R; exact Run.refl _
  | cons g hs ih =>
    intro L R
    rw [LW_cons, mkL_cons]
    refine Run.step (sSR1_0 _ _) ?_
    rw [mkL_cons]
    refine Run.step (sSR2_0 _ _) ?_
    refine Run.sweep (SR1_ones (g + 1) _ _) ?_
    refine Run.trans (ih _ _) (Run.eq ?_)
    rw [List.reverse_cons, RW_append, RW_single]

/-- `AR` meets the block of the bottom cursor (mark on its 2nd cell): it steps around the mark through
`Bn1`, `Bn2`, `Bn3` and goes on as `AQ`. The cell left of the block is a `0`. -/
theorem AR_mark (b : ℕ) (L R : ListBlank (Fin 2)) (hL : L.head = 0) :
    Run m50 ⟨qAR1, mkL (MBL b L) R⟩ ⟨qAQ1, mkL L (MB b R)⟩ := by
  have hL' : L.tail.cons 0 = L := by rw [← hL]; exact ListBlank.cons_head_tail L
  unfold MBL MB
  rw [mkL_cons]
  refine Run.step (sAR1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAR2_0 _ _) ?_
  refine Run.sweep (AR1_ones (b + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAR1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAR2_1 _ _) ?_
  show Run m50 ⟨qBn1, ⟨L.head, L.tail, _⟩⟩ _
  rw [hL]
  refine Run.step (sBn1_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBn2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBn3_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAQ1_1 _ _) (Run.eq ?_)
  rw [hL']

/-- `AQ` reaches the block of a cursor from the right and stops on its mark, as `Tf`. -/
theorem AQ_top (a b : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qAQ1, mkL (((rep 1 b ((rep 1 (a + 1) L).cons 0)).cons 0).cons 0) R⟩
      ⟨qTf, ⟨0, rep 1 (a + 1) L, rep 1 b ((R.cons 0).cons 0)⟩⟩ := by
  rw [mkL_cons]
  refine Run.step (sAQ1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAQ2_0 _ _) ?_
  refine Run.sweep (AQ1_ones b _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAQ1_0 _ _) ?_
  rw [rep_succ, mkL_cons]
  refine Run.step (sAQ2_1 _ _) ?_
  rw [mk'_cons]
  exact Run.refl _

/-- `SR` reaches the block of the bottom cursor from the right and stops on its mark, as `Bf`. -/
theorem SR_bot (a b : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qSR1, mkL (((rep 1 b ((rep 1 (a + 1) L).cons 0)).cons 0).cons 0) R⟩
      ⟨qBf, ⟨0, rep 1 (a + 1) L, rep 1 b ((R.cons 0).cons 0)⟩⟩ := by
  rw [mkL_cons]
  refine Run.step (sSR1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sSR2_0 _ _) ?_
  refine Run.sweep (SR1_ones b _ _) ?_
  rw [mkL_cons]
  refine Run.step (sSR1_0 _ _) ?_
  rw [rep_succ, mkL_cons]
  refine Run.step (sSR2_1 _ _) ?_
  rw [mk'_cons]
  exact Run.refl _

/-! ## One move of a cursor -/

/-- A step inside the block: the mark moves one cell right and a trip of kind `s` starts. -/
theorem Tf_in (a b : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qTf, ⟨0, rep 1 a L, rep 1 (b + 2) R⟩⟩
      ⟨qH1s, Tape.mk' ((rep 1 (a + 1) L).cons 0) (rep 1 (b + 1) R)⟩ := by
  refine Run.step (sTf_0 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sTa_1 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sBb_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sBc_1 _ _) ?_
  exact Run.refl _

theorem Bf_in (a b : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qBf, ⟨0, rep 1 a L, rep 1 (b + 2) R⟩⟩
      ⟨qH1s, Tape.mk' ((rep 1 (a + 1) L).cons 0) (rep 1 (b + 1) R)⟩ := by
  refine Run.step (sBf_0 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sBa_1 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sBb_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sBc_1 _ _) ?_
  exact Run.refl _

/-- A crossing: the mark goes to the 2nd cell of the next block and a trip of kind `a` starts. -/
theorem Tf_x (a g : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qTf, ⟨0, rep 1 a L, (((rep 1 (g + 2) R).cons 0).cons 0).cons 1⟩⟩
      ⟨qH1a, Tape.mk' (((((rep 1 (a + 2) L).cons 0).cons 0).cons 1).cons 0) (rep 1 g R)⟩ := by
  refine Run.step (sTf_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sTa_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBb_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBn1_0 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sBn2_1 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sBn3_1 _ _) ?_
  exact Run.refl _

theorem Bf_x (a g : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qBf, ⟨0, rep 1 a L, (((rep 1 (g + 2) R).cons 0).cons 0).cons 1⟩⟩
      ⟨qH1a, Tape.mk' (((((rep 1 (a + 2) L).cons 0).cons 0).cons 1).cons 0) (rep 1 g R)⟩ := by
  refine Run.step (sBf_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBa_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBb_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBn1_0 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sBn2_1 _ _) ?_
  rw [rep_succ, mk'_cons]
  refine Run.step (sBn3_1 _ _) ?_
  exact Run.refl _

/-- The bottom cursor leaves the last block: the counter becomes the new last block (two more cells),
and `AR1` starts back. -/
theorem Bf_end (a e : ℕ) (L : ListBlank (Fin 2)) :
    Run m50 ⟨qBf, ⟨0, rep 1 a L, (((ER e).cons 0).cons 0).cons 1⟩⟩
      ⟨qAR1, mkL (((rep 1 (a + 2) L).cons 0).cons 0) (rep 1 (e + 2) B0)⟩ := by
  unfold ER
  refine Run.step (sBf_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBa_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBb_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBn1_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sBn2_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sXa_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAR1_1 _ _) ?_
  exact Run.refl _

/-- The end of a check: `AQ` finds no mark, crosses the `000` and meets `M`; `Tf`, `Ta` and `E1` hand
over to the test of the next number. -/
theorem endTail (m : ℕ) (R : ListBlank (Fin 2)) :
    Run m50 ⟨qAQ1, mkL ((((rep 1 (m + 1) B0).cons 0).cons 0).cons 0) R⟩
      ⟨qD, ⟨1, rep 1 m B0, ((R.cons 0).cons 0).cons 0⟩⟩ := by
  rw [mkL_cons]
  refine Run.step (sAQ1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAQ2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sAQ1_0 _ _) ?_
  rw [rep_succ, mkL_cons]
  refine Run.step (sAQ2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sTf_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sTa_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sE1_1 _ _) ?_
  rw [mkL_cons]
  exact Run.refl _

end ConjectureMachines.HardyLittlewood2
