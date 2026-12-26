/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Gilbreath.Table

/-!
# Blocks and passes

A value `v` is stored as a block of `v + 1` ones; the blocks of a list are separated by one `0`, and the
tape is blank after the last one. `BW vs X` is a half tape that starts with the blocks of `vs`, each
followed by a `0`, and goes on with `X`. It serves for both sides of the head (nearest cell first).

The passes over the blocks:
* `rscan`: `r1` runs right to the end of the list and `e1` steps back onto its last cell;
* `pull`: from there `ya`, `yb` move every block one cell to the left, up to a `00`;
* `pushA`: `pA`, `pB` move every block one cell to the right, to the end of the list;
* `lwalk`, `wwalk2`: the walks back to the left, up to a `00`.
-/
namespace ConjectureMachines.Gilbreath

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The blocks of `vs` (`v + 1` ones and a `0` for each value), then `X`. -/
def BW : List ℕ → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], X => X
  | v :: vs, X => rep 1 (v + 1) ((BW vs X).cons 0)

theorem BW_nil (X : ListBlank (Fin 2)) : BW [] X = X := rfl

theorem BW_cons (v : ℕ) (vs : List ℕ) (X : ListBlank (Fin 2)) :
    BW (v :: vs) X = rep 1 (v + 1) ((BW vs X).cons 0) := rfl

theorem BW_single (v : ℕ) (X : ListBlank (Fin 2)) : BW [v] X = rep 1 (v + 1) (X.cons 0) := rfl

theorem BW_append (a b : List ℕ) (X : ListBlank (Fin 2)) : BW (a ++ b) X = BW a (BW b X) := by
  induction a with
  | nil => rfl
  | cons v a ih => rw [List.cons_append, BW_cons, BW_cons, ih]

theorem BW_snoc (a : List ℕ) (v : ℕ) (X : ListBlank (Fin 2)) :
    BW (a ++ [v]) X = BW a (rep 1 (v + 1) (X.cons 0)) := by
  rw [BW_append, BW_single]

/-! ## Sweeps -/

theorem PR_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m39 k ⟨qPR, Tape.mk' L (rep 1 k R)⟩ = some ⟨qPR, Tape.mk' (rep 1 k L) R⟩ := sweepR sPR_1 k L R

theorem RR_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m39 k ⟨qRR, Tape.mk' L (rep 1 k R)⟩ = some ⟨qRR, Tape.mk' (rep 1 k L) R⟩ := sweepR sRR_1 k L R

theorem j0_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m39 k ⟨qj0, Tape.mk' L (rep 1 k R)⟩ = some ⟨qj0, Tape.mk' (rep 1 k L) R⟩ := sweepR sj0_1 k L R

theorem r1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m39 k ⟨qr1, Tape.mk' L (rep 1 k R)⟩ = some ⟨qr1, Tape.mk' (rep 1 k L) R⟩ := sweepR sr1_1 k L R

theorem pB_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m39 k ⟨qpB, Tape.mk' L (rep 1 k R)⟩ = some ⟨qpB, Tape.mk' (rep 1 k L) R⟩ := sweepR spB_1 k L R

theorem LL_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m39 k ⟨qLL, mkL (rep 1 k L) R⟩ = some ⟨qLL, mkL L (rep 1 k R)⟩ := sweepL sLL_1 k L R

theorem h1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m39 k ⟨qh1, mkL (rep 1 k L) R⟩ = some ⟨qh1, mkL L (rep 1 k R)⟩ := sweepL sh1_1 k L R

theorem yb_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m39 k ⟨qyb, mkL (rep 1 k L) R⟩ = some ⟨qyb, mkL L (rep 1 k R)⟩ := sweepL syb_1 k L R

theorem l1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m39 k ⟨ql1, mkL (rep 1 k L) R⟩ = some ⟨ql1, mkL L (rep 1 k R)⟩ := sweepL sl1_1 k L R

theorem w1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m39 k ⟨qw1, mkL (rep 1 k L) R⟩ = some ⟨qw1, mkL L (rep 1 k R)⟩ := sweepL sw1_1 k L R

/-! ## To the end of the list -/

/-- `r1` runs over the rest of a block (`n` ones) and over the blocks `vs` to the end of the list; `r2`
sees the second `0` there and `e1` steps back: `ya` stands on the last cell of the list. -/
theorem rscan (vs : List ℕ) : ∀ (n : ℕ) (L : ListBlank (Fin 2)),
    Run m39 ⟨qr1, Tape.mk' L (rep 1 n ((BW vs B0).cons 0))⟩ ⟨qya, mkL (BW vs.reverse (rep 1 n L)) B0⟩ := by
  induction vs with
  | nil =>
    intro n L
    refine Run.sweep (r1_ones n _ _) ?_
    rw [BW_nil, mk'_cons]
    refine Run.step (sr1_0 _ _) ?_
    rw [mk'_B0]
    refine Run.step (sr2_0 _ _) ?_
    rw [mkL_cons]
    refine Run.step (se1_0 _ _) ?_
    rw [B0_cons_zero, B0_cons_zero]
    exact Run.refl _
  | cons v vs ih =>
    intro n L
    refine Run.sweep (r1_ones n _ _) ?_
    rw [mk'_cons]
    refine Run.step (sr1_0 _ _) ?_
    rw [BW_cons, rep_succ, mk'_cons]
    refine Run.step (sr2_1 _ _) ?_
    refine Run.trans (ih v _) (Run.eq ?_)
    rw [List.reverse_cons, BW_snoc, rep_succ' 1 v]

/-! ## The pull: every block one cell to the left -/

/-- `ya` on the last cell of the nearest block `w`; the blocks `w :: ws` (nearest first) stand right of a
`00`. Each block loses its last cell and gets the cell before its first one. -/
theorem pull (ws : List ℕ) : ∀ (w : ℕ) (Lc R : ListBlank (Fin 2)),
    Run m39 ⟨qya, mkL (BW (w :: ws) (Lc.cons 0)) R⟩ ⟨qh1, mkL Lc ((BW (w :: ws).reverse R).cons 0)⟩ := by
  induction ws with
  | nil =>
    intro w Lc R
    rw [BW_cons, BW_nil, rep_succ, mkL_cons]
    refine Run.step (sya_1 _ _) ?_
    refine Run.sweep (yb_ones w _ _) ?_
    rw [mkL_cons]
    refine Run.step (syb_0 _ _) ?_
    rw [mkL_cons]
    refine Run.step (sya_0 _ _) (Run.eq ?_)
    rw [List.reverse_singleton, BW_single, rep_succ]
  | cons w2 ws ih =>
    intro w Lc R
    rw [BW_cons, rep_succ, mkL_cons]
    refine Run.step (sya_1 _ _) ?_
    refine Run.sweep (yb_ones w _ _) ?_
    rw [mkL_cons]
    refine Run.step (syb_0 _ _) ?_
    refine Run.trans (ih w2 Lc _) (Run.eq ?_)
    have e : (w :: w2 :: ws).reverse = (w2 :: ws).reverse ++ [w] := List.reverse_cons
    rw [e, BW_snoc, rep_succ]

/-- The pull, with the blocks in the order of the tape. -/
theorem pull' (vs : List ℕ) (hne : vs ≠ []) (Lc R : ListBlank (Fin 2)) :
    Run m39 ⟨qya, mkL (BW vs.reverse (Lc.cons 0)) R⟩ ⟨qh1, mkL Lc ((BW vs R).cons 0)⟩ := by
  obtain ⟨w, ws, h⟩ := List.exists_cons_of_ne_nil (show vs.reverse ≠ [] by simpa using hne)
  have h2 : vs = (w :: ws).reverse := by rw [← h, List.reverse_reverse]
  rw [h]
  rw [h2]
  exact pull ws w Lc R

/-! ## The push: every block one cell to the right -/

/-- `pA` on the first cell of the blocks `vs`: each block loses its first cell and gets the cell after its
last one. At the end of the list `l1` stands on the last cell. -/
theorem pushA (vs : List ℕ) : ∀ (L : ListBlank (Fin 2)),
    Run m39 ⟨qpA, Tape.mk' L (BW vs B0)⟩ ⟨ql1, mkL (BW vs.reverse L) B0⟩ := by
  induction vs with
  | nil =>
    intro L
    rw [BW_nil, mk'_B0]
    refine Run.step (spA_0 _ _) (Run.eq ?_)
    rw [B0_cons_zero]
    rfl
  | cons v vs ih =>
    intro L
    rw [BW_cons, rep_succ, mk'_cons]
    refine Run.step (spA_1 _ _) ?_
    refine Run.sweep (pB_ones v _ _) ?_
    rw [mk'_cons]
    refine Run.step (spB_0 _ _) ?_
    refine Run.trans (ih _) (Run.eq ?_)
    rw [List.reverse_cons, BW_snoc, rep_succ]

/-! ## The walks back -/

/-- `l2` on the nearest cell left of a `0`: over the blocks `ws` to the `00`, then `h1`. -/
theorem lwalk2 (ws : List ℕ) : ∀ (us : List ℕ) (Lc : ListBlank (Fin 2)),
    Run m39 ⟨ql2, mkL (BW ws (Lc.cons 0)) ((BW us B0).cons 0)⟩
      ⟨qh1, mkL Lc (((BW (ws.reverse ++ us) B0).cons 0).cons 0)⟩ := by
  induction ws with
  | nil =>
    intro us Lc
    rw [BW_nil, mkL_cons]
    refine Run.step (sl2_0 _ _) ?_
    exact Run.refl _
  | cons w ws ih =>
    intro us Lc
    rw [BW_cons, rep_succ, mkL_cons]
    refine Run.step (sl2_1 _ _) ?_
    refine Run.sweep (l1_ones w _ _) ?_
    rw [mkL_cons]
    refine Run.step (sl1_0 _ _) ?_
    rw [← rep_succ' 1 w, ← BW_cons]
    refine Run.trans (ih (w :: us) Lc) (Run.eq ?_)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- `l1` on the last cell of the list (blocks `vs` in the order of the tape, right of a `00`): back to the
`00`, then `h1`. -/
theorem lwalk (vs : List ℕ) (hne : vs ≠ []) (Lc : ListBlank (Fin 2)) :
    Run m39 ⟨ql1, mkL (BW vs.reverse (Lc.cons 0)) B0⟩ ⟨qh1, mkL Lc (((BW vs B0).cons 0).cons 0)⟩ := by
  obtain ⟨w, ws, h⟩ := List.exists_cons_of_ne_nil (show vs.reverse ≠ [] by simpa using hne)
  have h2 : vs = ws.reverse ++ [w] := by rw [← List.reverse_cons, ← h, List.reverse_reverse]
  rw [h, BW_cons]
  refine Run.sweep (l1_ones (w + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sl1_0 _ _) ?_
  have e : rep 1 (w + 1) B0 = BW [w] B0 := by rw [BW_single, B0_cons_zero]
  rw [e]
  refine Run.trans (lwalk2 ws [w] Lc) (Run.eq ?_)
  rw [h2]

/-- `w2` on the nearest cell left of a `0`: over the blocks `ws` to the `00`, then `D`. -/
theorem wwalk2 (ws : List ℕ) : ∀ (us : List ℕ) (Lm : ListBlank (Fin 2)),
    Run m39 ⟨qw2, mkL (BW ws (Lm.cons 0)) ((BW us B0).cons 0)⟩
      ⟨qD, mkL Lm (((BW (ws.reverse ++ us) B0).cons 0).cons 0)⟩ := by
  induction ws with
  | nil =>
    intro us Lm
    rw [BW_nil, mkL_cons]
    refine Run.step (sw2_0 _ _) ?_
    exact Run.refl _
  | cons w ws ih =>
    intro us Lm
    rw [BW_cons, rep_succ, mkL_cons]
    refine Run.step (sw2_1 _ _) ?_
    refine Run.sweep (w1_ones w _ _) ?_
    rw [mkL_cons]
    refine Run.step (sw1_0 _ _) ?_
    rw [← rep_succ' 1 w, ← BW_cons]
    refine Run.trans (ih (w :: us) Lm) (Run.eq ?_)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]

end ConjectureMachines.Gilbreath
