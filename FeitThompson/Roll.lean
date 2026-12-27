/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.Go
import Mathlib.Tactic

/-!
# The free roll

Tape `L [Z: z + 1 ones] [n zeros] 1 W`. The block `Z` rolls to the right, `z + 2` cells per lap: every
cell taken from its left end is put after its right end, one zero further. After each cell the two cells
ahead are looked at. If the first of them holds a `1` the machine halts; if the second one does, the roll
ends in state `q1`. So the machine halts exactly if `n = 2 (mod z + 2)`.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-! ## Sweeps -/

theorem FG_zeros (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qFG, Tape.mk' L (rep 0 k R)⟩ = some ⟨qFG, Tape.mk' (rep 0 k L) R⟩ := sweepR sFG_0 k L R

theorem FB_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qFB, Tape.mk' L (rep 1 k R)⟩ = some ⟨qFB, Tape.mk' (rep 1 k L) R⟩ := sweepR sFB_1 k L R

theorem FC_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qFC, Tape.mk' L (rep 1 k R)⟩ = some ⟨qFC, Tape.mk' (rep 1 k L) R⟩ := sweepR sFC_1 k L R

theorem R1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qR1, mkL (rep 1 k L) R⟩ = some ⟨qR1, mkL L (rep 1 k R)⟩ := sweepL sR1_1 k L R

theorem R3_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qR3, mkL (rep 1 k L) R⟩ = some ⟨qR3, mkL L (rep 1 k R)⟩ := sweepL sR3_1 k L R

/-! ## One cell -/

/-- From `FG` on the first cell of the left part to `R1` on the gap, when the two cells ahead are `0`. -/
theorem fr_fwd (i j : ℕ) (L Y : ListBlank (Fin 2)) :
    Run m97 ⟨qFG, Tape.mk' L (rep 1 (i + 1) ((rep 1 j (((Y.cons 0).cons 0).cons 0)).cons 0))⟩
      ⟨qR2, mkL (rep 1 i (L.cons 0)) ((rep 1 (j + 1) ((Y.cons 0).cons 0)).cons 0)⟩ := by
  rw [rep_succ 1 i, mk'_cons]
  refine Run.step (sFG_1 _ _) ?_
  refine Run.sweep (FB_ones i _ _) ?_
  rw [mk'_cons]
  refine Run.step (sFB_0 _ _) ?_
  refine Run.sweep (FC_ones j _ _) ?_
  rw [mk'_cons]
  refine Run.step (sFC_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sP_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sP2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sPB_0 _ _) ?_
  have e : (rep 1 j ((rep 1 i (L.cons 0)).cons 0)).cons 1 = rep 1 (j + 1) ((rep 1 i (L.cons 0)).cons 0) := rfl
  rw [e]
  refine Run.sweep (R1_ones (j + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sR1_0 _ _) ?_
  exact Run.refl _

/-- One cell goes over; the left part is not empty afterwards. -/
theorem fr_cell (i j : ℕ) (L Y : ListBlank (Fin 2)) :
    Run m97 ⟨qFG, Tape.mk' L (rep 1 (i + 1 + 1) ((rep 1 j (((Y.cons 0).cons 0).cons 0)).cons 0))⟩
      ⟨qFG, Tape.mk' (L.cons 0) (rep 1 (i + 1) ((rep 1 (j + 1) ((Y.cons 0).cons 0)).cons 0))⟩ := by
  refine Run.trans (fr_fwd (i + 1) j L Y) ?_
  rw [rep_succ 1 i, mkL_cons]
  refine Run.step (sR2_1 _ _) ?_
  refine Run.sweep (R3_ones i _ _) ?_
  rw [mkL_cons]
  refine Run.step (sR3_0 _ _) (Run.eq ?_)
  rw [rep_succ' 1 i]

/-- The last cell of the left part goes over: the right part is the new block. -/
theorem fr_last (j : ℕ) (L Y : ListBlank (Fin 2)) :
    Run m97 ⟨qFG, Tape.mk' L (rep 1 1 ((rep 1 j (((Y.cons 0).cons 0).cons 0)).cons 0))⟩
      ⟨qFG, Tape.mk' ((L.cons 0).cons 0) (rep 1 (j + 1) ((Y.cons 0).cons 0))⟩ := by
  refine Run.trans (fr_fwd 0 j L Y) ?_
  rw [rep_zero, mkL_cons]
  refine Run.step (sR2_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sFG_0 _ _) ?_
  exact Run.refl _

/-- `k` cells go over. -/
theorem fr_cells (k : ℕ) : ∀ (i j : ℕ) (L Y : ListBlank (Fin 2)),
    Run m97 ⟨qFG, Tape.mk' L (rep 1 (i + 1 + k) ((rep 1 j (rep 0 (k + 2) Y)).cons 0))⟩
      ⟨qFG, Tape.mk' (rep 0 k L) (rep 1 (i + 1) ((rep 1 (j + k) (rep 0 2 Y)).cons 0))⟩ := by
  induction k with
  | zero => intro i j L Y; exact Run.refl _
  | succ k ih =>
    intro i j L Y
    have h := fr_cell (i + k) j L (rep 0 k Y)
    have e1 : ((((rep 0 k Y).cons 0).cons 0).cons 0) = rep 0 (k + 1 + 2) Y := rfl
    have e2 : (((rep 0 k Y).cons 0).cons 0) = rep 0 (k + 2) Y := rfl
    rw [e1, e2, show i + k + 1 + 1 = i + 1 + (k + 1) by omega, show i + k + 1 = i + 1 + k by omega] at h
    refine Run.trans h ?_
    refine Run.trans (ih i (j + 1) (L.cons 0) Y) (Run.eq ?_)
    rw [rep_succ' 0 k L, show j + (k + 1) = j + 1 + k by omega]

/-! ## Laps -/

/-- `FG` on the first cell of the block (`z + 1` ones), `n` zeros after the block, then `W`. -/
def frcfg (z n : ℕ) (L W : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qFG, Tape.mk' L (rep 1 (z + 1) (rep 0 n W))⟩

/-- A whole lap, when there are at least `z + 4` zeros ahead. -/
theorem fr_lap (z n : ℕ) (L W : ListBlank (Fin 2)) :
    Run m97 (frcfg z (n + (z + 2) + 2) L W) (frcfg z (n + 2) (rep 0 (z + 2) L) W) := by
  unfold frcfg
  have h := fr_cells z 0 0 L (rep 0 (n + 1) W)
  have e1 : (rep 1 0 (rep 0 (z + 2) (rep 0 (n + 1) W))).cons 0 = rep 0 (n + (z + 2) + 2) W := by
    rw [rep_zero, ← rep_add, show z + 2 + (n + 1) = n + (z + 2) + 1 by omega]
    rfl
  have e2 : rep 0 2 (rep 0 (n + 1) W) = (((rep 0 n W).cons 0).cons 0).cons 0 := rfl
  rw [e1, e2, show 0 + 1 + z = z + 1 by omega] at h
  refine Run.trans h ?_
  refine Run.trans (fr_last (0 + z) _ _) (Run.eq ?_)
  have e3 : ((rep 0 z L).cons 0).cons 0 = rep 0 (z + 2) L := rfl
  have e4 : ((rep 0 n W).cons 0).cons 0 = rep 0 (n + 2) W := rfl
  rw [e3, e4, show 0 + z + 1 = z + 1 by omega]

theorem fr_laps (z n : ℕ) (W : ListBlank (Fin 2)) (k : ℕ) : ∀ L,
    Run m97 (frcfg z (n + 2 + k * (z + 2)) L W) (frcfg z (n + 2) (rep 0 (k * (z + 2)) L) W) := by
  induction k with
  | zero => intro L; exact Run.eq (by simp [rep_zero])
  | succ k ih =>
    intro L
    have h := fr_lap z (n + k * (z + 2)) L W
    have a1 : n + k * (z + 2) + (z + 2) + 2 = n + 2 + (k + 1) * (z + 2) := by ring
    have a2 : n + k * (z + 2) + 2 = n + 2 + k * (z + 2) := by ring
    rw [a1, a2] at h
    refine Run.trans h ?_
    refine Run.trans (ih _) (Run.eq ?_)
    rw [← rep_add, show k * (z + 2) + (z + 2) = (k + 1) * (z + 2) by ring]

/-! ## The two ends -/

/-- Two zeros ahead: the machine reaches its halting cell (`P` reading `1`). -/
theorem fr_hit (z : ℕ) (L W : ListBlank (Fin 2)) :
    ∃ c, Run m97 (frcfg z 2 L (W.cons 1)) c ∧ c.state = qP ∧ c.tape.head = 1 := by
  refine ⟨⟨qP, ⟨1, ((rep 1 z (L.cons 0)).cons 0).cons 1, W⟩⟩, ?_, rfl, rfl⟩
  unfold frcfg
  rw [rep_succ 1 z, mk'_cons]
  refine Run.step (sFG_1 _ _) ?_
  refine Run.sweep (FB_ones z _ _) ?_
  have e : rep 0 2 (W.cons 1) = ((W.cons 1).cons 0).cons 0 := rfl
  rw [e, mk'_cons]
  refine Run.step (sFB_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sFC_0 _ _) ?_
  rw [mk'_cons]
  exact Run.refl _

/-- `s + 3` zeros ahead with `s ≤ z`: after `s + 1` cells the roll ends in `q1`, one cell into `W`. -/
theorem fr_miss (i s : ℕ) (L W : ListBlank (Fin 2)) :
    Run m97 (frcfg (i + s) (s + 3) L (W.cons 1))
      ⟨qq1, Tape.mk' (((rep 1 (s + 1) ((rep 1 i (rep 0 (s + 1) L)).cons 0)).cons 0).cons 1) W⟩ := by
  unfold frcfg
  have h := fr_cells s i 0 L (W.cons 1)
  have e1 : (rep 1 0 (rep 0 (s + 2) (W.cons 1))).cons 0 = rep 0 (s + 3) (W.cons 1) := rfl
  rw [e1, show i + 1 + s = i + s + 1 by omega] at h
  refine Run.trans h ?_
  rw [rep_succ 1 i, mk'_cons]
  refine Run.step (sFG_1 _ _) ?_
  refine Run.sweep (FB_ones i _ _) ?_
  rw [mk'_cons]
  refine Run.step (sFB_0 _ _) ?_
  refine Run.sweep (FC_ones (0 + s) _ _) ?_
  have e2 : rep 0 2 (W.cons 1) = ((W.cons 1).cons 0).cons 0 := rfl
  rw [e2, mk'_cons]
  refine Run.step (sFC_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sP_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sP2_1 _ _) (Run.eq ?_)
  rw [show 0 + s = s by omega]
  rfl

/-- The entry: `d` on the last cell of the block. -/
theorem fr_entry (z : ℕ) (L R : ListBlank (Fin 2)) :
    Run m97 ⟨qd, mkL (rep 1 (z + 1) (L.cons 0)) R⟩ ⟨qFG, Tape.mk' (L.cons 0) (rep 1 (z + 1) R)⟩ := by
  rw [rep_succ 1 z, mkL_cons]
  refine Run.step (sd_1 _ _) ?_
  refine Run.sweep (R3_ones z _ _) ?_
  rw [mkL_cons]
  refine Run.step (sR3_0 _ _) (Run.eq ?_)
  rw [rep_succ' 1 z]

end ConjectureMachines.FeitThompson
