/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.PassA

/-!
# The supply of the second Horner run

After the first run `d` stands next to the post, with `z + 4` zeros and `B` (`b + 1` cells) to its right.

* `d`, `z0`, `zb`, `z1`, `z2` write two cells next to the post (with the post: the pattern `111`), leave a
  zero, and fill the zeros but the last one: the block `Z` has `z + 1` cells.
* `p2 … p5` write a seed and the first cell of a new block behind `B`.
* `n1 … n3` go back to the left and set the cell `p` after `L`; the copy loop takes the cells of `L` from
  the fifth on: the new block has `k + 1` cells.
* `u`, `r2`, `r3` go to its first cell: the second Horner loop starts, with `B` as the block that is used
  up.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-! ## Sweeps -/

theorem z1_zeros (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qz1, Tape.mk' L (rep 0 k R)⟩ = some ⟨qz1, Tape.mk' (rep 1 k L) R⟩ := sweepR sz1_0 k L R

theorem p2_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qp2, Tape.mk' L (rep 1 k R)⟩ = some ⟨qp2, Tape.mk' (rep 1 k L) R⟩ := sweepR sp2_1 k L R

theorem n1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qn1, mkL (rep 1 k L) R⟩ = some ⟨qn1, mkL L (rep 1 k R)⟩ := sweepL sn1_1 k L R

theorem n3_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qn3, mkL (rep 1 k L) R⟩ = some ⟨qn3, mkL L (rep 1 k R)⟩ := sweepL sn3_1 k L R

/-! ## The steps -/

/-- The pattern cells and the block `Z`. -/
theorem b_fill (z b : ℕ) (Lr : ListBlank (Fin 2)) :
    Run m97 ⟨qd, mkL ((Lr.cons 1).cons 0) (rep 0 (z + 4) (rep 1 (b + 1) B0))⟩
      ⟨qp2, Tape.mk' ((rep 1 (z + 1) ((((Lr.cons 1).cons 1).cons 1).cons 0)).cons 0) (rep 1 (b + 1) B0)⟩ := by
  rw [mkL_cons]
  refine Run.step (sd_0 _ _) ?_
  show Run m97 ⟨qz0, Tape.mk' _ (((rep 0 (z + 2) (rep 1 (b + 1) B0)).cons 0).cons 0)⟩ _
  rw [mk'_cons]
  refine Run.step (sz0_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (szb_0 _ _) ?_
  refine Run.sweep (z1_zeros (z + 2) _ _) ?_
  rw [rep_succ 1 b, mk'_cons]
  refine Run.step (sz1_1 _ _) ?_
  rw [rep_succ 1 (z + 1), mkL_cons]
  refine Run.step (sz2_1 _ _) ?_
  exact Run.refl _

/-- The seed and the first cell of the new block. -/
theorem b_plant (b : ℕ) (Lq : ListBlank (Fin 2)) :
    Run m97 ⟨qp2, Tape.mk' Lq (rep 1 (b + 1) B0)⟩
      ⟨qn1, mkL ((((rep 1 (b + 1) Lq).cons 0).cons 1).cons 0) (B0.cons 1)⟩ := by
  refine Run.sweep (p2_ones (b + 1) _ _) ?_
  rw [mk'_B0]
  refine Run.step (sp2_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sp3_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sp4_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sp5_0 _ _) ?_
  exact Run.refl _

/-- Back to the left: `p` is set and `x1` stands on the first cell of `L`. -/
theorem b_nrun (k r z b : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 ⟨qn1, mkL ((((rep 1 (b + 1) ((rep 1 (z + 1)
        (((((regL k r X).cons 1).cons 1).cons 1).cons 0)).cons 0)).cons 0).cons 1).cons 0) (B0.cons 1)⟩
      ⟨qx1, Tape.mk' (((rep 1 (r + 1) ((X.cons 0).cons 0)).cons 0).cons 0)
        (rep 1 (k + 4) ((BW ([2, z, b, 0] ++ [0]) B0).cons 0))⟩ := by
  rw [mkL_cons]
  refine Run.step (sn1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sn2_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sn1_0 _ _) ?_
  rw [rep_succ 1 b, mkL_cons]
  refine Run.step (sn2_1 _ _) ?_
  refine Run.sweep (n1_ones b _ _) ?_
  rw [mkL_cons]
  refine Run.step (sn1_0 _ _) ?_
  rw [rep_succ 1 z, mkL_cons]
  refine Run.step (sn2_1 _ _) ?_
  refine Run.sweep (n1_ones z _ _) ?_
  rw [mkL_cons]
  refine Run.step (sn1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sn2_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sn1_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sn1_1 _ _) ?_
  unfold regL
  rw [mkL_cons]
  refine Run.step (sn1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sn2_0 _ _) ?_
  refine Run.sweep (n3_ones (k + 3) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sn3_0 _ _) (Run.eq ?_)
  simp only [List.cons_append, List.nil_append, BW_cons, BW_nil, B0_cons_zero]
  rw [← rep_succ' 1 (k + 3), ← rep_succ' 1 z, ← rep_succ' 1 b]
  rfl

/-- The cells of `L` from the fifth on go to the last block of the chain. -/
theorem l_copy (k r w : ℕ) (us : List ℕ) (X : ListBlank (Fin 2)) :
    Run m97 ⟨qx1, Tape.mk' (((rep 1 (r + 1) ((X.cons 0).cons 0)).cons 0).cons 0)
        (rep 1 (k + 4) ((BW (us ++ [w]) B0).cons 0))⟩
      ⟨qx1, Tape.mk' (regL k r X) (BW (us ++ [w + k]) B0)⟩ := by
  show Run m97 ⟨qx1, Tape.mk' _ (((((rep 1 k ((BW (us ++ [w]) B0).cons 0)).cons 1).cons 1).cons 1).cons 1)⟩ _
  rw [mk'_cons]
  refine Run.step (sx1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx3_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx4_1 _ _) ?_
  refine Run.trans (copy k 2 w us (rep 1 (r + 1) ((X.cons 0).cons 0))) (Run.eq ?_)
  rw [show 2 + 1 + k = k + 3 by omega]
  rfl

/-- Over the pattern, `Z`, `B` and the seed to the first cell of the new block (`w + 1` cells). -/
theorem b_torun (z b w : ℕ) (Lr : ListBlank (Fin 2)) :
    Run m97 ⟨qx1, Tape.mk' Lr (BW ([2, z, b, 0] ++ [w]) B0)⟩
      (gcfg w 1 1 (rep 1 (b + 1) ((rep 1 (z + 1) ((((Lr.cons 1).cons 1).cons 1).cons 0)).cons 0))) := by
  show Run m97 ⟨qx1, Tape.mk' Lr (((((rep 1 (z + 1) ((rep 1 (b + 1)
    ((((rep 1 (w + 1) (B0.cons 0)).cons 0).cons 1).cons 0)).cons 0)).cons 0).cons 1).cons 1).cons 1)⟩ _
  rw [mk'_cons]
  refine Run.step (sx1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx3_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx4_0 _ _) ?_
  refine Run.sweep (u_ones (z + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (su_0 _ _) ?_
  rw [rep_succ 1 b, mk'_cons]
  refine Run.step (su2_1 _ _) ?_
  refine Run.sweep (u_ones b _ _) ?_
  rw [mk'_cons]
  refine Run.step (su_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (su2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (su_0 _ _) ?_
  rw [rep_succ 1 w, mk'_cons]
  refine Run.step (su2_1 _ _) ?_
  refine Run.sweep (u_ones w _ _) ?_
  rw [B0_cons_zero, mk'_B0]
  refine Run.step (su_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (su2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (su3_0 _ _) ?_
  rw [← rep_succ' 1 w, rep_succ 1 w, mkL_cons]
  refine Run.step (sr2_1 _ _) ?_
  refine Run.sweep (r3_ones w _ _) ?_
  rw [mkL_cons]
  refine Run.step (sr3_0 _ _) (Run.eq ?_)
  unfold gcfg
  rw [B0_cons_zero, B0_cons_zero, ← rep_succ' 1 w, ← rep_succ' 1 b]
  rfl

/-- **The supply of the second run.** From the end of the first Horner loop to the start of the second:
`Z` has `z + 1` cells, `B` is the block that is used up, and the roller has `k + 1` cells. -/
theorem passB (k r z b : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 ⟨qd, mkL (((regL k r X).cons 1).cons 0) (rep 0 (z + 4) (rep 1 (b + 1) B0))⟩
      (gcfg (0 + k) 1 1 (rep 1 (b + 1) ((rep 1 (z + 1)
        (((((regL k r X).cons 1).cons 1).cons 1).cons 0)).cons 0))) := by
  refine Run.trans (b_fill z b _) ?_
  refine Run.trans (b_plant b _) ?_
  refine Run.trans (b_nrun k r z b X) ?_
  refine Run.trans (l_copy k r 0 [2, z, b, 0] X) ?_
  exact b_torun z b (0 + k) _

end ConjectureMachines.FeitThompson
