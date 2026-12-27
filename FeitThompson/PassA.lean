/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.H1
import FeitThompson.Copy

/-!
# The supply of the first Horner run

A pair test starts in `x2` on the first cell of `L` (`k + 4` cells, so `x = k + 3`), with `Rt`
(`r + 1` cells, so `y = x + r + 2`) two zeros to its left, and the post and one more cell to its right.

* The copy loop takes the cells of `L` from the fourth on: the cell block gets `k + 1` cells.
* The cell between the post and that block is set (the mark), the first cell of the block is erased
  (`E` has `k + 1 = x - 2` cells), and a seed and the first three cells of `B` are written.
* `m1 … m6` go back to the left, set the cell `p` after `L` and the cell before it (the bridge), and the
  copy loop takes the cells of `Rt` from the third on, the bridge, and the cells of `L` from the fifth
  on: `B` has `3 + r + k = y - 2` cells.
* The mark is erased and `u`, `r2`, `r3` go to the first cell of `B`: the Horner loop starts.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-! ## Sweeps -/

theorem a2_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qa2, Tape.mk' L (rep 1 k R)⟩ = some ⟨qa2, Tape.mk' (rep 1 k L) R⟩ := sweepR sa2_1 k L R

theorem u_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qu, Tape.mk' L (rep 1 k R)⟩ = some ⟨qu, Tape.mk' (rep 1 k L) R⟩ := sweepR su_1 k L R

theorem m1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qm1, mkL (rep 1 k L) R⟩ = some ⟨qm1, mkL L (rep 1 k R)⟩ := sweepL sm1_1 k L R

theorem m3_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qm3, mkL (rep 1 k L) R⟩ = some ⟨qm3, mkL L (rep 1 k R)⟩ := sweepL sm3_1 k L R

theorem m5_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qm5, mkL (rep 1 k L) R⟩ = some ⟨qm5, mkL L (rep 1 k R)⟩ := sweepL sm5_1 k L R

/-! ## The register -/

/-- The register seen from the pattern cells, nearest cell first: the two zeros `z` and `p`, the block
`L` (`k + 3` cells), two zeros, the block `Rt` (`r + 1` cells), two zeros, `X`. -/
def regL (k r : ℕ) (X : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ((rep 1 (k + 3) (((rep 1 (r + 1) ((X.cons 0).cons 0)).cons 0).cons 0)).cons 0).cons 0

/-- The entry of a pair test: `x2` on the first cell of `L`. Here `L` has `k + 4` cells: the `k + 3` cells of
`regL` and the cell on their left, which the primality test has just filled. -/
def pairCfg (k r : ℕ) (X : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qx2, Tape.mk' (((rep 1 (r + 1) ((X.cons 0).cons 0)).cons 0).cons 0)
    (rep 1 (k + 4) ((BW [0, 0] B0).cons 0))⟩

/-! ## The steps -/

/-- The first copy: the cells of `L` from the fourth on go to the cell block. -/
theorem a_copy1 (k r : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 (pairCfg k r X) ⟨qx1, Tape.mk' (regL k r X) (BW [0, k + 1] B0)⟩ := by
  unfold pairCfg
  show Run m97 ⟨qx2, Tape.mk' _ ((((rep 1 (k + 1) ((BW [0, 0] B0).cons 0)).cons 1).cons 1).cons 1)⟩ _
  rw [mk'_cons]
  refine Run.step (sx2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx3_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx4_1 _ _) ?_
  refine Run.trans (copy (k + 1) 1 0 [0] (rep 1 (r + 1) ((X.cons 0).cons 0))) (Run.eq ?_)
  rw [show 1 + 1 + (k + 1) = k + 3 by omega, show 0 + (k + 1) = k + 1 by omega]
  rfl

/-- The mark, `E`, the seed and the first three cells of `B`. -/
theorem a_plant (k : ℕ) (Lr : ListBlank (Fin 2)) :
    Run m97 ⟨qx1, Tape.mk' Lr (BW [0, k + 1] B0)⟩
      ⟨qm1, mkL ((((((rep 1 (k + 1) (((Lr.cons 1).cons 1).cons 0)).cons 0).cons 1).cons 0).cons 1).cons 1)
        (B0.cons 1)⟩ := by
  rw [BW_cons, BW_cons, BW_nil, B0_cons_zero]
  show Run m97 ⟨qx1, Tape.mk' Lr ((((rep 1 (k + 1) (B0.cons 0)).cons 1).cons 0).cons 1)⟩ _
  rw [mk'_cons]
  refine Run.step (sx1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx2_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sa1_1 _ _) ?_
  refine Run.sweep (a2_ones (k + 1) _ _) ?_
  rw [B0_cons_zero, mk'_B0]
  refine Run.step (sa2_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sa3_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sa4_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sa5_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sa6_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sa7_0 _ _) ?_
  exact Run.refl _

/-- Back to the left: `p` and the bridge are set, and the copy loop is entered on `Rt`. -/
theorem a_mrun (k r : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 ⟨qm1, mkL ((((((rep 1 (k + 1) ((((regL k r X).cons 1).cons 1).cons 0)).cons 0).cons 1).cons 0).cons 1).cons 1)
        (B0.cons 1)⟩
      ⟨qs1, Tape.mk' ((rep 1 (0 + 1) ((X.cons 0).cons 0)).cons 0)
        (rep 1 r ((BW ([k + 3, 1, k, 0] ++ [2]) B0).cons 0))⟩ := by
  rw [mkL_cons]
  refine Run.step (sm1_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm1_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm2_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm1_0 _ _) ?_
  rw [rep_succ 1 k, mkL_cons]
  refine Run.step (sm2_1 _ _) ?_
  refine Run.sweep (m1_ones k _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm2_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm1_1 _ _) ?_
  unfold regL
  rw [mkL_cons]
  refine Run.step (sm1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm2_0 _ _) ?_
  refine Run.sweep (m3_ones (k + 3) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm3_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm4_0 _ _) ?_
  refine Run.sweep (m5_ones (r + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sm5_0 _ _) ?_
  rw [← rep_succ' 1 (r + 1), rep_succ 1 (r + 1), mk'_cons]
  refine Run.step (sm6_1 _ _) ?_
  rw [rep_succ 1 r, mk'_cons]
  refine Run.step (ss0_1 _ _) (Run.eq ?_)
  simp only [List.cons_append, List.nil_append, BW_cons, BW_nil, B0_cons_zero]
  rw [← rep_succ' 1 (k + 3), ← rep_succ' 1 k]
  rfl

/-- The cells of `L` from the fifth on go to `B`. -/
theorem a_copy3 (k r w : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 ⟨qx1, Tape.mk' (((rep 1 (0 + 1 + r) ((X.cons 0).cons 0)).cons 0).cons 0)
        (BW ([k + 3, 1, k, 0] ++ [w]) B0)⟩
      ⟨qx1, Tape.mk' (regL k r X) (BW ([1, k, 0] ++ [w + k]) B0)⟩ := by
  show Run m97 ⟨qx1, Tape.mk' _
    (((((rep 1 k ((BW ([1, k, 0] ++ [w]) B0).cons 0)).cons 1).cons 1).cons 1).cons 1)⟩ _
  rw [mk'_cons]
  refine Run.step (sx1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx3_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx4_1 _ _) ?_
  refine Run.trans (copy k 2 w [1, k, 0] (rep 1 (0 + 1 + r) ((X.cons 0).cons 0))) (Run.eq ?_)
  rw [show 2 + 1 + k = k + 3 by omega, show 0 + 1 + r = r + 1 by omega]
  rfl

/-- The mark is erased, and the head goes to the first cell of `B` (`w + 1` cells). -/
theorem a_torun (k w : ℕ) (Lr : ListBlank (Fin 2)) :
    Run m97 ⟨qx1, Tape.mk' Lr (BW ([1, k, 0] ++ [w]) B0)⟩
      (gcfg w 1 1 (rep 1 (k + 1) (((Lr.cons 1).cons 0).cons 0))) := by
  show Run m97 ⟨qx1, Tape.mk' Lr
    ((((rep 1 (k + 1) ((((rep 1 (w + 1) (B0.cons 0)).cons 0).cons 1).cons 0)).cons 0).cons 1).cons 1)⟩ _
  rw [mk'_cons]
  refine Run.step (sx1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sx3_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sc1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (su_0 _ _) ?_
  rw [rep_succ 1 k, mk'_cons]
  refine Run.step (su2_1 _ _) ?_
  refine Run.sweep (u_ones k _ _) ?_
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
  rw [B0_cons_zero, B0_cons_zero, ← rep_succ' 1 w, ← rep_succ' 1 k]
  rfl

/-- **The supply of the first run.** From the entry of the pair test to the start of the Horner loop:
`E` has `k + 1` cells and `B` has `r + k + 3`. -/
theorem passA (k r : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 (pairCfg k r X)
      (gcfg (2 + r + k) 1 1 (rep 1 (k + 1) (((((regL k r X).cons 1).cons 0)).cons 0))) := by
  refine Run.trans (a_copy1 k r X) ?_
  refine Run.trans (a_plant k _) ?_
  refine Run.trans (a_mrun k r X) ?_
  refine Run.trans (copy r 0 2 [k + 3, 1, k, 0] X) ?_
  refine Run.trans (a_copy3 k r (2 + r) X) ?_
  exact a_torun k (2 + r + k) _

end ConjectureMachines.FeitThompson
