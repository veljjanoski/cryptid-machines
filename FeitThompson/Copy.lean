/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.Go

/-!
# The copy loop

`BW vs X` is a half tape that starts with the blocks of `vs` (`v + 1` ones and a `0` for each value) and
goes on with `X`; it serves for both sides of the head (nearest cell first).

The copy loop works on a source block with a cursor (a `0` inside it) and a chain of blocks behind it,
blank tape after the chain. In each round `f` fills the cursor, `s0` erases the next cell, `s1` looks at
the cell after it; if that is a `1`, `e` runs to the end of the chain, `ap` adds a cell to the last block,
and `l` runs back to the double zero in front of the source. So the last block of the chain gets one cell
for every cell of the source behind the cursor but the last one, which is only erased.
-/
namespace ConjectureMachines.FeitThompson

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

theorem f_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qf, Tape.mk' L (rep 1 k R)⟩ = some ⟨qf, Tape.mk' (rep 1 k L) R⟩ := sweepR sf_1 k L R

theorem e_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qe, Tape.mk' L (rep 1 k R)⟩ = some ⟨qe, Tape.mk' (rep 1 k L) R⟩ := sweepR se_1 k L R

theorem l_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨ql, mkL (rep 1 k L) R⟩ = some ⟨ql, mkL L (rep 1 k R)⟩ := sweepL sl_1 k L R

/-! ## To the end of the chain and back -/

/-- `e` runs over the rest of a block (`t` ones) and the blocks `vs` to the end of the chain, and `ap`
adds a cell there; `l` stands on the cell before it. -/
theorem erun (vs : List ℕ) : ∀ (t : ℕ) (L : ListBlank (Fin 2)),
    Run m97 ⟨qe, Tape.mk' L (rep 1 t ((BW vs B0).cons 0))⟩
      ⟨ql, mkL (BW vs.reverse (rep 1 t L)) (B0.cons 1)⟩ := by
  induction vs with
  | nil =>
    intro t L
    refine Run.sweep (e_ones t _ _) ?_
    rw [BW_nil, B0_cons_zero, mk'_B0]
    refine Run.step (se_0 _ _) ?_
    rw [mk'_B0]
    refine Run.step (se2_0 _ _) ?_
    rw [mkL_cons]
    refine Run.step (sap_0 _ _) ?_
    rw [B0_cons_zero]
    exact Run.refl _
  | cons v vs ih =>
    intro t L
    refine Run.sweep (e_ones t _ _) ?_
    rw [mk'_cons]
    refine Run.step (se_0 _ _) ?_
    rw [BW_cons, rep_succ 1 v, mk'_cons]
    refine Run.step (se2_1 _ _) ?_
    refine Run.trans (ih v _) (Run.eq ?_)
    rw [List.reverse_cons, BW_snoc, rep_succ' 1 v]

/-- `l` runs left over a block (`n` ones) and the blocks `ws` to the double zero, and `g1` turns:
`f` stands on the first cell after the double zero. -/
theorem lrun (ws : List ℕ) : ∀ (n : ℕ) (X R : ListBlank (Fin 2)),
    Run m97 ⟨ql, mkL (rep 1 n ((BW ws (X.cons 0)).cons 0)) R⟩
      ⟨qf, Tape.mk' ((X.cons 0).cons 0) (BW ws.reverse (rep 1 n R))⟩ := by
  induction ws with
  | nil =>
    intro n X R
    refine Run.sweep (l_ones n _ _) ?_
    rw [BW_nil, mkL_cons]
    refine Run.step (sl_0 _ _) ?_
    rw [mkL_cons]
    refine Run.step (sl2_0 _ _) ?_
    rw [mk'_cons]
    refine Run.step (sg1_0 _ _) ?_
    exact Run.refl _
  | cons w ws ih =>
    intro n X R
    refine Run.sweep (l_ones n _ _) ?_
    rw [mkL_cons]
    refine Run.step (sl_0 _ _) ?_
    rw [BW_cons, rep_succ 1 w, mkL_cons]
    refine Run.step (sl2_1 _ _) ?_
    refine Run.trans (ih w X _) (Run.eq ?_)
    rw [List.reverse_cons, BW_snoc, rep_succ' 1 w]

/-! ## The copy loop -/

/-- The copy loop, from the peek: `s1` on the first of `k` cells of the source; behind it the cursor,
`a + 1` ones and a double zero. After the `k` cells a `0` and the chain `us ++ [v]`. The last block of
the chain gets `k` cells, the source keeps `a + 1 + k` cells and loses the last one, and `x1` stands on
the first cell of the chain. -/
theorem copy (k : ℕ) : ∀ (a v : ℕ) (us : List ℕ) (X : ListBlank (Fin 2)),
    Run m97 ⟨qs1, Tape.mk' ((rep 1 (a + 1) ((X.cons 0).cons 0)).cons 0) (rep 1 k ((BW (us ++ [v]) B0).cons 0))⟩
      ⟨qx1, Tape.mk' (((rep 1 (a + 1 + k) ((X.cons 0).cons 0)).cons 0).cons 0) (BW (us ++ [v + k]) B0)⟩ := by
  induction k with
  | zero =>
    intro a v us X
    rw [rep_zero, mk'_cons]
    refine Run.step (ss1_0 _ _) ?_
    exact Run.refl _
  | succ k ih =>
    intro a v us X
    rw [rep_succ 1 k, mk'_cons]
    refine Run.step (ss1_1 _ _) ?_
    refine Run.trans (erun (us ++ [v]) k _) ?_
    have e0 : BW [k, a] (X.cons 0) = rep 1 k (((rep 1 (a + 1) ((X.cons 0).cons 0)).cons 0).cons 1) :=
      rep_succ' 1 k _
    have e1 : BW (us ++ [v]).reverse (rep 1 k (((rep 1 (a + 1) ((X.cons 0).cons 0)).cons 0).cons 1))
        = rep 1 (v + 1) ((BW (us.reverse ++ [k, a]) (X.cons 0)).cons 0) := by
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, BW_cons,
        BW_append us.reverse [k, a], e0]
    rw [e1]
    refine Run.trans (lrun (us.reverse ++ [k, a]) (v + 1) X _) ?_
    have e2 : BW (us.reverse ++ [k, a]).reverse (rep 1 (v + 1) (B0.cons 1))
        = rep 1 (a + 1) (((rep 1 k ((BW (us ++ [v + 1]) B0).cons 0)).cons 1).cons 0) := by
      have r1 : [k, a].reverse = [a, k] := rfl
      rw [List.reverse_append, List.reverse_reverse, r1, BW_append [a, k] us, BW_snoc us (v + 1),
        B0_cons_zero, ← rep_succ' 1 (v + 1)]
      rfl
    rw [e2]
    refine Run.sweep (f_ones (a + 1) _ _) ?_
    rw [mk'_cons]
    refine Run.step (sf_0 _ _) ?_
    rw [mk'_cons]
    refine Run.step (ss0_1 _ _) ?_
    refine Run.trans (ih (a + 1) (v + 1) us X) (Run.eq ?_)
    rw [show a + 1 + 1 + k = a + 1 + (k + 1) by omega, show v + 1 + k = v + (k + 1) by omega]

end ConjectureMachines.FeitThompson
