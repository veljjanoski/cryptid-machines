/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Wieferich.Tick2

namespace ConjectureMachines.Wieferich

open Turing (Dir)
open StateTransition

/-- Round end, first part: `B` grows by three cells on the left (`G1` .. `G8`); `G9` stands on the first cell of the
first counter block. -/
theorem growB (k : ℕ) (W : ListBlank (Fin 2)) :
    Run m68 ⟨qG1, mkL B0 ((((rep 1 (2 * k + 1) (rep 0 3 (W.cons 1))).cons 0).cons 1))⟩
      ⟨qG9, Tape.mk' ((((((rep 1 (2 * k + 4) B0).cons 0).cons 0).cons 0).cons 1).cons 0) W⟩ := by
  nrm
  go
  go
  have e : (B0.tail : ListBlank (Fin 2)) = B0 := rfl
  simp only [e]
  go
  go
  go
  refine Run.sweep (sweepR (M := m68) (q := qG4) (a := 1) (b := 1) sG4_1 (2 * k + 1) _ _) ?_
  simp only [show ∀ X, rep 0 3 X = ((X.cons 0).cons 0).cons 0 from fun _ => rfl]
  nrm
  go
  rw [rep_succ]
  nrm
  go
  go
  go
  go
  go
  refine Run.eq ?_
  have e2 : rep 1 (2 * k + 4) B0 = rep 1 (2 * k) ((((B0.cons 1).cons 1).cons 1).cons 1) := by
    rw [rep_add]
    rfl
  rw [e2]

/-- The hole of `E` is not at its first cell: `E` is reset, one cell longer (`G9`, `G10`, `N0`, `N1`). -/
theorem notE (a b : ℕ) (Z Lf : ListBlank (Fin 2)) :
    Run m68 ⟨qG9, Tape.mk' Lf (rep 1 (a + 1) ((rep 1 (b + 1) (((Z.cons 1).cons 0).cons 0)).cons 0))⟩
      ⟨qDN1, Tape.mk' ((((rep 1 (b + 1) ((rep 1 (a + 1) Lf).cons 1)).cons 0).cons 0).cons 1) Z⟩ := by
  rw [rep_succ]
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qG10) (a := 1) (b := 1) sG10_1 a _ _) ?_
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qN0) (a := 1) (b := 1) sN0_1 (b + 1) _ _) ?_
  nrm
  go
  go
  go
  refine Run.eq ?_
  simp only [rep_succ]
  rw [← rep_succ' 1 a Lf, rep_succ]

/-- `D` is grown and its hole reset, hole at the first cell. -/
theorem dnD0 (d : ℕ) (Tt Lf : ListBlank (Fin 2)) :
    Run m68 ⟨qDN1, Tape.mk' Lf ((rep 1 (d + 1) (((Tt.cons 0).cons 0).cons 0)).cons 0)⟩
      ⟨qDN5, Tape.mk' ((((rep 1 (d + 1) (Lf.cons 0)).cons 1).cons 0).cons 0) Tt⟩ := by
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qDN2) (a := 1) (b := 1) sDN2_1 (d + 1) _ _) ?_
  nrm
  go
  go
  go
  exact Run.refl _

/-- `D` is grown and its hole reset, hole not at the first cell. -/
theorem dnDs (c d : ℕ) (Tt Lf : ListBlank (Fin 2)) :
    Run m68 ⟨qDN1, Tape.mk' Lf (rep 1 (c + 1) ((rep 1 (d + 1) (((Tt.cons 0).cons 0).cons 0)).cons 0))⟩
      ⟨qDN5, Tape.mk' ((((rep 1 (d + 1) ((rep 1 c (Lf.cons 0)).cons 1)).cons 1).cons 0).cons 0) Tt⟩ := by
  rw [rep_succ]
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qDN3) (a := 1) (b := 1) sDN3_1 c _ _) ?_
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qDN2) (a := 1) (b := 1) sDN2_1 (d + 1) _ _) ?_
  nrm
  go
  go
  go
  exact Run.refl _

theorem B0_tail : (B0.tail : ListBlank (Fin 2)) = B0 := rfl

/-- The tally is empty: back to `Z0`. -/
theorem tally0 (x : Fin 2) (Lf : ListBlank (Fin 2)) :
    Run m68 ⟨qDN5, Tape.mk' (Lf.cons x) B0⟩ ⟨qZ0, ⟨x, Lf, B0⟩⟩ := by
  nrm
  go
  refine Run.eq ?_
  simp only [Tape.mk', mkL_cons, B0_tail, B0_cons_zero]

/-- The tally is shifted one cell to the right: back to `Z0`. -/
theorem tallyS (t : ℕ) (x : Fin 2) (Lf : ListBlank (Fin 2)) :
    Run m68 ⟨qDN5, Tape.mk' (Lf.cons x) (rep 1 (t + 1) B0)⟩ ⟨qZ0, ⟨x, Lf, (rep 1 (t + 1) B0).cons 0⟩⟩ := by
  rw [rep_succ]
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qDN6) (a := 1) (b := 1) sDN6_1 t _ _) ?_
  nrm
  go
  refine Run.sweep (sweepL (M := m68) (q := qTL0) (a := 1) (b := 1) sTL0_1 t _ _) ?_
  nrm
  go
  refine Run.eq ?_
  rw [B0_tail, ← rep_succ' 1 t B0, rep_succ]

/-- The hole of `E` is at its first cell: `E` is reset (`G9`, `H0`, `H1`, `DH0`). -/
theorem hitE (b : ℕ) (Z Lf : ListBlank (Fin 2)) :
    Run m68 ⟨qG9, Tape.mk' Lf ((((rep 1 (b + 1) (((Z.cons 1).cons 0).cons 0)).cons 0)))⟩
      ⟨qDH1, Tape.mk' ((((rep 1 (b + 1) (Lf.cons 1)).cons 0).cons 0).cons 1) Z⟩ := by
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qH0) (a := 1) (b := 1) sH0_1 (b + 1) _ _) ?_
  nrm
  go
  go
  go
  refine Run.eq ?_
  rfl

/-- `D` is grown and its hole reset, hole not at the first cell, entered from `DH1`. -/
theorem dhDs (c d : ℕ) (Tt Lf : ListBlank (Fin 2)) :
    Run m68 ⟨qDH1, Tape.mk' Lf (rep 1 (c + 1) ((rep 1 (d + 1) (((Tt.cons 0).cons 0).cons 0)).cons 0))⟩
      ⟨qDN5, Tape.mk' ((((rep 1 (d + 1) ((rep 1 c (Lf.cons 0)).cons 1)).cons 1).cons 0).cons 0) Tt⟩ := by
  rw [rep_succ]
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qDN3) (a := 1) (b := 1) sDN3_1 c _ _) ?_
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qDN2) (a := 1) (b := 1) sDN2_1 (d + 1) _ _) ?_
  nrm
  go
  go
  go
  exact Run.refl _

/-- Hit: the hole of `D` is at its first cell too, and the tally is not empty: one mark is used. -/
theorem hitD (d t : ℕ) (Lf : ListBlank (Fin 2)) :
    Run m68 ⟨qDH1, Tape.mk' Lf ((rep 1 (d + 1) ((((rep 1 (t + 1) B0).cons 0).cons 0).cons 0)).cons 0)⟩
      ⟨qZ0, mkL ((((rep 1 (d + 1) (Lf.cons 0)).cons 1).cons 0).cons 0) ((rep 1 t B0).cons 0)⟩ := by
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qDH2) (a := 1) (b := 1) sDH2_1 (d + 1) _ _) ?_
  nrm
  go
  go
  go
  rw [rep_succ 1 t B0]
  nrm
  go
  refine Run.eq ?_
  simp only [rep_succ]

/-- Hit with an empty tally: `DH4` is reached on a blank, the undefined cell. -/
theorem hitHalt (d : ℕ) (Lf : ListBlank (Fin 2)) :
    Run m68 ⟨qDH1, Tape.mk' Lf ((rep 1 (d + 1) (((B0.cons 0).cons 0).cons 0)).cons 0)⟩
      ⟨qDH4, ⟨0, (((rep 1 (d + 1) (Lf.cons 0)).cons 1).cons 0).cons 0, B0⟩⟩ := by
  nrm
  go
  refine Run.sweep (sweepR (M := m68) (q := qDH2) (a := 1) (b := 1) sDH2_1 (d + 1) _ _) ?_
  nrm
  go
  go
  go
  refine Run.eq ?_
  simp only [Tape.mk', B0_tail, B0_cons_zero]
  rfl

/-! ## The whole round end -/

/-- The start of a round with `m = k + 2` (bits: `k + 1`), `B` holding all zero bits. -/
def Rnd (k : ℕ) (T : ListBlank (Fin 2)) : Cfg 68 2 :=
  ⟨qK0, mkL (rep 1 (2 * k + 4) B0) (Rt 0 (k + 1) 0 (k + 1) T)⟩

/-- The configuration at the overflow of a round: `G1` on the blank left of the overflowed guard. -/
def Ovf (k a b c d : ℕ) (T : ListBlank (Fin 2)) : Cfg 68 2 :=
  ⟨qG1, mkL B0 ((((rep 1 (2 * k + 1) (Rt a b c d T)).cons 0).cons 1))⟩

theorem app_rep_cons (k : ℕ) (X : ListBlank (Fin 2)) :
    app (List.replicate k 1) (X.cons 1) = (app (List.replicate k 1) X).cons 1 := by
  have := rep_succ' 1 k X
  rw [rep_succ] at this
  exact this.symm

theorem app_rep_rep (j k : ℕ) (X : ListBlank (Fin 2)) :
    app (List.replicate j 1) (app (List.replicate k 1) X) = app (List.replicate (j + k) 1) X := by
  rw [← app_append, ← List.replicate_add]

theorem zok_gapblk (a b : ℕ) : ZOk ([0, 0] ++ blk a b) := by
  rw [blk_eq', List.replicate_succ]
  exact ZOk.gap (ZOk.append (ZOk.rep a) (ZOk.hole (ZOk.rep b)))

/-- The return scan after a round end: both counter blocks are `blk 0 (k + 1)`. -/
theorem zfinal (k : ℕ) (T : ListBlank (Fin 2)) :
    Run m68 ⟨qZ0, mkL (app ([0, 0] ++ blk (k + 1) 0 ++ [0, 0] ++ blk (k + 1) 0 ++ [0, 0, 0] ++
        List.replicate (2 * k + 4) 1) B0) (T.cons 0)⟩ (Rnd k T) := by
  have hz : ZOk ([0, 0] ++ blk (k + 1) 0 ++ [0, 0] ++ blk (k + 1) 0) := by
    simpa [List.append_assoc] using ZOk.append (zok_gapblk (k + 1) 0) (zok_gapblk (k + 1) 0)
  have h := zrun hz (List.replicate (2 * k + 4) 1) B0 (T.cons 0)
  refine Run.trans (Run.eq ?_) (h.trans (Run.eq ?_))
  · rfl
  · unfold Rnd Rt blkB
    simp only [List.reverse_append, blk_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, rep_eq_app,
      app_append, List.append_assoc, blk_eq', List.replicate_succ, app_cons, app_nil, List.cons_append, List.replicate_zero,
      List.reverse_replicate, app_rep_cons]

/-- Not a hit, the hole of `E` is not at its first cell, the hole of `D` is at its first cell; tally `t`. -/
theorem endA0 (a b d t : ℕ) (hd : d = a + b + 1) :
    Run m68 (Ovf (a + b + 1) (a + 1) b 0 d (rep 1 t B0)) (Rnd (a + b + 1) (rep 1 t B0)) := by
  have h1 := growB (a + b + 1) (rep 1 (a + 1) ((rep 1 (b + 1) (rep 0 2 (blkB 0 d (rep 0 3 (rep 1 t B0))))).cons 0))
  refine Run.trans h1 ?_
  refine Run.trans (notE a b _ _) ?_
  refine Run.trans (dnD0 d _ _) ?_
  cases t with
  | zero =>
    refine Run.trans (tally0 _ _) ?_
    refine Run.trans (Run.eq ?_) (zfinal (a + b + 1) (rep 1 0 B0))
    subst hd
    simp only [mkL_cons, rep_eq_app, blk_eq', app_append, List.replicate_succ, List.replicate_zero, app_cons, app_nil,
      List.cons_append, List.append_assoc, List.nil_append, B0_cons_zero, app_rep_cons, app_rep_rep,
      Nat.add_comm b a]
  | succ t =>
    refine Run.trans (tallyS _ _ _) ?_
    refine Run.trans (Run.eq ?_) (zfinal (a + b + 1) (rep 1 (t + 1) B0))
    subst hd
    simp only [mkL_cons, rep_eq_app, blk_eq', app_append, List.replicate_succ, List.replicate_zero, app_cons, app_nil,
      List.cons_append, List.append_assoc, List.nil_append, B0_cons_zero, app_rep_cons, app_rep_rep,
      Nat.add_comm b a]

/-- Not a hit, the holes of `E` and `D` are both not at their first cells; tally `t`. -/
theorem endAs (k a b c d t : ℕ) (hE : a + b + 1 = k) (hD : c + d + 1 = k) :
    Run m68 (Ovf k (a + 1) b (c + 1) d (rep 1 t B0)) (Rnd k (rep 1 t B0)) := by
  have h1 := growB k (rep 1 (a + 1) ((rep 1 (b + 1) (rep 0 2 (blkB (c + 1) d (rep 0 3 (rep 1 t B0))))).cons 0))
  refine Run.trans h1 ?_
  refine Run.trans (notE a b _ _) ?_
  refine Run.trans (dnDs c d _ _) ?_
  have hc : d + c = a + b := by omega
  subst hE
  cases t with
  | zero =>
    refine Run.trans (tally0 _ _) ?_
    refine Run.trans (Run.eq ?_) (zfinal (a + b + 1) (rep 1 0 B0))
    simp only [mkL_cons, rep_eq_app, blk_eq', app_append, List.replicate_succ, List.replicate_zero, app_cons, app_nil,
      List.cons_append, List.append_assoc, List.nil_append, B0_cons_zero, app_rep_cons, app_rep_rep,
      Nat.add_comm b a, hc]
  | succ t =>
    refine Run.trans (tallyS _ _ _) ?_
    refine Run.trans (Run.eq ?_) (zfinal (a + b + 1) (rep 1 (t + 1) B0))
    simp only [mkL_cons, rep_eq_app, blk_eq', app_append, List.replicate_succ, List.replicate_zero, app_cons, app_nil,
      List.cons_append, List.append_assoc, List.nil_append, B0_cons_zero, app_rep_cons, app_rep_rep,
      Nat.add_comm b a, hc]

/-- Not a hit, the hole of `E` is at its first cell, the hole of `D` is not; tally `t`. -/
theorem endBs (k c d t : ℕ) (hD : c + d + 1 = k) :
    Run m68 (Ovf k 0 k (c + 1) d (rep 1 t B0)) (Rnd k (rep 1 t B0)) := by
  have h1 := growB k ((rep 1 (k + 1) (rep 0 2 (blkB (c + 1) d (rep 0 3 (rep 1 t B0))))).cons 0)
  refine Run.trans h1 ?_
  refine Run.trans (hitE k _ _) ?_
  refine Run.trans (dhDs c d _ _) ?_
  subst hD
  cases t with
  | zero =>
    refine Run.trans (tally0 _ _) ?_
    refine Run.trans (Run.eq ?_) (zfinal (c + d + 1) (rep 1 0 B0))
    simp only [mkL_cons, rep_eq_app, blk_eq', app_append, List.replicate_succ, List.replicate_zero, app_cons, app_nil,
      List.cons_append, List.append_assoc, List.nil_append, B0_cons_zero, app_rep_cons, app_rep_rep,
      Nat.add_comm d c]
  | succ t =>
    refine Run.trans (tallyS _ _ _) ?_
    refine Run.trans (Run.eq ?_) (zfinal (c + d + 1) (rep 1 (t + 1) B0))
    simp only [mkL_cons, rep_eq_app, blk_eq', app_append, List.replicate_succ, List.replicate_zero, app_cons, app_nil,
      List.cons_append, List.append_assoc, List.nil_append, B0_cons_zero, app_rep_cons, app_rep_rep,
      Nat.add_comm d c]

/-- A hit with a mark left: the round is over, one mark is used. -/
theorem endHit (k t : ℕ) :
    Run m68 (Ovf k 0 k 0 k (rep 1 (t + 1) B0)) (Rnd k (rep 1 t B0)) := by
  have h1 := growB k ((rep 1 (k + 1) (rep 0 2 (blkB 0 k (rep 0 3 (rep 1 (t + 1) B0))))).cons 0)
  refine Run.trans h1 ?_
  refine Run.trans (hitE k _ _) ?_
  refine Run.trans (hitD k t _) ?_
  refine Run.trans (Run.eq ?_) (zfinal k (rep 1 t B0))
  simp only [mkL_cons, rep_eq_app, blk_eq', app_append, List.replicate_succ, List.replicate_zero, app_cons, app_nil,
    List.cons_append, List.append_assoc, List.nil_append, B0_cons_zero, app_rep_cons, app_rep_rep]

/-- A hit with no mark left: the machine reaches `DH4` on a blank, and halts there (`sDH4_0`). -/
theorem endHalt (k : ℕ) :
    ∃ L, Run m68 (Ovf k 0 k 0 k B0) ⟨qDH4, ⟨0, L, B0⟩⟩ := by
  have h1 := growB k ((rep 1 (k + 1) (rep 0 2 (blkB 0 k (rep 0 3 B0)))).cons 0)
  exact ⟨_, (h1.trans (hitE k _ _)).trans (hitHalt k _)⟩

end ConjectureMachines.Wieferich
