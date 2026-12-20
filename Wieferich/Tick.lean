/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Wieferich.Go

namespace ConjectureMachines.Wieferich

open Turing (Dir)
open StateTransition

/-- Odometer carry: `K0` on the last spacer of `B`, with `k` trailing 1-bits (holes) and a 0-bit before them,
flips them and the 0-bit, and hands over to `Q` on the flipped bit. -/
theorem carry (k : ℕ) (L R : ListBlank (Fin 2)) :
    Run m68 ⟨qK0, mkL (app ([1] ++ (List.replicate k [0, 1]).flatten ++ [1, 1]) L) R⟩
      ⟨qQ, Tape.mk' (app [1] L) (app ([0] ++ List.replicate (2 * k + 1) 1) R)⟩ := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append]
    nrm
    go
    go
    go
    exact Run.refl _
  | succ k ih =>
    have h := ih ((R.cons 1).cons 1)
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.append_assoc, List.nil_append]
    nrm
    stp sK0_1
    stp sK1_0
    have e : ((app (List.replicate (2 * (k + 1)) 1) R).cons 1) =
        app (List.replicate (2 * k + 1) 1) ((R.cons 1).cons 1) := by
      show (rep 1 (2 * (k + 1)) R).cons 1 = rep 1 (2 * k + 1) (rep 1 2 R)
      rw [← rep_add, ← rep_succ]
      congr 1
    rw [e]
    simp only [mkL_cons, mk'_cons, app_cons, app_nil, List.singleton_append, List.cons_append, List.nil_append, List.append_assoc] at h
    exact h


/-! ## The return scan `Z` -/

/-- Words that `Z0` crosses and gives back in `Z0`: ones, a hole followed by a one, a double gap followed by a one. -/
inductive ZOk : List (Fin 2) → Prop
  | nil : ZOk []
  | one {l : List (Fin 2)} : ZOk l → ZOk (1 :: l)
  | hole {l : List (Fin 2)} : ZOk l → ZOk (0 :: 1 :: l)
  | gap {l : List (Fin 2)} : ZOk l → ZOk (0 :: 0 :: 1 :: l)

theorem ZOk.append {l₁ l₂ : List (Fin 2)} (h₁ : ZOk l₁) (h₂ : ZOk l₂) : ZOk (l₁ ++ l₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | one _ ih => exact ZOk.one ih
  | hole _ ih => exact ZOk.hole ih
  | gap _ ih => exact ZOk.gap ih

theorem ZOk.rep (n : ℕ) : ZOk (List.replicate n 1) := by
  induction n with
  | zero => exact ZOk.nil
  | succ n ih => exact ZOk.one ih

/-- `Z0` crosses a `Z`-word and the gap `000` and arrives in `K0` on the cell behind the gap. -/
theorem zrun {l : List (Fin 2)} (h : ZOk l) (rest : List (Fin 2)) (L R : ListBlank (Fin 2)) :
    Run m68 ⟨qZ0, mkL (app (l ++ [0, 0, 0] ++ rest) L) R⟩
      ⟨qK0, mkL (app rest L) (app (l ++ [0, 0, 0]).reverse R)⟩ := by
  induction h generalizing R with
  | nil =>
    nrm
    go
    go
    go
    exact Run.refl _
  | @one l _ ih =>
    nrm
    go
    have h := ih (R.cons 1)
    have e : app (1 :: (l ++ [0, 0, 0])).reverse R = app (l ++ [0, 0, 0]).reverse (R.cons 1) := by
      rw [List.reverse_cons, app_append]; rfl
    rw [e]
    simpa using h
  | @hole l _ ih =>
    nrm
    go
    go
    have h := ih ((R.cons 0).cons 1)
    have e : app (0 :: 1 :: (l ++ [0, 0, 0])).reverse R = app (l ++ [0, 0, 0]).reverse ((R.cons 0).cons 1) := by
      rw [List.reverse_cons, List.reverse_cons, app_append, app_append]; rfl
    rw [e]
    simpa using h
  | @gap l _ ih =>
    nrm
    go
    go
    go
    have h := ih (((R.cons 0).cons 0).cons 1)
    have e : app (0 :: 0 :: 1 :: (l ++ [0, 0, 0])).reverse R =
        app (l ++ [0, 0, 0]).reverse (((R.cons 0).cons 0).cons 1) := by
      rw [List.reverse_cons, List.reverse_cons, List.reverse_cons, app_append, app_append, app_append]; rfl
    rw [e]
    simpa using h

/-! ## The run right over `B` -/

/-- `Q` runs right over a hole and `n` ones and the gap `000`, and arrives in `A1` on the cell behind it. -/
theorem qrun (n : ℕ) (L R : ListBlank (Fin 2)) :
    Run m68 ⟨qQ, Tape.mk' L (app ([0, 1] ++ List.replicate n 1 ++ [0, 0, 0]) R)⟩
      ⟨qA1, Tape.mk' (app ([0, 0, 0] ++ List.replicate n 1 ++ [1, 0]) L) R⟩ := by
  have e1 : app ([0, 1] ++ List.replicate n 1 ++ [0, 0, 0]) R =
      (app [0, 1] (rep 1 n (app [0, 0, 0] R))) := by
    simp only [List.append_assoc, app_append]; rfl
  rw [e1]
  nrm
  go
  go
  refine Run.sweep (sweepR (M := m68) (q := qQ) (a := 1) (b := 1) sQ_1 n _ _) ?_
  nrm
  go
  go
  go
  rw [app_append]
  exact Run.refl _

/-! ## Advancing the hole of a block -/

/-- `A1` crosses `s` ones, moves the hole one cell to the right and returns in `Z0` on the old hole cell. -/
theorem advOrd (s n : ℕ) (L R : ListBlank (Fin 2)) :
    Run m68 ⟨qA1, Tape.mk' L (app (List.replicate s 1 ++ [0, 1] ++ List.replicate n 1 ++ [1]) R)⟩
      ⟨qZ0, mkL (app ([1] ++ List.replicate s 1) L) (app ([0] ++ List.replicate n 1 ++ [1]) R)⟩ := by
  have e3 : List.replicate n (1 : Fin 2) ++ [1] = 1 :: List.replicate n 1 := by
    rw [← List.replicate_succ', List.replicate_succ]
  have e1 : app (List.replicate s 1 ++ [0, 1] ++ List.replicate n 1 ++ [1]) R =
      rep 1 s (app ([0, 1] ++ (1 :: List.replicate n 1)) R) := by
    simp only [List.append_assoc, e3, app_append]; rfl
  rw [e1]
  simp only [List.append_assoc, e3]
  refine Run.sweep (sweepR (M := m68) (q := qA1) (a := 1) (b := 1) sA1_1 s _ _) ?_
  nrm
  go
  go
  go
  go
  exact Run.refl _

theorem rep_two (k : ℕ) (X : ListBlank (Fin 2)) : ((rep 1 k X).cons 1).cons 1 = rep 1 (2 + k) X :=
  (rep_add 1 2 k X).symm

/-- The wrap: the hole is on the last cell of the block, which is followed by the gap. `A1` starts after `p` ones that
follow a `0`, crosses `s` ones, `s + p = m`, and finds the hole, a one (the marker) and a `0` (the gap). The hole is
put back on the block's first cell; the head ends in `X0` two cells right of the block's left marker. -/
theorem advWrap (s p m : ℕ) (hsp : s + p = m) (L' Rt : ListBlank (Fin 2)) :
    Run m68 ⟨qA1, Tape.mk' (rep 1 p (L'.cons 0)) (rep 1 s (((Rt.cons 0).cons 1).cons 0))⟩
      ⟨qX0, Tape.mk' (((L'.cons 0).cons 1).cons 0) (rep 1 m (Rt.cons 0))⟩ := by
  subst hsp
  refine Run.sweep (sweepR (M := m68) (q := qA1) (a := 1) (b := 1) sA1_1 s _ _) ?_
  nrm
  go
  go
  go
  have e : rep 1 (2 + (s + p)) (L'.cons 0) = ((rep 1 s (rep 1 p (L'.cons 0))).cons 1).cons 1 := by
    rw [← rep_two, rep_add]
  have hs : Run m68 ⟨qW0, ⟨1, ListBlank.cons 1 (rep 1 s (rep 1 p (L'.cons 0))), Rt.cons 0⟩⟩
      ⟨qW0, ⟨0, L', rep 1 (2 + (s + p)) (Rt.cons 0)⟩⟩ := by
    have h := sweepL (M := m68) (q := qW0) (a := 1) (b := 1) sW0_1 (2 + (s + p)) (L'.cons 0) (Rt.cons 0)
    rw [e] at h
    simp only [mkL_cons] at h
    exact ⟨_, h⟩
  refine hs.trans ?_
  rw [show 2 + (s + p) = (s + p) + 1 + 1 by omega, rep_succ, rep_succ]
  nrm
  go
  go
  go
  exact Run.refl _

/-! ## The block advance as a whole -/

/-- A counter block: marker, `a` ones, the hole, `b` ones, marker. -/
def blk (a b : ℕ) : List (Fin 2) := [1] ++ List.replicate a 1 ++ [0] ++ List.replicate b 1 ++ [1]

theorem blk_eq (a b : ℕ) :
    blk a (b + 1) = List.replicate (a + 1) 1 ++ [0, 1] ++ List.replicate b 1 ++ [1] := by
  simp only [blk, List.replicate_succ, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

theorem rep_app_one (n : ℕ) : List.replicate n (1 : Fin 2) ++ [1] = 1 :: List.replicate n 1 := by
  rw [← List.replicate_succ', List.replicate_succ]

theorem blk_eq' (a b : ℕ) : blk a b = List.replicate (a + 1) 1 ++ (0 :: 1 :: List.replicate b 1) := by
  simp only [blk, List.replicate_succ, List.append_assoc, List.singleton_append,
    List.cons_append, List.nil_append, rep_app_one]

theorem zok_blk (a b : ℕ) : ZOk (blk a b) := by
  rw [blk_eq']
  exact ZOk.append (ZOk.rep _) (ZOk.hole (ZOk.rep _))

theorem blk_reverse (a b : ℕ) : (blk a b).reverse = blk b a := by
  simp [blk]

/-- Ordinary advance of the first block (`E`): the hole moves one cell to the right, `Z` brings the head back to the
last cell of `B` in `K0`. -/
theorem advE_ord (a b : ℕ) (Dw : List (Fin 2)) (X Rr : ListBlank (Fin 2)) :
    Run m68 ⟨qA1, Tape.mk' (app [0, 0, 0] X) (app (blk a (b + 1) ++ Dw) Rr)⟩
      ⟨qK0, mkL X (app ([0, 0, 0] ++ blk (a + 1) b ++ Dw) Rr)⟩ := by
  have e1 : app (blk a (b + 1) ++ Dw) Rr =
      app (List.replicate (a + 1) 1 ++ [0, 1] ++ List.replicate b 1 ++ [1]) (app Dw Rr) := by
    rw [blk_eq, ← app_append]
  rw [e1]
  refine (advOrd (a + 1) b _ _).trans ?_
  have hz := zrun (l := [1] ++ List.replicate (a + 1) 1) (ZOk.append (ZOk.one ZOk.nil) (ZOk.rep _)) [] X
    (app ([0] ++ List.replicate b 1 ++ [1]) (app Dw Rr))
  have e2 : app ([1] ++ List.replicate (a + 1) 1) (app [0, 0, 0] X) =
      app ([1] ++ List.replicate (a + 1) 1 ++ [0, 0, 0] ++ []) X := by
    simp only [List.append_nil, app_append]
  have e3 : app (([1] ++ List.replicate (a + 1) 1 ++ [0, 0, 0] : List (Fin 2)).reverse)
      (app ([0] ++ List.replicate b 1 ++ [1]) (app Dw Rr)) = app ([0, 0, 0] ++ blk (a + 1) b ++ Dw) Rr := by
    have h : ∀ Y : ListBlank (Fin 2), app (List.replicate (a + 1) 1) (app [1] Y) =
        app [1] (app (List.replicate (a + 1) 1) Y) := by
      intro Y; rw [← app_append, ← app_append, rep_app_one]; rfl
    simp only [List.reverse_append, List.reverse_replicate, app_append, List.append_assoc, blk, rep_app_one]
    exact congrArg (app [0, 0, 0]) (h _)
  rw [e2]
  rw [← e3]
  exact hz

/-- `X0` runs over `r` ones and two zeros and arrives in `X2`. -/
theorem xrun (r : ℕ) (L Rt : ListBlank (Fin 2)) :
    Run m68 ⟨qX0, Tape.mk' L (rep 1 r ((Rt.cons 0).cons 0))⟩
      ⟨qX2, Tape.mk' (((rep 1 r L).cons 0).cons 0) Rt⟩ := by
  refine Run.sweep (sweepR (M := m68) (q := qX0) (a := 1) (b := 1) sX0_1 r _ _) ?_
  nrm
  go
  go
  exact Run.refl _

/-- A counter block in front of `R`: `a + 1` ones (marker and `a` cells), the hole, `b + 1` ones (`b` cells and marker). -/
def blkB (a b : ℕ) (R : ListBlank (Fin 2)) : ListBlank (Fin 2) := rep 1 (a + 1) ((rep 1 (b + 1) R).cons 0)

/-- `advOrd` in the `rep` form. -/
theorem advOrd2 (s n : ℕ) (L R : ListBlank (Fin 2)) :
    Run m68 ⟨qA1, Tape.mk' L (rep 1 s ((rep 1 (n + 1 + 1) R).cons 0))⟩
      ⟨qZ0, mkL (rep 1 (s + 1) L) ((rep 1 (n + 1) R).cons 0)⟩ := by
  refine Run.sweep (sweepR (M := m68) (q := qA1) (a := 1) (b := 1) sA1_1 s _ _) ?_
  rw [rep_succ, rep_succ]
  nrm
  go
  go
  go
  go
  rw [rep_succ, mkL_cons]
  exact Run.refl _

/-- After the first block wrapped: the carry goes on to the second block (`X2` reads its marker). -/
theorem advED_ord (a c d : ℕ) (X Rr : ListBlank (Fin 2)) :
    Run m68 ⟨qA1, Tape.mk' (rep 0 3 X) (blkB a 0 (rep 0 2 (blkB c (d + 1) Rr)))⟩
      ⟨qK0, mkL X (rep 0 3 (blkB 0 a (rep 0 2 (blkB (c + 1) d Rr))))⟩ := by
  set Y : ListBlank (Fin 2) := blkB c (d + 1) Rr with hY
  have h1 := advWrap (a + 1) 0 (a + 1) (by omega) ((X.cons 0).cons 0) (Y.cons 0)
  have h2 := xrun (a + 1) (((((X.cons 0).cons 0).cons 0).cons 1).cons 0) Y
  have eY : Y = (rep 1 c ((rep 1 (d + 1 + 1) Rr).cons 0)).cons 1 := rfl
  refine h1.trans (h2.trans ?_)
  rw [eY]
  nrm
  go
  refine (advOrd2 c d _ Rr).trans ?_
  have hl : ZOk (List.replicate (c + 1) 1 ++ ([1, 0, 0] ++ List.replicate (a + 1) 1 ++ [0, 1])) :=
    ZOk.append (ZOk.rep _) (ZOk.one (ZOk.gap (ZOk.append (ZOk.rep a) (ZOk.hole ZOk.nil))))
  have hz := zrun hl [] X ((rep 1 (d + 1) Rr).cons 0)
  refine Run.trans (Run.eq ?e1) (hz.trans (Run.eq ?e2))
  case e1 =>
    simp only [app_append, List.append_nil]
    rfl
  case e2 =>
    simp only [List.reverse_append, List.reverse_replicate, app_append]
    rfl

/-- Ordinary advance of the first block, in the `rep` form. -/
theorem advE_ord2 (a b : ℕ) (X Rr : ListBlank (Fin 2)) :
    Run m68 ⟨qA1, Tape.mk' (rep 0 3 X) (blkB a (b + 1) Rr)⟩
      ⟨qK0, mkL X (rep 0 3 (blkB (a + 1) b Rr))⟩ := by
  refine (advOrd2 (a + 1) b _ Rr).trans ?_
  have hz := zrun (l := List.replicate (a + 1 + 1) 1) (ZOk.rep _) [] X ((rep 1 (b + 1) Rr).cons 0)
  refine Run.trans (Run.eq ?e1) (hz.trans (Run.eq ?e2))
  case e1 =>
    simp only [app_append, List.append_nil]
    rfl
  case e2 =>
    simp only [List.reverse_append, List.reverse_replicate, app_append]
    rfl

/-- Both blocks wrap. -/
theorem advED_wrap (a c : ℕ) (X T : ListBlank (Fin 2)) :
    Run m68 ⟨qA1, Tape.mk' (rep 0 3 X) (blkB a 0 (rep 0 2 (blkB c 0 (rep 0 3 T))))⟩
      ⟨qK0, mkL X (rep 0 3 (blkB 0 a (rep 0 2 (blkB 0 c (rep 0 3 T)))))⟩ := by
  set Y : ListBlank (Fin 2) := blkB c 0 (rep 0 3 T) with hY
  have h1 := advWrap (a + 1) 0 (a + 1) (by omega) ((X.cons 0).cons 0) (Y.cons 0)
  have h2 := xrun (a + 1) (((((X.cons 0).cons 0).cons 0).cons 1).cons 0) Y
  have eY : Y = (rep 1 c ((((T.cons 0).cons 0).cons 0).cons 1 |>.cons 0)).cons 1 := rfl
  refine h1.trans (h2.trans ?_)
  rw [eY]
  nrm
  go
  have h3 := advWrap c 1 (c + 1) (by omega) ((rep 1 (a + 1) (((((X.cons 0).cons 0).cons 0).cons 1).cons 0)).cons 0)
    ((T.cons 0).cons 0)
  have h4 := xrun (c + 1) (((((rep 1 (a + 1) (((((X.cons 0).cons 0).cons 0).cons 1).cons 0)).cons 0).cons 0).cons 1).cons 0)
    (T.cons 0)
  refine h3.trans (h4.trans ?_)
  nrm
  go
  have hl : ZOk ([0, 0] ++ (List.replicate (c + 1) 1 ++ ([0, 1] ++ ([0, 0] ++ (List.replicate (a + 1) 1 ++ [0, 1]))))) :=
    ZOk.gap (ZOk.append (ZOk.rep c) (ZOk.hole (ZOk.gap (ZOk.append (ZOk.rep a) (ZOk.hole ZOk.nil)))))
  have hz := zrun hl [] X (T.cons 0)
  refine Run.trans (Run.eq ?e1) (hz.trans (Run.eq ?e2))
  case e1 =>
    simp only [app_append, List.append_nil, app_cons, app_nil, mkL_cons]
    rfl
  case e2 =>
    simp only [List.reverse_append, List.reverse_replicate, app_append]
    rfl

end ConjectureMachines.Wieferich
