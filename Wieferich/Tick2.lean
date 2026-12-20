/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Wieferich.Tick

namespace ConjectureMachines.Wieferich

open Turing (Dir)
open StateTransition

/-- The counter after one tick: `E` has its hole after `a` cells and `b` cells behind it, `D` likewise with `c`, `d`. -/
def cstep (a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match b with
  | b' + 1 => (a + 1, b', c, d)
  | 0 =>
    match d with
    | d' + 1 => (0, a, c + 1, d')
    | 0 => (0, a, 0, c)

/-- The whole advance of the counter, from `A1` on the first cell of `E`. -/
theorem advance (a b c d : ℕ) (X T : ListBlank (Fin 2)) :
    Run m68 ⟨qA1, Tape.mk' (rep 0 3 X) (blkB a b (rep 0 2 (blkB c d (rep 0 3 T))))⟩
      ⟨qK0, mkL X (rep 0 3 (blkB (cstep a b c d).1 (cstep a b c d).2.1
        (rep 0 2 (blkB (cstep a b c d).2.2.1 (cstep a b c d).2.2.2 (rep 0 3 T)))))⟩ := by
  cases b with
  | succ b' => exact advE_ord2 a b' X _
  | zero =>
    cases d with
    | succ d' => exact advED_ord a c d' X (rep 0 3 T)
    | zero => exact advED_wrap a c X T

/-! ## One tick of the odometer -/

/-- The bit cell of a bit: a 1-bit is a hole. -/
def bc (b : Bool) : Fin 2 := if b then 0 else 1

/-- The cells of `B` to the left of its last cell, nearest first: for the bits from the last to the first, the bit
cell and the spacer left of it, and at the end the guard cell. -/
def Bn (bs : List Bool) : List (Fin 2) := (bs.reverse.flatMap fun b => [bc b, 1]) ++ [1]

theorem fm_true (k : ℕ) (l : List Bool) :
    (List.replicate k true ++ l).flatMap (fun b => [bc b, 1]) =
      (List.replicate k [0, 1]).flatten ++ l.flatMap (fun b => [bc b, 1]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.flatMap_cons, ih, List.replicate_succ, List.flatten_cons]
    simp [bc]

theorem fm_false (k : ℕ) (l : List Bool) :
    (List.replicate k false ++ l).flatMap (fun b => [bc b, 1]) =
      (List.replicate k [1, 1]).flatten ++ l.flatMap (fun b => [bc b, 1]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.flatMap_cons, ih, List.replicate_succ, List.flatten_cons]
    simp [bc]

theorem Bn_split (pre : List Bool) (k : ℕ) :
    Bn (pre ++ false :: List.replicate k true) =
      (List.replicate k [0, 1]).flatten ++ [1, 1] ++ Bn pre := by
  simp only [Bn, List.reverse_append, List.reverse_cons, List.reverse_replicate, List.reverse_nil, List.nil_append,
    List.singleton_append, fm_true, List.flatMap_cons, List.append_assoc]
  simp [bc]

theorem Bn_split' (pre : List Bool) (k : ℕ) :
    Bn (pre ++ true :: List.replicate k false) =
      (List.replicate k [1, 1]).flatten ++ [0, 1] ++ Bn pre := by
  simp only [Bn, List.reverse_append, List.reverse_cons, List.reverse_replicate, List.reverse_nil, List.nil_append,
    List.singleton_append, fm_false, List.flatMap_cons, List.append_assoc]
  simp [bc]

/-- `Q` in the rep form. -/
theorem qrun2 (n : ℕ) (L W : ListBlank (Fin 2)) :
    Run m68 ⟨qQ, Tape.mk' L ((rep 1 (n + 1) (rep 0 3 W)).cons 0)⟩
      ⟨qA1, Tape.mk' (rep 0 3 (rep 1 (n + 1) (L.cons 0))) W⟩ := by
  have h := qrun n L W
  refine Run.trans (Run.eq ?e1) (h.trans (Run.eq ?e2))
  case e1 =>
    simp only [app_append, app_cons, app_nil]
    rfl
  case e2 =>
    simp only [app_append, app_cons, app_nil]
    rw [rep_succ' 1 n]
    rfl

theorem flat11 (k : ℕ) : (List.replicate k [(1 : Fin 2), 1]).flatten = List.replicate (2 * k) 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, show 2 * (k + 1) = 2 + 2 * k by omega, List.replicate_add]
    rfl

/-- The right part of the tape at the start of a round: gap, `E`, gap, `D`, gap and what follows (the tally). -/
def Rt (a b c d : ℕ) (T : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  rep 0 3 (blkB a b (rep 0 2 (blkB c d (rep 0 3 T))))

/-- The configuration at the start of a tick: `K0` on the last cell of `B`, which holds the bits `bs`. -/
def RS (bs : List Bool) (a b c d : ℕ) (T : ListBlank (Fin 2)) : Cfg 68 2 :=
  ⟨qK0, mkL ((app (Bn bs) B0).cons 1) (Rt a b c d T)⟩

/-- One tick of the odometer and of the counter, when the odometer does not overflow. -/
theorem tick (pre : List Bool) (k a b c d : ℕ) (T : ListBlank (Fin 2)) :
    Run m68 (RS (pre ++ false :: List.replicate k true) a b c d T)
      (RS (pre ++ true :: List.replicate k false) (cstep a b c d).1 (cstep a b c d).2.1 (cstep a b c d).2.2.1
        (cstep a b c d).2.2.2 T) := by
  set L0 : ListBlank (Fin 2) := app (Bn pre) B0 with hL0
  set Y : ListBlank (Fin 2) := blkB a b (rep 0 2 (blkB c d (rep 0 3 T))) with hY
  have hc := carry k L0 (rep 0 3 Y)
  have hq := qrun2 (2 * k) ((L0.cons 1)) Y
  have ha := advance a b c d (rep 1 (2 * k + 1) ((L0.cons 1).cons 0)) T
  unfold RS Rt
  rw [Bn_split, Bn_split', flat11]
  refine Run.trans (Run.eq ?e1) (hc.trans (Run.trans (Run.eq ?e2) (hq.trans (Run.trans (Run.eq ?e3) (ha.trans (Run.eq ?e4))))))
  case e1 =>
    simp only [app_append, app_cons, app_nil, mkL_cons]
    rfl
  case e2 =>
    simp only [List.singleton_append, app_cons, app_append]
    rfl
  case e3 => rfl
  case e4 =>
    rw [rep_succ]
    simp only [mkL_cons, app_append, List.append_assoc, app_cons]
    rfl

/-! ## The overflow -/

/-- The carry goes through all `k` bits and the guard: `K0` ends as `G1`, two cells left of the guard. -/
theorem carry_all (k : ℕ) (R : ListBlank (Fin 2)) :
    Run m68 ⟨qK0, mkL (app ([1] ++ (List.replicate k [0, 1]).flatten ++ [1]) B0) R⟩
      ⟨qG1, mkL B0 ((((rep 1 (2 * k + 1) R).cons 0).cons 1))⟩ := by
  induction k generalizing R with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append]
    nrm
    go
    go
    go
    refine Run.eq ?_
    rfl
  | succ k ih =>
    have h := ih ((R.cons 1).cons 1)
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.append_assoc, List.nil_append]
    nrm
    stp sK0_1
    stp sK1_0
    have e : rep 1 (2 * (k + 1) + 1) R = rep 1 (2 * k + 1) ((R.cons 1).cons 1) := by
      show rep 1 (2 * (k + 1) + 1) R = rep 1 (2 * k + 1) (rep 1 2 R)
      rw [← rep_add]
      congr 1
    rw [e]
    simp only [mkL_cons, mk'_cons, app_cons, app_nil, List.singleton_append, List.cons_append, List.nil_append, List.append_assoc] at h
    exact h

end ConjectureMachines.Wieferich
