/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Core12.Core

/-!
# Helpers for generated runs

The generated proofs follow a run op by op. An op is one step or one sweep, stated with the
whole tape written out as nested `rep`s; `lb` proves that two such half tapes are equal.
-/
namespace ConjectureMachines.Core12

open Turing (Dir)
open StateTransition

variable {n : ℕ}

theorem cons_eq_rep (a : Fin 2) (L : ListBlank (Fin 2)) : L.cons a = rep a 1 L := rfl

theorem rep_rep (a : Fin 2) (j k : ℕ) (L : ListBlank (Fin 2)) : rep a j (rep a k L) = rep a (j + k) L :=
  (rep_add a j k L).symm

theorem rep_zero_B0 (k : ℕ) : rep 0 k B0 = B0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, ih, B0_cons_zero]

theorem rep_congr {a : Fin 2} {k k' : ℕ} {X X' : ListBlank (Fin 2)} (h1 : k = k') (h2 : X = X') :
    rep a k X = rep a k' X' := by
  subst h1 h2
  rfl

/-- Equality of two half tapes written with `rep` and `cons`. -/
macro "lb" : tactic =>
  `(tactic| first
    | ((try simp only [cons_eq_rep, rep_rep, rep_zero, rep_zero_B0, Nat.reduceAdd, Nat.add_zero, Nat.zero_add]);
       (repeat' (first | with_reducible rfl | apply rep_congr)); all_goals omega)
    | ((try simp only [cons_eq_rep, rep_rep, rep_zero, rep_zero_B0]);
       (repeat' (first | rfl | apply rep_congr)); all_goals omega))

theorem cfg_pp {q : Fin n} {X X' Y Y' : ListBlank (Fin 2)} (h1 : X = X') (h2 : Y = Y') :
    (⟨q, Tape.mk' X Y⟩ : Cfg n 2) = ⟨q, Tape.mk' X' Y'⟩ := by
  subst h1 h2
  rfl

theorem cfg_ll {q : Fin n} {X X' Y Y' : ListBlank (Fin 2)} (h1 : X = X') (h2 : Y = Y') :
    (⟨q, mkL X Y⟩ : Cfg n 2) = ⟨q, mkL X' Y'⟩ := by
  subst h1 h2
  rfl

/-- From the form "head = first cell of the left side" to the form "head = first cell of the right side". -/
theorem cfg_lp {q : Fin n} (b : Fin 2) {X X' Y Y' : ListBlank (Fin 2)} (h1 : X = rep b 1 X')
    (h2 : rep b 1 Y = Y') : (⟨q, mkL X Y⟩ : Cfg n 2) = ⟨q, Tape.mk' X' Y'⟩ := by
  subst h1 h2
  show (⟨q, mkL (X'.cons b) Y⟩ : Cfg n 2) = ⟨q, Tape.mk' X' (Y.cons b)⟩
  rw [mkL_cons, mk'_cons]

theorem cfg_pl {q : Fin n} (b : Fin 2) {X X' Y Y' : ListBlank (Fin 2)} (h1 : rep b 1 X = X')
    (h2 : Y = rep b 1 Y') : (⟨q, Tape.mk' X Y⟩ : Cfg n 2) = ⟨q, mkL X' Y'⟩ := by
  subst h1 h2
  show (⟨q, Tape.mk' X (Y'.cons b)⟩ : Cfg n 2) = ⟨q, mkL (X.cons b) Y'⟩
  rw [mkL_cons, mk'_cons]

/-- One step to the right. -/
theorem opR {M : Machine n 2} {q q' : Fin n} {a w : Fin 2}
    (h : M.transition q a = some (w, .right, q')) (L R : ListBlank (Fin 2)) {c c' : Cfg n 2}
    (h1 : c = ⟨q, Tape.mk' L (rep a 1 R)⟩) (h2 : Run M ⟨q', Tape.mk' (rep w 1 L) R⟩ c') : Run M c c' := by
  subst h1
  refine Run.step ?_ h2
  show step M ⟨q, Tape.mk' L (R.cons a)⟩ = _
  rw [mk'_cons]
  exact stepR h L R

/-- One step to the left, the cell on the left is known. -/
theorem opL {M : Machine n 2} {q q' : Fin n} {a w : Fin 2}
    (h : M.transition q a = some (w, .left, q')) (b : Fin 2) (L R : ListBlank (Fin 2)) {c c' : Cfg n 2}
    (h1 : c = ⟨q, Tape.mk' (rep b 1 L) (rep a 1 R)⟩)
    (h2 : Run M ⟨q', Tape.mk' L (rep b 1 (rep w 1 R))⟩ c') : Run M c c' := by
  subst h1
  refine Run.step ?_ h2
  show step M ⟨q, Tape.mk' (L.cons b) (R.cons a)⟩ = some ⟨q', Tape.mk' L ((R.cons w).cons b)⟩
  rw [mk'_cons, mk'_cons, stepL h, mkL_cons]

/-- One step to the left, the cell on the left is not known. -/
theorem opL' {M : Machine n 2} {q q' : Fin n} {a w : Fin 2}
    (h : M.transition q a = some (w, .left, q')) (L R : ListBlank (Fin 2)) {c c' : Cfg n 2}
    (h1 : c = ⟨q, Tape.mk' L (rep a 1 R)⟩) (h2 : Run M ⟨q', mkL L (rep w 1 R)⟩ c') : Run M c c' := by
  subst h1
  refine Run.step ?_ h2
  show step M ⟨q, Tape.mk' L (R.cons a)⟩ = _
  rw [mk'_cons]
  exact stepL h L R

/-- A sweep to the right over `k` cells. -/
theorem swR {M : Machine n 2} {q : Fin n} {a w : Fin 2}
    (h : M.transition q a = some (w, .right, q)) (k : ℕ) (L R : ListBlank (Fin 2)) {c c' : Cfg n 2}
    (h1 : c = ⟨q, Tape.mk' L (rep a k R)⟩) (h2 : Run M ⟨q, Tape.mk' (rep w k L) R⟩ c') : Run M c c' := by
  subst h1
  exact Run.sweep (sweepR (fun L R => stepR h L R) k L R) h2

/-- A sweep to the left over `k` cells. -/
theorem swL {M : Machine n 2} {q : Fin n} {a w : Fin 2}
    (h : M.transition q a = some (w, .left, q)) (k : ℕ) (L R : ListBlank (Fin 2)) {c c' : Cfg n 2}
    (h1 : c = ⟨q, mkL (rep a k L) R⟩) (h2 : Run M ⟨q, mkL L (rep w k R)⟩ c') : Run M c c' := by
  subst h1
  exact Run.sweep (sweepL (fun L R => stepL h L R) k L R) h2

end ConjectureMachines.Core12
