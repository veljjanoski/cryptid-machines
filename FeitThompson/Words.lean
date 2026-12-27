/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.Table

/-!
# Word helpers

`app l L` puts the cells of the list `l` (nearest cell first) in front of the half tape `L`.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The cells of `l`, nearest first, in front of `L`. -/
def app (l : List (Fin 2)) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) := ListBlank.append l L

@[simp] theorem app_nil (L : ListBlank (Fin 2)) : app [] L = L := rfl

@[simp] theorem app_cons (a : Fin 2) (l : List (Fin 2)) (L : ListBlank (Fin 2)) :
    app (a :: l) L = (app l L).cons a := rfl

theorem app_append (l₁ l₂ : List (Fin 2)) (L : ListBlank (Fin 2)) :
    app (l₁ ++ l₂) L = app l₁ (app l₂ L) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem rep_eq_app (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) : rep a k L = app (List.replicate k a) L := rfl

/-- One step with the cell lemma `lem`, then normalise the tape so that the next cell is visible. -/
macro "stp " lem:ident : tactic =>
  `(tactic| (refine Run.step ($lem _ _) ?_; simp only [mkL_cons, mk'_cons, app_cons, app_nil]))

/-- Normalise the head cell of the goal's start configuration. -/
macro "nrm" : tactic => `(tactic| try simp only [mkL_cons, mk'_cons, app_cons, app_nil, List.cons_append, List.nil_append])

end ConjectureMachines.FeitThompson
