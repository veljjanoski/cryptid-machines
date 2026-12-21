/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.Logical
import UnionClosed.Strings

/-!
# Configurations of the logical machine in list form

`cfg q L R`: state `q`; `L` are the cells to the left of the head (nearest first); `R` are the cells from the
head to the right (the head is the first of `R`). Cells past the ends of the lists are blank.
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

abbrev Cell := Fin 17

def cfg (q : Fin 67) (L R : List Cell) : Cfg 67 17 := ⟨q, Tape.mk' (ListBlank.mk L) (ListBlank.mk R)⟩

theorem mk_pad (l : List Cell) : ListBlank.mk (l ++ [yB]) = ListBlank.mk l :=
  ListBlank.mk_append_replicate_default l 1

theorem cfg_nil_L (q : Fin 67) (R : List Cell) : cfg q [] R = cfg q [yB] R := by
  unfold cfg
  have := mk_pad []
  simp only [List.nil_append] at this
  rw [this]

theorem cfg_nil_R (q : Fin 67) (L : List Cell) : cfg q L [] = cfg q L [yB] := by
  unfold cfg
  have := mk_pad []
  simp only [List.nil_append] at this
  rw [this]

/-- A trailing blank on the left list is invisible. -/
theorem cfg_padL (q : Fin 67) (L R : List Cell) : cfg q (L ++ [yB]) R = cfg q L R := by
  unfold cfg
  rw [mk_pad]

theorem cfg_padR (q : Fin 67) (L R : List Cell) : cfg q L (R ++ [yB]) = cfg q L R := by
  unfold cfg
  rw [mk_pad]

theorem cfg_cons (q : Fin 67) (a : Cell) (L R : List Cell) :
    cfg q L (a :: R) = ⟨q, ⟨a, ListBlank.mk L, ListBlank.mk R⟩⟩ := by
  simp [cfg, Tape.mk', ListBlank.head_mk, ListBlank.tail_mk]

theorem stepR' {q q' : Fin 67} {a b : Cell} (h : mU.transition q a = some (b, .right, q'))
    (L R : List Cell) : step mU (cfg q L (a :: R)) = some (cfg q' (b :: L) R) := by
  rw [cfg_cons, stepR h]; rfl

theorem stepL' {q q' : Fin 67} {a b : Cell} (h : mU.transition q a = some (b, .left, q'))
    (c : Cell) (L R : List Cell) : step mU (cfg q (c :: L) (a :: R)) = some (cfg q' L (c :: b :: R)) := by
  have e : cfg q (c :: L) (a :: R) = ⟨q, ⟨a, ListBlank.mk (c :: L), ListBlank.mk R⟩⟩ := cfg_cons _ _ _ _
  rw [e, stepL h]
  simp [cfg, mkL, Tape.mk', ListBlank.head_mk, ListBlank.tail_mk, ListBlank.cons_mk]

theorem stepN' {q : Fin 67} {a : Cell} (h : mU.transition q a = none) (L R : List Cell) :
    step mU (cfg q L (a :: R)) = none := by
  rw [cfg_cons, stepN h]

/-- Cross the cells of `l` to the right in state `q`, rewriting each cell `a` to `f a`. -/
theorem sweepR' {q : Fin 67} (f : Cell → Cell) (P : Cell → Prop)
    (h : ∀ a, P a → mU.transition q a = some (f a, .right, q))
    (l : List Cell) (hl : ∀ a ∈ l, P a) (L R : List Cell) :
    Run mU (cfg q L (l ++ R)) (cfg q ((l.map f).reverse ++ L) R) := by
  induction l generalizing L with
  | nil => exact Run.refl _
  | cons a l ih =>
    refine Run.step (stepR' (h a (hl a (List.mem_cons_self))) L (l ++ R)) ?_
    have := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (f a :: L)
    simpa using this

/-- Cross the cells `a :: l` going left (`a` is the head cell, `l` the cells to its left, nearest first), then
stand on `c`. -/
theorem sweepL' {q : Fin 67} (f : Cell → Cell) (P : Cell → Prop)
    (h : ∀ a, P a → mU.transition q a = some (f a, .left, q))
    (l : List Cell) (hl : ∀ a ∈ l, P a) (a : Cell) (ha : P a) (c : Cell) (L R : List Cell) :
    Run mU (cfg q (l ++ c :: L) (a :: R)) (cfg q L (c :: ((l.reverse.map f) ++ f a :: R))) := by
  induction l generalizing a R with
  | nil =>
    exact Run.step (stepL' (h a ha) c L R) (Run.refl _)
  | cons x l ih =>
    refine Run.step (stepL' (h a ha) x (l ++ c :: L) R) ?_
    have := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x (hl x List.mem_cons_self) (f a :: R)
    simpa using this

end ConjectureMachines.UC
