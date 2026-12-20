import Cubes114.Tape3

/-! # Primitive gadgets, part C3b: scans that return over a register block, and the shifting decrement -/

namespace Cubes114
open ConjectureMachines
open StateTransition

section
variable {N : ℕ}

/-- cell strings made of the tokens `1` and `01` (no two zeros in a row, no trailing zero) -/
inductive Scan : List (Fin 2) → Prop
  | nil : Scan []
  | one {C : List (Fin 2)} : Scan C → Scan (1 :: C)
  | zeroOne {C : List (Fin 2)} : Scan C → Scan (0 :: 1 :: C)

theorem Scan.append {A B : List (Fin 2)} (hA : Scan A) (hB : Scan B) : Scan (A ++ B) := by
  induction hA with
  | nil => simpa using hB
  | one _ ih => exact Scan.one ih
  | zeroOne _ ih => exact Scan.zeroOne ih

theorem Scan_rep (n : ℕ) : Scan (List.replicate n (1 : Fin 2)) := by
  induction n with
  | zero => exact Scan.nil
  | succ n ih => simpa [List.replicate_succ] using Scan.one ih

theorem Scan.of_one {C : List (Fin 2)} (h : Scan (1 :: C)) : Scan C := by
  cases h with
  | one h => exact h

theorem Scan.zero_cons {C : List (Fin 2)} (h : Scan (1 :: C)) : Scan (0 :: 1 :: C) :=
  Scan.zeroOne h.of_one

/-- the cells of registers `ws` (first register first) are a scan string -/
theorem Scan_encR : ∀ ws : List ℕ, Scan (encR ws)
  | [] => Scan.nil
  | [v] => by simpa [encR, blk] using Scan_rep (v + 2)
  | v :: w :: t => by
    have ih := Scan_encR (w :: t)
    rw [encR_cons_ne v (List.cons_ne_nil _ _)]
    have h0 : Scan (0 :: encR (w :: t)) := by
      obtain ⟨Y, hY⟩ := encR_head (show (w :: t) ≠ [] from List.cons_ne_nil _ _)
      rw [hY] at ih ⊢
      exact ih.zero_cons
    exact (Scan_rep (v + 2)).append h0

/-- the same cells read from the right are a scan string too (the cell list of `encR` is a palindrome of tokens) -/
theorem Scan_rev_encR : ∀ ws : List ℕ, ws ≠ [] → Scan (encR ws).reverse
  | [], h => absurd rfl h
  | [v], _ => by simpa [encR, blk] using Scan_rep (v + 2)
  | v :: w :: t, _ => by
    have ih := Scan_rev_encR (w :: t) (List.cons_ne_nil _ _)
    rw [encR_cons_ne v (List.cons_ne_nil _ _)]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil]
    have h0 : Scan (0 :: List.replicate (v + 2) (1 : Fin 2)) := by
      have := Scan_rep (v + 2)
      simp only [List.replicate_succ] at this ⊢
      exact this.zero_cons
    simpa [blk, List.append_assoc] using ih.append h0

/-- return scan: state `r0` walks left over a scan string, crossing each `0` through `r1` -/
theorem retScan (M : Machine N 2) {r0 r1 : Fin N} (h1 : M.transition r0 1 = some (1, .left, r0))
    (h2 : M.transition r0 0 = some (0, .left, r1)) (h3 : M.transition r1 1 = some (1, .left, r0))
    {C : List (Fin 2)} (hC : Scan C) :
    ∀ (Y R : List (Fin 2)),
      Reaches (step M) ⟨r0, Tape.mk₂ (C ++ Y).tail ((C ++ Y).headI :: R)⟩
        ⟨r0, Tape.mk₂ Y.tail (Y.headI :: (C.reverse ++ R))⟩ := by
  induction hC with
  | nil =>
    intro Y R
    simp only [List.nil_append, List.reverse_nil]
    exact Relation.ReflTransGen.refl
  | @one C hC ih =>
    intro Y R
    have s1 := stepL M (C ++ Y) (1 :: R) (by simpa using h1)
    refine Reaches.trans' (reach_of_step M (by simpa using s1)) ?_
    have := ih Y (1 :: R)
    simpa using this
  | @zeroOne C hC ih =>
    intro Y R
    have s1 := stepL M (1 :: (C ++ Y)) (0 :: R) (by simpa using h2)
    refine Reaches.trans' (reach_of_step M (by simpa using s1)) ?_
    have s2 := stepL M (C ++ Y) (1 :: 0 :: R) (by simpa using h3)
    refine Reaches.trans' (reach_of_step M (by simpa using s2)) ?_
    have := ih Y (1 :: 0 :: R)
    simpa using this

end
end Cubes114
