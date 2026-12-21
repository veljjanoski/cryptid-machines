/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhEnd

/-!
# Phase lemmas: the end of a column — failure (erase everything) and success (advance the cursor)
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

theorem cfg_blanks (q : Fin 67) (L A : List Cell) (n : ℕ) :
    cfg q L (A ++ List.replicate n yB) = cfg q L A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc, cfg_padR, ih]

theorem cfg_blanks' (q : Fin 67) (L A Bs : List Cell) (h : ∀ x ∈ Bs, x = yB) :
    cfg q L (A ++ Bs) = cfg q L A := by
  have : Bs = List.replicate Bs.length yB := (List.eq_replicate_iff.2 ⟨rfl, h⟩)
  rw [this, cfg_blanks]

/-- Erase the cells `Q` going left, then stop on `stop`. -/
theorem erase_sweep (q : Fin 67) (P : Cell → Prop)
    (hP : ∀ a, P a → mU.transition q a = some (yB, .left, q)) (Q : List Cell) (hQ : ∀ a ∈ Q, P a)
    (stop : Cell) (M : List Cell) (c : Cell) (L R : List Cell) (e : c :: L = Q ++ stop :: M) :
    Run mU (cfg q L (c :: R)) (cfg q M (stop :: (List.replicate Q.length yB ++ R))) := by
  cases Q with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simpa using Run.refl _
  | cons a Q' =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have s := sweepL' (q := q) (fun _ => yB) P hP Q' (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
      c (hQ c List.mem_cons_self) stop M R
    have e1 : (List.map (fun _ => yB) Q'.reverse ++ yB :: R) = List.replicate (Q'.length + 1) yB ++ R := by
      rw [List.map_const', List.length_reverse, List.replicate_succ', List.append_assoc]
      rfl
    rw [e1] at s
    exact s

theorem tr_ERZ2_z : ∀ a, IsZ a → mU.transition qERZ2 a = some (yB, .left, qERZ2) := by decide
theorem tr_ERZ3_x : ∀ a, IsXC a → mU.transition qERZ3 a = some (yB, .left, qERZ3) := by decide
theorem tr_GOL5_nb : ∀ a, a ≠ yB → mU.transition qGOL5 a = some (a, .left, qGOL5) := by decide
theorem tr_GOL5_b : mU.transition qGOL5 yB = some (yB, .right, qINC) := by decide

/-- The failed column: everything but the string is erased and the machine is back at the first character. -/
theorem reject_run (s : Str) (Zs : List Cell) (hZ : ∀ a ∈ Zs, IsZ a) (XR : List Cell)
    (hXR : ∀ a ∈ XR, IsXC a) (hne : XR ≠ []) (c : Cell) (L : List Cell)
    (e : c :: L = Zs.reverse ++ yG :: (XR ++ yG :: ((enc s).reverse ++ [yB]))) :
    Run mU (cfg qERZ2 L [c, yB]) (cfg qINC [yB] (enc s ++ [yG])) := by
  have hZr : ∀ a ∈ Zs.reverse, IsZ a := fun a ha => hZ a (List.mem_reverse.1 ha)
  have r1 := erase_sweep qERZ2 IsZ tr_ERZ2_z Zs.reverse hZr yG (XR ++ yG :: ((enc s).reverse ++ [yB])) c L [yB] e
  refine Run.trans r1 ?_
  obtain ⟨m1, XR', hXR'⟩ : ∃ m1 XR', XR = m1 :: XR' := by
    cases XR with
    | nil => exact absurd rfl hne
    | cons m XR' => exact ⟨m, XR', rfl⟩
  subst hXR'
  simp only [List.cons_append]
  refine Run.step (d_ERZ2_G m1 (XR' ++ yG :: ((enc s).reverse ++ [yB])) _) ?_
  have r3 := erase_sweep qERZ3 IsXC tr_ERZ3_x (m1 :: XR') hXR yG ((enc s).reverse ++ [yB]) m1
    (XR' ++ yG :: ((enc s).reverse ++ [yB])) (yB :: (List.replicate Zs.reverse.length yB ++ [yB])) (by simp)
  refine Run.trans r3 ?_
  obtain ⟨c2, L2, hcl⟩ : ∃ c2 L2, (enc s).reverse ++ [yB] = c2 :: L2 := by
    cases h : (enc s).reverse with
    | nil => exact ⟨yB, [], rfl⟩
    | cons c L'' => exact ⟨c, L'' ++ [yB], by simp⟩
  rw [hcl]
  refine Run.step (d_ERZ3_G c2 L2 _) ?_
  have hP : ∀ a ∈ (enc s).reverse, a ≠ yB := fun a ha => IsS_ne (enc_IsS s a (List.mem_reverse.1 ha))
  have g := goBack tr_GOL5_nb tr_GOL5_b (enc s).reverse hP c2 L2
    (yG :: (List.replicate (m1 :: XR').length yB ++ yB :: (List.replicate Zs.reverse.length yB ++ [yB]))) hcl.symm
  refine Run.trans g ?_
  rw [List.reverse_reverse]
  have : ∀ x ∈ List.replicate (m1 :: XR').length yB ++ yB :: (List.replicate Zs.reverse.length yB ++ [yB]), x = yB := by
    intro x hx
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hx
    rcases hx with ⟨_, h⟩ | h | ⟨_, h⟩ | h <;> simp_all
  have e2 : enc s ++ yG :: (List.replicate (m1 :: XR').length yB ++ yB :: (List.replicate Zs.reverse.length yB ++ [yB])) =
      (enc s ++ [yG]) ++ (List.replicate (m1 :: XR').length yB ++ yB :: (List.replicate Zs.reverse.length yB ++ [yB])) := by
    simp
  rw [e2, cfg_blanks' _ _ _ _ this]
  exact Run.refl _

end ConjectureMachines.UC
