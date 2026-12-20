import Cubes114.Tape4

/-! # Primitive gadgets, part C3c: decrement of a register that is not the last one -/

namespace Cubes114
open ConjectureMachines
open StateTransition

section
variable {N : ℕ}

/-- no two zeros in a row, starting after a cell holding `a`, and the last cell is a `1` -/
def ND : Fin 2 → List (Fin 2) → Prop
  | a, [] => a = 1
  | a, b :: C => (a = 0 → b ≠ 0) ∧ ND b C

theorem ND_of_Scan {C : List (Fin 2)} (h : Scan C) : ND 1 C := by
  induction h with
  | nil => rfl
  | one _ ih => exact ⟨fun h => absurd h (by decide), ih⟩
  | zeroOne _ ih => exact ⟨fun h => absurd h (by decide), fun _ => by decide, ih⟩

/-- the shifting copy loop `R / W / P` of the decrement -/
def DecShift (M : Machine N 2) (Rf Wf Pf : Fin 2 → Fin N) (sk : Fin N) : Prop :=
  (∀ a b : Fin 2, (a = 0 → b ≠ 0) → M.transition (Rf a) b = some (b, .left, Wf b)) ∧
  M.transition (Rf 0) 0 = some (0, .left, sk) ∧
  (∀ y b : Fin 2, M.transition (Wf y) b = some (y, .right, Pf y)) ∧
  (∀ y b : Fin 2, M.transition (Pf y) b = some (b, .right, Rf y))

theorem shiftLoop (M : Machine N 2) {Rf Wf Pf : Fin 2 → Fin N} {sk : Fin N}
    (hg : DecShift M Rf Wf Pf sk) :
    ∀ (C : List (Fin 2)) (a : Fin 2) (Lf : List (Fin 2)), ND a C →
      Reaches (step M) ⟨Rf a, Tape.mk₂ (a :: Lf) C⟩
        ⟨sk, Tape.mk₂ (0 :: (C.reverse ++ Lf)) [0, 0]⟩ := by
  obtain ⟨hR, hS, hW, hP⟩ := hg
  intro C
  induction C with
  | nil =>
    intro a Lf h
    have ha : a = 1 := h
    subst ha
    have s1 := stepL M (1 :: Lf) ([] : List (Fin 2)) (by simpa using hR 1 0 (fun h => absurd h (by decide)))
    refine Reaches.trans' (reach_of_step M s1) ?_
    simp only [List.headI_cons, List.tail_cons, List.tail_nil]
    have s2 := stepR M Lf [1, 0] (by simpa using hW 0 1)
    refine Reaches.trans' (reach_of_step M s2) ?_
    simp only [List.tail_cons]
    have s3 := stepR M (0 :: Lf) [0] (by simpa using hP 0 0)
    refine Reaches.trans' (reach_of_step M s3) ?_
    simp only [List.tail_cons]
    have s4 := stepL M (0 :: 0 :: Lf) ([] : List (Fin 2)) (by simpa using hS)
    have := reach_of_step M s4
    simpa using this
  | cons b C ih =>
    intro a Lf h
    obtain ⟨h1, h2⟩ := h
    have s1 := stepL M (a :: Lf) (b :: C) (by simpa using hR a b h1)
    refine Reaches.trans' (reach_of_step M s1) ?_
    simp only [List.headI_cons, List.tail_cons]
    have s2 := stepR M Lf (a :: b :: C) (by simpa using hW b a)
    refine Reaches.trans' (reach_of_step M s2) ?_
    simp only [List.tail_cons]
    have s3 := stepR M (b :: Lf) (b :: C) (by simpa using hP b b)
    refine Reaches.trans' (reach_of_step M s3) ?_
    simp only [List.tail_cons]
    have := ih b (b :: Lf) h2
    simpa [List.append_assoc] using this

theorem rep_snoc2 (v : ℕ) : List.replicate v (1 : Fin 2) ++ [1, 1] = 1 :: 1 :: List.replicate v 1 := by
  have h : List.replicate v (1 : Fin 2) ++ [1, 1] = (List.replicate v 1 ++ [1]) ++ [1] := by simp
  rw [h, rep_snoc]
  simp [rep_snoc]

theorem encR_rev_head : ∀ ws : List ℕ, ws ≠ [] → ∃ T, (encR ws).reverse = 1 :: T
  | [], h => absurd rfl h
  | [v], _ => ⟨List.replicate (v + 1) 1, by simp [encR, blk, List.replicate_succ, rep_snoc2]⟩
  | v :: w :: t, _ => by
    obtain ⟨T, hT⟩ := encR_rev_head (w :: t) (List.cons_ne_nil _ _)
    refine ⟨T ++ 0 :: List.replicate (v + 2) 1, ?_⟩
    rw [encR_cons_ne v (List.cons_ne_nil _ _)]
    simp [hT, blk, List.replicate_succ, rep_snoc2]

def DecGen (M : Machine N 2) (d0 d1 d2 z1 z2 z3 sk r0 r1 f g e z0 : Fin N)
    (Rf Wf Pf : Fin 2 → Fin N) : Prop :=
  M.transition d0 1 = some (0, .right, d1) ∧ M.transition d1 1 = some (1, .right, d2) ∧
  M.transition d2 0 = some (0, .left, z1) ∧ M.transition d2 1 = some (1, .right, Rf 1) ∧
  M.transition z1 1 = some (1, .left, z2) ∧ M.transition z2 0 = some (1, .right, z3) ∧
  M.transition z3 1 = some (1, .left, z0) ∧ DecShift M Rf Wf Pf sk ∧
  M.transition sk 0 = some (0, .left, sk) ∧ M.transition sk 1 = some (1, .left, r0) ∧
  M.transition r0 1 = some (1, .left, r0) ∧ M.transition r0 0 = some (0, .left, r1) ∧
  M.transition r1 1 = some (1, .left, r0) ∧ M.transition r1 0 = some (0, .right, f) ∧
  M.transition f 0 = some (1, .right, g) ∧ M.transition g 1 = some (1, .left, e)

theorem decGen_zero (M : Machine N 2) {d0 d1 d2 z1 z2 z3 sk r0 r1 f g e z0 : Fin N}
    {Rf Wf Pf : Fin 2 → Fin N} (hg : DecGen M d0 d1 d2 z1 z2 z3 sk r0 r1 f g e z0 Rf Wf Pf)
    (pre : List ℕ) (w : ℕ) (t : List ℕ) :
    Reaches (step M) ⟨d0, lay pre (0 :: w :: t)⟩ ⟨z0, lay pre (0 :: w :: t)⟩ := by
  obtain ⟨hd0, hd1, hd2, -, hz1, hz2, hz3, -⟩ := hg
  obtain ⟨X, hX⟩ := encL_head pre
  have e1 : lay pre (0 :: w :: t) = Tape.mk₂ (0 :: X) (1 :: 1 :: 0 :: encR (w :: t)) := by
    simp only [lay, hX]
    rw [encR_cons_ne 0 (List.cons_ne_nil _ _)]
    simp [blk, List.replicate_succ]
  rw [e1]
  have s1 := stepR M (0 :: X) (1 :: 1 :: 0 :: encR (w :: t)) (by simpa using hd0)
  refine Reaches.trans' (reach_of_step M s1) ?_
  simp only [List.tail_cons]
  have s2 := stepR M (0 :: 0 :: X) (1 :: 0 :: encR (w :: t)) (by simpa using hd1)
  refine Reaches.trans' (reach_of_step M s2) ?_
  simp only [List.tail_cons]
  have s3 := stepL M (1 :: 0 :: 0 :: X) (0 :: encR (w :: t)) (by simpa using hd2)
  refine Reaches.trans' (reach_of_step M s3) ?_
  simp only [List.headI_cons, List.tail_cons]
  have s4 := stepL M (0 :: 0 :: X) (1 :: 0 :: encR (w :: t)) (by simpa using hz1)
  refine Reaches.trans' (reach_of_step M s4) ?_
  simp only [List.headI_cons, List.tail_cons]
  have s5 := stepR M (0 :: X) (0 :: 1 :: 0 :: encR (w :: t)) (by simpa using hz2)
  refine Reaches.trans' (reach_of_step M s5) ?_
  simp only [List.tail_cons]
  have s6 := stepL M (1 :: 0 :: X) (1 :: 0 :: encR (w :: t)) (by simpa using hz3)
  have := reach_of_step M s6
  simpa using this

theorem decGen_pos (M : Machine N 2) {d0 d1 d2 z1 z2 z3 sk r0 r1 f g e z0 : Fin N}
    {Rf Wf Pf : Fin 2 → Fin N} (hg : DecGen M d0 d1 d2 z1 z2 z3 sk r0 r1 f g e z0 Rf Wf Pf)
    (pre : List ℕ) (x w : ℕ) (t : List ℕ) :
    Reaches (step M) ⟨d0, lay pre ((x + 1) :: w :: t)⟩ ⟨e, lay pre (x :: w :: t)⟩ := by
  obtain ⟨hd0, hd1, -, hd2, -, -, -, hsh, hsk0, hsk1, hr0, hr0', hr1, hr1', hf, hgg⟩ := hg
  obtain ⟨X, hX⟩ := encL_head pre
  have hne : (w :: t) ≠ [] := List.cons_ne_nil _ _
  obtain ⟨Y, hY⟩ := encR_head hne
  obtain ⟨T, hT⟩ := encR_rev_head (w :: t) hne
  set E := encR (w :: t) with hE
  have hScanE : Scan E := Scan_encR _
  have hScanT : Scan T := by
    have := Scan_rev_encR (w :: t) hne
    rw [hT] at this
    exact this.of_one
  have hC : Scan (List.replicate x 1 ++ 0 :: E) := by
    refine (Scan_rep x).append ?_
    rw [hY] at hScanE ⊢
    exact hScanE.zero_cons
  have e1 : lay pre ((x + 1) :: w :: t) =
      Tape.mk₂ (0 :: X) (1 :: 1 :: 1 :: (List.replicate x 1 ++ 0 :: E)) := by
    simp only [lay, hX]
    rw [encR_cons_ne (x + 1) (List.cons_ne_nil _ _)]
    simp [blk, List.replicate_succ, hE]
  rw [e1]
  have s1 := stepR M (0 :: X) (1 :: 1 :: 1 :: (List.replicate x 1 ++ 0 :: E)) (by simpa using hd0)
  refine Reaches.trans' (reach_of_step M s1) ?_
  simp only [List.tail_cons]
  have s2 := stepR M (0 :: 0 :: X) (1 :: 1 :: (List.replicate x 1 ++ 0 :: E)) (by simpa using hd1)
  refine Reaches.trans' (reach_of_step M s2) ?_
  simp only [List.tail_cons]
  have s3 := stepR M (1 :: 0 :: 0 :: X) (1 :: (List.replicate x 1 ++ 0 :: E)) (by simpa using hd2)
  refine Reaches.trans' (reach_of_step M s3) ?_
  simp only [List.tail_cons]
  refine Reaches.trans' (shiftLoop M hsh (List.replicate x 1 ++ 0 :: E) 1 (1 :: 0 :: 0 :: X)
    (ND_of_Scan hC)) ?_
  -- the stop: `sk` walks left over two zeros to the last one of the data
  have eZ : (List.replicate x 1 ++ 0 :: E).reverse ++ (1 :: 0 :: 0 :: X) =
      1 :: ((T ++ 0 :: List.replicate (x + 1) 1) ++ 0 :: 0 :: X) := by
    have : E.reverse = 1 :: T := hT
    simp only [List.reverse_append, List.reverse_cons, List.reverse_replicate, this]
    simp [List.replicate_succ', List.append_assoc]
  rw [eZ]
  have t1 := stepL M (0 :: (1 :: ((T ++ 0 :: List.replicate (x + 1) 1) ++ 0 :: 0 :: X))) [0, 0]
    (by simpa using hsk0)
  refine Reaches.trans' (reach_of_step M t1) ?_
  simp only [List.headI_cons, List.tail_cons]
  have t2 := stepL M (1 :: ((T ++ 0 :: List.replicate (x + 1) 1) ++ 0 :: 0 :: X)) [0, 0, 0]
    (by simpa using hsk0)
  refine Reaches.trans' (reach_of_step M t2) ?_
  simp only [List.headI_cons, List.tail_cons]
  have t3 := stepL M ((T ++ 0 :: List.replicate (x + 1) 1) ++ 0 :: 0 :: X) [1, 0, 0, 0]
    (by simpa using hsk1)
  refine Reaches.trans' (reach_of_step M t3) ?_
  simp only [List.headI_cons, List.tail_cons]
  have hCc : Scan (T ++ 0 :: List.replicate (x + 1) 1) := by
    refine hScanT.append ?_
    simp only [List.replicate_succ]
    exact Scan.zeroOne (Scan_rep x)
  have rs := retScan M hr0 hr0' hr1 hCc (0 :: 0 :: X) (1 :: [0, 0, 0])
  refine Reaches.trans' rs ?_
  simp only [List.headI_cons, List.tail_cons, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.reverse_nil, List.nil_append]
  have u1 := stepL M (0 :: X) (0 :: ((List.replicate (x + 1) 1 ++ [0] ++ T.reverse) ++ 1 :: [0, 0, 0]))
    (by simpa using hr0')
  refine Reaches.trans' (reach_of_step M u1) ?_
  simp only [List.headI_cons, List.tail_cons]
  have u2 := stepR M X (0 :: 0 :: ((List.replicate (x + 1) 1 ++ [0] ++ T.reverse) ++ 1 :: [0, 0, 0]))
    (by simpa using hr1')
  refine Reaches.trans' (reach_of_step M u2) ?_
  simp only [List.headI_cons, List.tail_cons]
  have u3 := stepR M (0 :: X) (0 :: ((List.replicate (x + 1) 1 ++ [0] ++ T.reverse) ++ 1 :: [0, 0, 0]))
    (by simpa using hf)
  refine Reaches.trans' (reach_of_step M u3) ?_
  simp only [List.headI_cons, List.tail_cons]
  have eR : (List.replicate (x + 1) 1 ++ [0] ++ T.reverse) ++ 1 :: [0, 0, 0] =
      1 :: (List.replicate x 1 ++ 0 :: (T.reverse ++ [1]) ++ [0, 0, 0]) := by
    simp [List.replicate_succ, List.append_assoc]
  rw [eR]
  have u4 := stepL M (1 :: 0 :: X) (1 :: (List.replicate x 1 ++ 0 :: (T.reverse ++ [1]) ++ [0, 0, 0]))
    (by simpa using hgg)
  have := reach_of_step M u4
  simp only [List.headI_cons, List.tail_cons] at this
  have eF : lay pre (x :: w :: t) = Tape.mk₂ (0 :: X)
      (1 :: 1 :: (List.replicate x 1 ++ 0 :: (T.reverse ++ [1]))) := by
    simp only [lay, hX]
    rw [encR_cons_ne x (List.cons_ne_nil _ _)]
    have : E = (1 :: T).reverse := by rw [← hT, List.reverse_reverse]
    have h2 : encR (w :: t) = T.reverse ++ [1] := by simpa [hE] using this
    simp [blk, List.replicate_succ, h2, List.append_assoc]
  rw [eF]
  have eP : (1 :: 1 :: (List.replicate x 1 ++ 0 :: (T.reverse ++ [1]) ++ [0, 0, 0])) =
      (1 :: 1 :: (List.replicate x 1 ++ 0 :: (T.reverse ++ [1]))) ++ List.replicate 3 0 := by
    simp [List.append_assoc]
  rw [eP, mk₂_pad] at this
  exact this

end
end Cubes114
