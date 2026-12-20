import Cubes114.Tape2

/-! # Primitive gadgets, part C3a: decrement of the last register -/

namespace Cubes114
open ConjectureMachines
open StateTransition

section
variable {N : ℕ}

theorem mk₂_pad (L R : List (Fin 2)) (n : ℕ) : Tape.mk₂ L (R ++ List.replicate n 0) = Tape.mk₂ L R := by
  simp only [Tape.mk₂]
  have := ListBlank.mk_append_replicate_default R n
  exact congrArg (fun l => Tape.mk' (ListBlank.mk L) l) this

def DecLast (M : Machine N 2) (d0 d1 d2 zl z0 sc w rr n : Fin N) : Prop :=
  M.transition d0 1 = some (1, .right, d1) ∧ M.transition d1 1 = some (1, .right, d2) ∧
    M.transition d2 0 = some (0, .left, zl) ∧ M.transition zl 1 = some (1, .left, z0) ∧
    M.transition d2 1 = some (1, .right, sc) ∧ M.transition sc 1 = some (1, .right, sc) ∧
    M.transition sc 0 = some (0, .left, w) ∧ M.transition w 1 = some (0, .left, rr) ∧
    M.transition rr 1 = some (1, .left, rr) ∧ M.transition rr 0 = some (0, .right, n)

theorem decLast_zero (M : Machine N 2) {d0 d1 d2 zl z0 sc w rr n : Fin N}
    (hg : DecLast M d0 d1 d2 zl z0 sc w rr n) (pre post : List ℕ) :
    Reaches (step M) ⟨d0, lay pre (0 :: post)⟩ ⟨z0, lay pre (0 :: post)⟩ :=
  zeroTest M hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 pre post

theorem decLast_pos (M : Machine N 2) {d0 d1 d2 zl z0 sc w rr n : Fin N}
    (hg : DecLast M d0 d1 d2 zl z0 sc w rr n) (pre : List ℕ) (v : ℕ) :
    Reaches (step M) ⟨d0, lay pre [v + 1]⟩ ⟨n, lay pre [v]⟩ := by
  obtain ⟨h0, h1, -, -, h2, h3, h4, h5, h6, h7⟩ := hg
  obtain ⟨X, hX⟩ := encL_head pre
  have e1 : lay pre [v + 1] = Tape.mk₂ (0 :: X) (1 :: 1 :: 1 :: List.replicate v 1) := by
    simp [lay, hX, encR, blk, List.replicate_succ]
  rw [e1]
  have s1 := stepR M (0 :: X) (1 :: 1 :: 1 :: List.replicate v 1) (by simpa using h0)
  have s2 := stepR M (1 :: 0 :: X) (1 :: 1 :: List.replicate v 1) (by simpa using h1)
  have s3 := stepR M (1 :: 1 :: 0 :: X) (1 :: List.replicate v 1) (by simpa using h2)
  refine Reaches.trans' (reach_of_step M s1) (Reaches.trans' (reach_of_step M s2) (Reaches.trans' (reach_of_step M s3) ?_))
  simp only [List.tail_cons]
  have sc := scanR M h3 v (1 :: 1 :: 1 :: 0 :: X) []
  rw [List.append_nil] at sc
  refine Reaches.trans' sc ?_
  rw [rep_cons v (1 :: 1 :: 0 :: X)]
  have s4 := stepL M (1 :: (List.replicate v 1 ++ 1 :: 1 :: 0 :: X)) [] (by simpa using h4)
  refine Reaches.trans' (reach_of_step M s4) ?_
  simp only [List.headI_cons, List.tail_cons, List.tail_nil]
  rw [rep_cons v (1 :: 0 :: X)]
  have s5 := stepL M (1 :: (List.replicate v 1 ++ 1 :: 0 :: X)) [1, 0] (by simpa using h5)
  refine Reaches.trans' (reach_of_step M s5) ?_
  simp only [List.headI_cons, List.tail_cons]
  have eR : List.replicate v (1 : Fin 2) ++ 1 :: 0 :: X = List.replicate (v + 1) 1 ++ 0 :: X := by
    simp [List.replicate_succ']
  rw [eR]
  refine Reaches.trans' (scanL M h6 (v + 1) (0 :: X) [0, 0]) ?_
  simp only [List.headI_cons, List.tail_cons]
  have s6 := stepR M X (0 :: (List.replicate (v + 1 + 1) 1 ++ [0, 0])) (by simpa using h7)
  have := reach_of_step M s6
  have e2 : Tape.mk₂ (0 :: X) (List.replicate (v + 1 + 1) 1 ++ [0, 0]) = lay pre [v] := by
    have h := mk₂_pad (0 :: X) (List.replicate (v + 2) 1) 2
    have e : List.replicate 2 (0 : Fin 2) = [0, 0] := rfl
    rw [e] at h
    exact h.trans (by simp [lay, hX, encR, blk])
  simpa [e2] using this


/-! ## increment of a register that is not the last one: shift the whole tail one cell to the right -/

def IncGen (M : Machine N 2) (i0 c1 c0 r0 r1 f g e : Fin N) : Prop :=
  M.transition i0 1 = some (0, .right, c1) ∧ M.transition c1 1 = some (1, .right, c1) ∧
    M.transition c1 0 = some (1, .right, c0) ∧ M.transition c0 1 = some (0, .right, c1) ∧
    M.transition c0 0 = some (0, .left, r0) ∧ M.transition r0 1 = some (1, .left, r0) ∧
    M.transition r0 0 = some (0, .left, r1) ∧ M.transition r1 1 = some (1, .left, r0) ∧
    M.transition r1 0 = some (0, .right, f) ∧ M.transition f 0 = some (1, .right, g) ∧
    M.transition g 1 = some (1, .left, e)

/-- the cells written by the forward pass, nearest first: the first block has `j + 2` ones -/
def fwdCells : List ℕ → ℕ → List (Fin 2)
  | [], j => List.replicate (j + 2) 1
  | w :: ws, j => fwdCells ws w ++ 0 :: List.replicate (j + 2) 1

theorem fwdCells_rev : ∀ (ws : List ℕ) (j : ℕ), (fwdCells ws j).reverse = encR (j :: ws)
  | [], j => by simp [fwdCells, encR, blk]
  | w :: ws, j => by
    rw [encR_cons_ne j (List.cons_ne_nil _ _)]
    simp [fwdCells, fwdCells_rev ws w, blk]

theorem fwdCells_cons : ∀ (ws : List ℕ) (j : ℕ), ∃ Gt, fwdCells ws j = 1 :: Gt
  | [], j => ⟨List.replicate (j + 1) 1, by simp [fwdCells, List.replicate_succ]⟩
  | w :: ws, j => by
    obtain ⟨Gt, h⟩ := fwdCells_cons ws w
    exact ⟨Gt ++ 0 :: List.replicate (j + 2) 1, by simp [fwdCells, h]⟩

theorem incFwd (M : Machine N 2) {c1 c0 : Fin N}
    (h1 : M.transition c1 1 = some (1, .right, c1)) (h2 : M.transition c1 0 = some (1, .right, c0))
    (h3 : M.transition c0 1 = some (0, .right, c1)) :
    ∀ (ws : List ℕ) (j : ℕ) (A : List (Fin 2)),
      Reaches (step M) ⟨c1, Tape.mk₂ A (List.replicate (j + 1) 1 ++ sepR ws)⟩
        ⟨c0, Tape.mk₂ (fwdCells ws j ++ A) []⟩ := by
  intro ws
  induction ws with
  | nil =>
    intro j A
    refine Reaches.trans' (scanR M h1 (j + 1) A (sepR [])) ?_
    have s := stepR M (List.replicate (j + 1) 1 ++ A) [] (by simpa using h2)
    have := reach_of_step M s
    simpa [fwdCells, sepR, List.replicate_succ, rep_cons] using this
  | cons w ws ih =>
    intro j A
    refine Reaches.trans' (scanR M h1 (j + 1) A (sepR (w :: ws))) ?_
    have e0 : sepR (w :: ws) = 0 :: (1 :: (List.replicate (w + 1) 1 ++ sepR ws)) := by
      show 0 :: encR (w :: ws) = _
      rw [encR_cons]
      simp only [blk, List.replicate_succ, List.cons_append]
    rw [e0]
    have s1 := stepR M (List.replicate (j + 1) 1 ++ A) (0 :: 1 :: (List.replicate (w + 1) 1 ++ sepR ws)) (by simpa using h2)
    refine Reaches.trans' (reach_of_step M s1) ?_
    simp only [List.tail_cons]
    have s2 := stepR M (1 :: (List.replicate (j + 1) 1 ++ A)) (1 :: (List.replicate (w + 1) 1 ++ sepR ws)) (by simpa using h3)
    refine Reaches.trans' (reach_of_step M s2) ?_
    simp only [List.tail_cons]
    have := ih w (0 :: (1 :: (List.replicate (j + 1) 1 ++ A)))
    have e1 : (fwdCells ws w ++ 0 :: 1 :: (List.replicate (j + 1) 1 ++ A)) = fwdCells (w :: ws) j ++ A := by
      simp [fwdCells, List.replicate_succ, rep_cons]
    rw [e1] at this
    exact this


theorem incRet (M : Machine N 2) {r0 r1 : Fin N} (h1 : M.transition r0 1 = some (1, .left, r0))
    (h2 : M.transition r0 0 = some (0, .left, r1)) (h3 : M.transition r1 1 = some (1, .left, r0)) :
    ∀ (ws : List ℕ) (j : ℕ) (Gt : List (Fin 2)), fwdCells ws j = 1 :: Gt → ∀ (Y R : List (Fin 2)),
      Reaches (step M) ⟨r0, Tape.mk₂ (Gt ++ Y) (1 :: R)⟩
        ⟨r0, Tape.mk₂ Y.tail (Y.headI :: ((fwdCells ws j).reverse ++ R))⟩ := by
  intro ws
  induction ws with
  | nil =>
    intro j Gt hG Y R
    have hGt : Gt = List.replicate (j + 1) 1 := by
      simp [fwdCells, List.replicate_succ] at hG
      exact hG.symm
    subst hGt
    simpa [fwdCells] using scanL M h1 (j + 1 - 0) Y R
  | cons w ws ih =>
    intro j Gt hG Y R
    obtain ⟨Gt', hG'⟩ := fwdCells_cons ws w
    have hGt : Gt = Gt' ++ 0 :: List.replicate (j + 2) 1 := by
      simp [fwdCells, hG'] at hG
      exact hG.symm
    subst hGt
    have i1 := ih w Gt' hG' (0 :: (List.replicate (j + 2) 1 ++ Y)) R
    simp only [List.append_assoc, List.cons_append, List.headI_cons, List.tail_cons] at i1 ⊢
    refine Reaches.trans' i1 ?_
    have eL : List.replicate (j + 2) (1 : Fin 2) ++ Y = 1 :: (List.replicate (j + 1) 1 ++ Y) := by
      simp [List.replicate_succ]
    rw [eL]
    have s1 := stepL M (1 :: (List.replicate (j + 1) 1 ++ Y)) (0 :: ((fwdCells ws w).reverse ++ R)) (by simpa using h2)
    refine Reaches.trans' (reach_of_step M s1) ?_
    simp only [List.headI_cons, List.tail_cons]
    have eL2 : List.replicate (j + 1) (1 : Fin 2) ++ Y = 1 :: (List.replicate j 1 ++ Y) := by
      simp [List.replicate_succ]
    rw [eL2]
    have s2 := stepL M (1 :: (List.replicate j 1 ++ Y)) (1 :: 0 :: ((fwdCells ws w).reverse ++ R)) (by simpa using h3)
    refine Reaches.trans' (reach_of_step M s2) ?_
    simp only [List.headI_cons, List.tail_cons]
    have := scanL M h1 j Y (1 :: 0 :: ((fwdCells ws w).reverse ++ R))
    refine Reaches.trans' this ?_
    have e3 : List.replicate (j + 1) (1 : Fin 2) ++ 1 :: 0 :: ((fwdCells ws w).reverse ++ R) =
        List.replicate (j + 2) 1 ++ 0 :: ((fwdCells ws w).reverse ++ R) := by
      rw [rep_cons]; simp [List.replicate_succ]
    simp only [fwdCells, List.reverse_append, e3, List.reverse_cons, List.reverse_nil]
    simp [List.replicate_succ] at *
    simp only [rep_cons]
    exact Relation.ReflTransGen.refl


theorem incGen (M : Machine N 2) {i0 c1 c0 r0 r1 f g e : Fin N} (hg : IncGen M i0 c1 c0 r0 r1 f g e)
    (pre : List ℕ) (v w : ℕ) (t : List ℕ) :
    Reaches (step M) ⟨i0, lay pre (v :: w :: t)⟩ ⟨e, lay pre ((v + 1) :: w :: t)⟩ := by
  obtain ⟨hi, hc1, hc1', hc0, hc0', hr0, hr0', hr1, hr1', hf, hgg⟩ := hg
  obtain ⟨X, hX⟩ := encL_head pre
  obtain ⟨Gt, hGt⟩ := fwdCells_cons (w :: t) v
  obtain ⟨Y, hY⟩ := encR_head (show (v :: w :: t) ≠ [] from List.cons_ne_nil _ _)
  have e1 : lay pre (v :: w :: t) = Tape.mk₂ (0 :: X) (1 :: (List.replicate (v + 1) 1 ++ sepR (w :: t))) := by
    simp only [lay, hX]
    rw [encR_cons]
    simp [blk, List.replicate_succ]
  rw [e1]
  have s1 := stepR M (0 :: X) (1 :: (List.replicate (v + 1) 1 ++ sepR (w :: t))) (by simpa using hi)
  refine Reaches.trans' (reach_of_step M s1) ?_
  try simp only [List.tail_cons]
  refine Reaches.trans' (incFwd M hc1 hc1' hc0 (w :: t) v (0 :: 0 :: X)) ?_
  have eA : fwdCells (w :: t) v ++ 0 :: 0 :: X = 1 :: (Gt ++ 0 :: 0 :: X) := by simp [hGt]
  rw [eA]
  have s2 := stepL M (1 :: (Gt ++ 0 :: 0 :: X)) [] (by simpa using hc0')
  refine Reaches.trans' (reach_of_step M s2) ?_
  try simp only [List.headI_cons, List.tail_cons, List.tail_nil]
  have rt := incRet M hr0 hr0' hr1 (w :: t) v Gt hGt (0 :: 0 :: X) [0]
  refine Reaches.trans' (by simpa using rt) ?_
  try simp only [List.headI_cons, List.tail_cons]
  have eR : (fwdCells (w :: t) v).reverse ++ [0] = 1 :: (Y ++ [0]) := by
    rw [fwdCells_rev, hY]; rfl
  rw [eR]
  have s3 := stepL M (0 :: X) (0 :: 1 :: (Y ++ [0])) (by simpa using hr0')
  refine Reaches.trans' (reach_of_step M s3) ?_
  try simp only [List.headI_cons, List.tail_cons]
  have s4 := stepR M X (0 :: 0 :: 1 :: (Y ++ [0])) (by simpa using hr1')
  refine Reaches.trans' (reach_of_step M s4) ?_
  try simp only [List.tail_cons]
  have s5 := stepR M (0 :: X) (0 :: 1 :: (Y ++ [0])) (by simpa using hf)
  refine Reaches.trans' (reach_of_step M s5) ?_
  try simp only [List.tail_cons]
  have s6 := stepL M (1 :: 0 :: X) (1 :: (Y ++ [0])) (by simpa using hgg)
  have := reach_of_step M s6
  simp only [List.headI_cons, List.tail_cons] at this
  have e2 : lay pre ((v + 1) :: w :: t) = Tape.mk₂ (0 :: X) (1 :: 1 :: Y) := by
    simp only [lay, hX]
    rw [encR_succ, hY]
  have e3 : Tape.mk₂ (0 :: X) (1 :: 1 :: (Y ++ [0])) = Tape.mk₂ (0 :: X) ((1 :: 1 :: Y) ++ [0]) := rfl
  rw [e2, ← mk₂_snoc0 (0 :: X) (1 :: 1 :: Y)]
  exact this

end
end Cubes114
