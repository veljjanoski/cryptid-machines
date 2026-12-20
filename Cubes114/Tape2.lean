import Cubes114.Tape

/-! # Primitive gadgets, part C2: increment of the last register, zero test, xfer -/

namespace Cubes114
open ConjectureMachines
open StateTransition

section
variable {N : ℕ}

/-- what follows a register `v` of the list: nothing if it is the last one, else `0` and the rest -/
def sepR : List ℕ → List (Fin 2)
  | [] => []
  | w :: t => 0 :: encR (w :: t)

theorem encR_cons (v : ℕ) (post : List ℕ) : encR (v :: post) = blk v ++ sepR post := by
  cases post with
  | nil => simp [encR, sepR]
  | cons w t => rfl

theorem sepR_head (post : List ℕ) : (sepR post).headI = 0 := by
  cases post <;> rfl

theorem mk₂_snoc0 (L R : List (Fin 2)) : Tape.mk₂ L (R ++ [0]) = Tape.mk₂ L R := by
  simp only [Tape.mk₂]
  have := ListBlank.mk_append_replicate_default R 1
  have e : List.replicate 1 (default : Fin 2) = [0] := rfl
  rw [e] at this
  rw [this]

theorem rep_snoc (v : ℕ) : List.replicate v (1 : Fin 2) ++ [1] = 1 :: List.replicate v 1 := by
  induction v with
  | zero => rfl
  | succ v ih => simp [List.replicate_succ, ih]

/-! ## increment of the LAST register -/

def IncLast (M : Machine N 2) (a b e : Fin N) : Prop :=
  M.transition a 1 = some (1, .right, a) ∧ M.transition a 0 = some (1, .left, b) ∧
    M.transition b 1 = some (1, .left, b) ∧ M.transition b 0 = some (0, .right, e)

theorem incLast (M : Machine N 2) {a b e : Fin N} (hg : IncLast M a b e) (pre : List ℕ) (v : ℕ) :
    Reaches (step M) ⟨a, lay pre [v]⟩ ⟨e, lay pre [v + 1]⟩ := by
  obtain ⟨ha1, ha0, hb1, hb0⟩ := hg
  have e1 : lay pre [v] = Tape.mk₂ (encL pre) (List.replicate (v + 2) 1 ++ []) := by simp [lay, encR, blk]
  rw [e1]
  refine Reaches.trans' (scanR M ha1 (v + 2) (encL pre) []) ?_
  have eL : List.replicate (v + 2) (1 : Fin 2) ++ encL pre = 1 :: (List.replicate (v + 1) 1 ++ encL pre) := by
    simp [List.replicate_succ]
  rw [eL]
  have h2 := stepL M (1 :: (List.replicate (v + 1) 1 ++ encL pre)) [] (by simpa using ha0)
  refine Reaches.trans' (reach_of_step M h2) ?_
  simp only [List.headI_cons, List.tail_cons, List.tail_nil]
  have h3 := scanL M hb1 (v + 1) (encL pre) [1]
  have h3' : Reaches (step M) ⟨b, Tape.mk₂ (List.replicate (v + 1) 1 ++ encL pre) [1, 1]⟩
      ⟨b, Tape.mk₂ (encL pre).tail ((encL pre).headI :: (List.replicate (v + 1 + 1) 1 ++ [1]))⟩ := by
    simpa using h3
  refine Reaches.trans' h3' ?_
  obtain ⟨X, hX⟩ := encL_head pre
  simp only [hX, List.headI_cons, List.tail_cons]
  have h4 := stepR M X (0 :: (List.replicate (v + 1 + 1) 1 ++ [1])) (by simpa using hb0)
  have := reach_of_step M h4
  simpa [lay, hX, encR, blk, List.replicate_succ, rep_snoc] using this

/-! ## zero test -/

def JZ (M : Machine N 2) (s0 s1 s2 zl nl z n : Fin N) : Prop :=
  M.transition s0 1 = some (1, .right, s1) ∧ M.transition s1 1 = some (1, .right, s2) ∧
    M.transition s2 0 = some (0, .left, zl) ∧ M.transition s2 1 = some (1, .left, nl) ∧
    M.transition zl 1 = some (1, .left, z) ∧ M.transition nl 1 = some (1, .left, n)

theorem zeroTest (M : Machine N 2) {s0 s1 s2 zl z : Fin N}
    (h0 : M.transition s0 1 = some (1, .right, s1)) (h1 : M.transition s1 1 = some (1, .right, s2))
    (h2 : M.transition s2 0 = some (0, .left, zl)) (h3 : M.transition zl 1 = some (1, .left, z))
    (pre post : List ℕ) :
    Reaches (step M) ⟨s0, lay pre (0 :: post)⟩ ⟨z, lay pre (0 :: post)⟩ := by
  have e1 : lay pre (0 :: post) = Tape.mk₂ (encL pre) (1 :: 1 :: sepR post) := by
    simp [lay, encR_cons, blk]
  rw [e1]
  have s1 := stepR M (encL pre) (1 :: 1 :: sepR post) (by simpa using h0)
  have s2 := stepR M (1 :: encL pre) (1 :: sepR post) (by simpa using h1)
  have s3 := stepL M (1 :: 1 :: encL pre) (sepR post) (by simpa [sepR_head] using h2)
  have s4 := stepL M (1 :: encL pre) (1 :: 0 :: (sepR post).tail) (by simpa using h3)
  refine Reaches.trans' (reach_of_step M s1) (Reaches.trans' (reach_of_step M s2)
    (Reaches.trans' (reach_of_step M s3) ?_))
  simp only [List.headI_cons, List.tail_cons] at s4 ⊢
  have := reach_of_step M s4
  cases post with
  | nil =>
    have e : ([1, 1, 0] : List (Fin 2)) = [1, 1] ++ [0] := rfl
    simp only [sepR, List.tail_nil] at this ⊢
    simp only [e, mk₂_snoc0] at this
    simpa using this
  | cons w t => simpa [sepR] using this

theorem jzZero (M : Machine N 2) {s0 s1 s2 zl nl z n : Fin N} (hg : JZ M s0 s1 s2 zl nl z n)
    (pre post : List ℕ) :
    Reaches (step M) ⟨s0, lay pre (0 :: post)⟩ ⟨z, lay pre (0 :: post)⟩ := by
  obtain ⟨h0, h1, h2, -, h3, -⟩ := hg
  have e1 : lay pre (0 :: post) = Tape.mk₂ (encL pre) (1 :: 1 :: sepR post) := by
    simp [lay, encR_cons, blk]
  rw [e1]
  have s1 := stepR M (encL pre) (1 :: 1 :: sepR post) (by simpa using h0)
  have s2 := stepR M (1 :: encL pre) (1 :: sepR post) (by simpa using h1)
  have s3 := stepL M (1 :: 1 :: encL pre) (sepR post) (by simpa [sepR_head] using h2)
  have s4 := stepL M (1 :: encL pre) (1 :: 0 :: (sepR post).tail) (by simpa using h3)
  refine Reaches.trans' (reach_of_step M s1) (Reaches.trans' (reach_of_step M s2)
    (Reaches.trans' (reach_of_step M s3) ?_))
  simp only [List.headI_cons, List.tail_cons] at s4 ⊢
  have := reach_of_step M s4
  cases post with
  | nil =>
    have e : ([1, 1, 0] : List (Fin 2)) = [1, 1] ++ [0] := rfl
    simp only [sepR, List.tail_nil, List.headI_nil] at this ⊢
    simp only [e, mk₂_snoc0] at this
    simpa using this
  | cons w t => simpa [sepR] using this

theorem jzPos (M : Machine N 2) {s0 s1 s2 zl nl z n : Fin N} (hg : JZ M s0 s1 s2 zl nl z n)
    (pre post : List ℕ) (v : ℕ) :
    Reaches (step M) ⟨s0, lay pre ((v + 1) :: post)⟩ ⟨n, lay pre ((v + 1) :: post)⟩ := by
  obtain ⟨h0, h1, -, h2, -, h3⟩ := hg
  have e1 : lay pre ((v + 1) :: post) = Tape.mk₂ (encL pre) (1 :: 1 :: 1 :: (List.replicate v 1 ++ sepR post)) := by
    simp [lay, encR_cons, blk, List.replicate_succ]
  rw [e1]
  have s1 := stepR M (encL pre) (1 :: 1 :: 1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h0)
  have s2 := stepR M (1 :: encL pre) (1 :: 1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h1)
  have s3 := stepL M (1 :: 1 :: encL pre) (1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h2)
  have s4 := stepL M (1 :: encL pre) (1 :: 1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h3)
  refine Reaches.trans' (reach_of_step M s1) (Reaches.trans' (reach_of_step M s2)
    (Reaches.trans' (reach_of_step M s3) ?_))
  simp only [List.headI_cons, List.tail_cons] at s4 ⊢
  have := reach_of_step M s4
  simpa using this


theorem blk_succ (v : ℕ) : blk (v + 1) = 1 :: blk v := by
  simp [blk, List.replicate_succ]

theorem encR_succ (u : ℕ) (t : List ℕ) : encR ((u + 1) :: t) = 1 :: encR (u :: t) := by
  rw [encR_cons, encR_cons, blk_succ]; rfl

/-! ## xfer: move the `0` between two neighbouring registers (one unit from the register under the head to the right
neighbour `XferR`, or to the left neighbour `XferL`); zero test first -/

def XferR (M : Machine N 2) (s0 s1 s2 zl z0 sc w y zz r n : Fin N) : Prop :=
  M.transition s0 1 = some (1, .right, s1) ∧ M.transition s1 1 = some (1, .right, s2) ∧
    M.transition s2 0 = some (0, .left, zl) ∧ M.transition zl 1 = some (1, .left, z0) ∧
    M.transition s2 1 = some (1, .right, sc) ∧ M.transition sc 1 = some (1, .right, sc) ∧
    M.transition sc 0 = some (0, .left, w) ∧ M.transition w 1 = some (0, .right, y) ∧
    M.transition y 0 = some (1, .left, zz) ∧ M.transition zz 0 = some (0, .left, r) ∧
    M.transition r 1 = some (1, .left, r) ∧ M.transition r 0 = some (0, .right, n)

def XferL (M : Machine N 2) (s0 s1 s2 zl z0 t1 t0 y u n : Fin N) : Prop :=
  M.transition s0 1 = some (1, .right, s1) ∧ M.transition s1 1 = some (1, .right, s2) ∧
    M.transition s2 0 = some (0, .left, zl) ∧ M.transition zl 1 = some (1, .left, z0) ∧
    M.transition s2 1 = some (1, .left, t1) ∧ M.transition t1 1 = some (1, .left, t0) ∧
    M.transition t0 1 = some (0, .left, y) ∧ M.transition y 0 = some (1, .right, u) ∧
    M.transition u 0 = some (0, .right, n)

theorem xferR_zero (M : Machine N 2) {s0 s1 s2 zl z0 sc w y zz r n : Fin N}
    (hg : XferR M s0 s1 s2 zl z0 sc w y zz r n) (pre post : List ℕ) :
    Reaches (step M) ⟨s0, lay pre (0 :: post)⟩ ⟨z0, lay pre (0 :: post)⟩ :=
  zeroTest M hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 pre post

theorem xferL_zero (M : Machine N 2) {s0 s1 s2 zl z0 t1 t0 y u n : Fin N}
    (hg : XferL M s0 s1 s2 zl z0 t1 t0 y u n) (pre post : List ℕ) :
    Reaches (step M) ⟨s0, lay pre (0 :: post)⟩ ⟨z0, lay pre (0 :: post)⟩ :=
  zeroTest M hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 pre post

theorem xferR_pos (M : Machine N 2) {s0 s1 s2 zl z0 sc w y zz r n : Fin N}
    (hg : XferR M s0 s1 s2 zl z0 sc w y zz r n) (pre : List ℕ) (v u : ℕ) (t : List ℕ) :
    Reaches (step M) ⟨s0, lay pre ((v + 1) :: u :: t)⟩ ⟨n, lay pre (v :: (u + 1) :: t)⟩ := by
  obtain ⟨h0, h1, -, -, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hg
  obtain ⟨X, hX⟩ := encL_head pre
  have e1 : lay pre ((v + 1) :: u :: t) =
      Tape.mk₂ (0 :: X) (1 :: 1 :: 1 :: (List.replicate v 1 ++ 0 :: encR (u :: t))) := by
    simp [lay, hX, encR_cons_ne (v + 1) (List.cons_ne_nil u t), blk, List.replicate_succ]
  rw [e1]
  have s1 := stepR M (0 :: X) (1 :: 1 :: 1 :: (List.replicate v 1 ++ 0 :: encR (u :: t))) (by simpa using h0)
  have s2 := stepR M (1 :: 0 :: X) (1 :: 1 :: (List.replicate v 1 ++ 0 :: encR (u :: t))) (by simpa using h1)
  have s3 := stepR M (1 :: 1 :: 0 :: X) (1 :: (List.replicate v 1 ++ 0 :: encR (u :: t))) (by simpa using h2)
  refine Reaches.trans' (reach_of_step M s1) (Reaches.trans' (reach_of_step M s2) (Reaches.trans' (reach_of_step M s3) ?_))
  simp only [List.tail_cons]
  refine Reaches.trans' (scanR M h3 v (1 :: 1 :: 1 :: 0 :: X) (0 :: encR (u :: t))) ?_
  rw [rep_cons v (1 :: 1 :: 0 :: X)]
  have s4 := stepL M (1 :: (List.replicate v 1 ++ 1 :: 1 :: 0 :: X)) (0 :: encR (u :: t)) (by simpa using h4)
  refine Reaches.trans' (reach_of_step M s4) ?_
  simp only [List.headI_cons, List.tail_cons]
  have s5 := stepR M (List.replicate v 1 ++ 1 :: 1 :: 0 :: X) (1 :: 0 :: encR (u :: t)) (by simpa using h5)
  refine Reaches.trans' (reach_of_step M s5) ?_
  simp only [List.tail_cons]
  have s6 := stepL M (0 :: (List.replicate v 1 ++ 1 :: 1 :: 0 :: X)) (0 :: encR (u :: t)) (by simpa using h6)
  refine Reaches.trans' (reach_of_step M s6) ?_
  simp only [List.headI_cons, List.tail_cons]
  rw [rep_cons v (1 :: 0 :: X)]
  have s7 := stepL M (1 :: (List.replicate v 1 ++ 1 :: 0 :: X)) (0 :: 1 :: encR (u :: t)) (by simpa using h7)
  refine Reaches.trans' (reach_of_step M s7) ?_
  simp only [List.headI_cons, List.tail_cons]
  have eR : List.replicate v (1 : Fin 2) ++ 1 :: 0 :: X = List.replicate (v + 1) 1 ++ 0 :: X := by
    simp [List.replicate_succ']
  rw [eR]
  refine Reaches.trans' (scanL M h8 (v + 1) (0 :: X) (0 :: 1 :: encR (u :: t))) ?_
  simp only [List.headI_cons, List.tail_cons]
  have s8 := stepR M X (0 :: (List.replicate (v + 1 + 1) 1 ++ 0 :: 1 :: encR (u :: t))) (by simpa using h9)
  have := reach_of_step M s8
  have e3 : encR (v :: (u + 1) :: t) = List.replicate (v + 2) 1 ++ 0 :: 1 :: encR (u :: t) := by
    rw [encR_cons_ne v (List.cons_ne_nil _ _), encR_succ]; rfl
  simpa [lay, hX, e3] using this


theorem xferL_pos (M : Machine N 2) {s0 s1 s2 zl z0 t1 t0 y u n : Fin N}
    (hg : XferL M s0 s1 s2 zl z0 t1 t0 y u n) (pre : List ℕ) (d v : ℕ) (post : List ℕ) :
    Reaches (step M) ⟨s0, lay (d :: pre) ((v + 1) :: post)⟩ ⟨n, lay ((d + 1) :: pre) (v :: post)⟩ := by
  obtain ⟨h0, h1, -, -, h2, h3, h4, h5, h6⟩ := hg
  have e1 : lay (d :: pre) ((v + 1) :: post) =
      Tape.mk₂ (0 :: (blk d ++ encL pre)) (1 :: 1 :: 1 :: (List.replicate v 1 ++ sepR post)) := by
    simp [lay, encL, encR_cons, blk_succ, blk, List.replicate_succ]
  rw [e1]
  have s1 := stepR M (0 :: (blk d ++ encL pre)) (1 :: 1 :: 1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h0)
  have s2 := stepR M (1 :: 0 :: (blk d ++ encL pre)) (1 :: 1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h1)
  refine Reaches.trans' (reach_of_step M s1) (Reaches.trans' (reach_of_step M s2) ?_)
  simp only [List.tail_cons]
  have s3 := stepL M (1 :: 1 :: 0 :: (blk d ++ encL pre)) (1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h2)
  refine Reaches.trans' (reach_of_step M s3) ?_
  simp only [List.headI_cons, List.tail_cons]
  have s4 := stepL M (1 :: 0 :: (blk d ++ encL pre)) (1 :: 1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h3)
  refine Reaches.trans' (reach_of_step M s4) ?_
  simp only [List.headI_cons, List.tail_cons]
  have s5 := stepL M (0 :: (blk d ++ encL pre)) (1 :: 1 :: 1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h4)
  refine Reaches.trans' (reach_of_step M s5) ?_
  simp only [List.headI_cons, List.tail_cons]
  have s6 := stepR M (blk d ++ encL pre) (0 :: 0 :: 1 :: 1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h5)
  refine Reaches.trans' (reach_of_step M s6) ?_
  simp only [List.headI_cons, List.tail_cons]
  have s7 := stepR M (1 :: (blk d ++ encL pre)) (0 :: 1 :: 1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h6)
  have := reach_of_step M s7
  simpa [lay, encL, encR_cons, blk_succ, blk, List.replicate_succ] using this

end
end Cubes114
