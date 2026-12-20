import Cubes114.Machines

/-! # Tape layout and one-step lemmas (part C1)

Tape cells are `Fin 2`. `Tape.mk₂ L R` has the cells `L` to the left of the head (nearest first) and `R` from the head to the
right, blank (= 0) beyond both lists. Registers: value `v` is `v + 2` ones, one `0` between registers, nothing else.
`lay pre post` is the tape with the head on the first cell of the first register of `post`; `pre` are the registers to its
left, NEAREST FIRST. -/

namespace Cubes114
open ConjectureMachines
open StateTransition

section
variable {N : ℕ}

/-- one step to the right: write `a`, move right -/
theorem stepR (M : Machine N 2) {q q' : Fin N} {a : Fin 2} (L R : List (Fin 2))
    (h : M.transition q R.headI = some (a, .right, q')) :
    step M ⟨q, Tape.mk₂ L R⟩ = some ⟨q', Tape.mk₂ (a :: L) R.tail⟩ := by
  simp [step, Tape.mk₂, h, Tape.write_mk', Tape.move_right_mk']

/-- one step to the left: write `a`, move left -/
theorem stepL (M : Machine N 2) {q q' : Fin N} {a : Fin 2} (L R : List (Fin 2))
    (h : M.transition q R.headI = some (a, .left, q')) :
    step M ⟨q, Tape.mk₂ L R⟩ = some ⟨q', Tape.mk₂ L.tail (L.headI :: a :: R.tail)⟩ := by
  simp [step, Tape.mk₂, h, Tape.write_mk', Tape.move_left_mk']


theorem reach_of_step (M : Machine N 2) {c c' : Cfg N 2} (h : step M c = some c') :
    Reaches (step M) c c' :=
  Relation.ReflTransGen.single (by simp [h])

theorem Reaches.trans' {M : Machine N 2} {a b c : Cfg N 2} (h₁ : Reaches (step M) a b)
    (h₂ : Reaches (step M) b c) : Reaches (step M) a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem rep_cons (n : ℕ) (L : List (Fin 2)) :
    List.replicate n (1 : Fin 2) ++ 1 :: L = 1 :: (List.replicate n 1 ++ L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- scan right over `n` ones in state `s` (cell `1`: write 1, move right, stay) -/
theorem scanR (M : Machine N 2) {s : Fin N} (hs : M.transition s 1 = some (1, .right, s)) :
    ∀ (n : ℕ) (L R : List (Fin 2)),
      Reaches (step M) ⟨s, Tape.mk₂ L (List.replicate n 1 ++ R)⟩
        ⟨s, Tape.mk₂ (List.replicate n 1 ++ L) R⟩ := by
  intro n
  induction n with
  | zero => intro L R; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro L R
    have h1 := stepR M L (List.replicate (n + 1) 1 ++ R) (by simpa [List.replicate_succ] using hs)
    refine Reaches.trans' (reach_of_step M h1) ?_
    have := ih (1 :: L) R
    simpa [List.replicate_succ, rep_cons] using this

/-- scan left over `n` ones (cell `1`: write 1, move left, stay): the head cell counts as a one, so `n + 1` steps
end on the cell that follows the ones. -/
theorem scanL (M : Machine N 2) {s : Fin N} (hs : M.transition s 1 = some (1, .left, s)) :
    ∀ (n : ℕ) (L R : List (Fin 2)),
      Reaches (step M) ⟨s, Tape.mk₂ (List.replicate n 1 ++ L) (1 :: R)⟩
        ⟨s, Tape.mk₂ L.tail (L.headI :: (List.replicate (n + 1) 1 ++ R))⟩ := by
  intro n
  induction n with
  | zero =>
    intro L R
    have h1 := stepL M L (1 :: R) (by simpa using hs)
    simpa using reach_of_step M h1
  | succ n ih =>
    intro L R
    have h1 := stepL M (List.replicate (n + 1) 1 ++ L) (1 :: R) (by simpa using hs)
    refine Reaches.trans' (reach_of_step M h1) ?_
    have := ih L (1 :: R)
    simpa [List.replicate_succ, rep_cons] using this


/-! ## Register layout -/

/-- the cells of a register of value `v`: `v + 2` ones -/
def blk (v : ℕ) : List (Fin 2) := List.replicate (v + 2) 1

/-- cells from the head rightwards: registers `post` (first register first), one `0` between them -/
def encR : List ℕ → List (Fin 2)
  | [] => []
  | [v] => blk v
  | v :: w :: t => blk v ++ 0 :: encR (w :: t)

/-- cells to the left of the head, nearest first, for registers `pre` (nearest register first). Every register is
preceded on its right by its separator `0`; the list ends in the blank `0` left of the first register. -/
def encL : List ℕ → List (Fin 2)
  | [] => [0]
  | v :: pre => 0 :: (blk v ++ encL pre)

/-- the tape with the head on the first cell of the first register of `post` -/
def lay (pre post : List ℕ) : Tape (Fin 2) := Tape.mk₂ (encL pre) (encR post)

theorem encR_cons_ne (v : ℕ) {t : List ℕ} (h : t ≠ []) : encR (v :: t) = blk v ++ 0 :: encR t := by
  cases t with
  | nil => exact absurd rfl h
  | cons w t => rfl

/-- `lay [] post` is the plain tape with blanks on the left -/
theorem lay_nil (post : List ℕ) : lay [] post = Tape.mk₂ [] (encR post) := by
  simp only [lay, encL, Tape.mk₂]
  have := ListBlank.mk_append_replicate_default ([] : List (Fin 2)) 1
  simpa using congrArg (fun l => Tape.mk' l (ListBlank.mk (encR post))) this

/-! ## Move right over one register: states `s` (scan) and `e` (the exit) -/

/-- cells of the gadget: `s` scans the ones and leaves over the `0` into `e` -/
def HopR (M : Machine N 2) (s e : Fin N) : Prop :=
  M.transition s 1 = some (1, .right, s) ∧ M.transition s 0 = some (0, .right, e)

theorem hopR (M : Machine N 2) {s e : Fin N} (hg : HopR M s e) (pre : List ℕ) (v w : ℕ) (t : List ℕ) :
    Reaches (step M) ⟨s, lay pre (v :: w :: t)⟩ ⟨e, lay (v :: pre) (w :: t)⟩ := by
  obtain ⟨h1, h0⟩ := hg
  have e1 : lay pre (v :: w :: t) = Tape.mk₂ (encL pre) (List.replicate (v + 2) 1 ++ (0 :: encR (w :: t))) := rfl
  rw [e1]
  refine Reaches.trans' (scanR M h1 (v + 2) (encL pre) (0 :: encR (w :: t))) ?_
  have h2 := stepR M (List.replicate (v + 2) 1 ++ encL pre) (0 :: encR (w :: t)) (by simpa using h0)
  have := reach_of_step M h2
  simpa [lay, encL, blk] using this


/-! ## Move left over `n` registers

Cells: `a` (entry) and `b` step onto the last cell of the register to the left; `c0 .. c(n-1)` scan one register each;
the last one leaves to the right into `e`, on the first cell of the target register. -/

def LeftChain (M : Machine N 2) : List (Fin N) → Fin N → Prop
  | [], _ => False
  | [c], e => M.transition c 1 = some (1, .left, c) ∧ M.transition c 0 = some (0, .right, e)
  | c :: c' :: cs, e =>
      M.transition c 1 = some (1, .left, c) ∧ M.transition c 0 = some (0, .left, c') ∧
        LeftChain M (c' :: cs) e

/-- `a`, `b`, then the chain `c0 :: cs`, leaving into `e` -/
def HopL (M : Machine N 2) (a b c0 : Fin N) (cs : List (Fin N)) (e : Fin N) : Prop :=
  M.transition a 1 = some (1, .left, b) ∧ M.transition b 0 = some (0, .left, c0) ∧ LeftChain M (c0 :: cs) e

/-- the right-hand cells when the chain ends (registers passed so far are put behind the head) -/
def goalR : List ℕ → List (Fin 2) → List (Fin 2)
  | [], S => S
  | [a], S => blk a ++ S
  | a :: a' :: as, S => goalR (a' :: as) (0 :: (blk a ++ S))

theorem encL_head (pre : List ℕ) : ∃ X, encL pre = 0 :: X := by
  cases pre with
  | nil => exact ⟨[], rfl⟩
  | cons v pre => exact ⟨_, rfl⟩

theorem encR_head {post : List ℕ} (h : post ≠ []) : ∃ Y, encR post = 1 :: Y := by
  cases post with
  | nil => exact absurd rfl h
  | cons v t =>
    cases t with
    | nil => exact ⟨List.replicate (v + 1) 1, by simp [encR, blk, List.replicate_succ]⟩
    | cons w t => exact ⟨List.replicate (v + 1) 1 ++ 0 :: encR (w :: t), by simp [encR, blk, List.replicate_succ]⟩

theorem goalR_eq : ∀ (as : List ℕ) (post : List ℕ), as ≠ [] → post ≠ [] →
    goalR as (0 :: encR post) = encR (as.reverse ++ post) := by
  intro as
  induction as with
  | nil => intro post h; exact absurd rfl h
  | cons a as ih =>
    intro post _ hp
    cases as with
    | nil =>
      obtain ⟨w, t, rfl⟩ := List.exists_cons_of_ne_nil hp
      simp [goalR, encR]
    | cons a' as =>
      have := ih (a :: post) (by simp) (by simp)
      have e1 : (0 :: (blk a ++ 0 :: encR post)) = 0 :: encR (a :: post) := by
        rw [encR_cons_ne a hp]
      simp only [goalR, e1]
      rw [this]
      simp

theorem leftChain (M : Machine N 2) {e : Fin N} : ∀ (as : List ℕ) (a : ℕ) (c : Fin N) (cs : List (Fin N)),
    LeftChain M (c :: cs) e → cs.length = as.length → ∀ (pre : List ℕ) (S : List (Fin 2)),
      Reaches (step M) ⟨c, Tape.mk₂ (List.replicate (a + 1) 1 ++ encL (as ++ pre)) (1 :: S)⟩
        ⟨e, Tape.mk₂ (encL pre) (goalR (a :: as) S)⟩ := by
  intro as
  induction as with
  | nil =>
    intro a c cs hc hl pre S
    cases cs with
    | cons _ _ => simp at hl
    | nil =>
      obtain ⟨h1, h0⟩ := hc
      have h2 := scanL M h1 (a + 1) (encL ([] ++ pre)) S
      refine Reaches.trans' h2 ?_
      obtain ⟨X, hX⟩ := encL_head pre
      simp only [List.nil_append, hX, List.headI_cons, List.tail_cons]
      have h3 := stepR M X (0 :: (List.replicate (a + 1 + 1) 1 ++ S)) (by simpa using h0)
      have := reach_of_step M h3
      simpa [goalR, blk, hX] using this
  | cons a' as ih =>
    intro a c cs hc hl pre S
    cases cs with
    | nil => simp at hl
    | cons c' cs =>
      obtain ⟨h1, h0, hc'⟩ := hc
      have h2 := scanL M h1 (a + 1) (encL ((a' :: as) ++ pre)) S
      refine Reaches.trans' h2 ?_
      have eL : encL ((a' :: as) ++ pre) = 0 :: (1 :: (List.replicate (a' + 1) 1 ++ encL (as ++ pre))) := by
        simp [encL, blk, List.replicate_succ]
      simp only [eL, List.headI_cons, List.tail_cons]
      have h3 := stepL M (1 :: (List.replicate (a' + 1) 1 ++ encL (as ++ pre)))
        (0 :: (List.replicate (a + 1 + 1) 1 ++ S)) (by simpa using h0)
      refine Reaches.trans' (reach_of_step M h3) ?_
      have := ih a' c' cs hc' (by simpa using hl) pre (0 :: (blk a ++ S))
      simpa [goalR, blk] using this

theorem hopL (M : Machine N 2) {a b c0 e : Fin N} {cs : List (Fin N)} (hg : HopL M a b c0 cs e)
    (as pre post : List ℕ) (hlen : as.length = cs.length + 1) (hpost : post ≠ []) :
    Reaches (step M) ⟨a, lay (as ++ pre) post⟩ ⟨e, lay pre (as.reverse ++ post)⟩ := by
  obtain ⟨hA, hB, hc⟩ := hg
  obtain ⟨a1, as', rfl⟩ := List.exists_cons_of_ne_nil (show as ≠ [] by intro h; simp [h] at hlen)
  obtain ⟨Y, hY⟩ := encR_head hpost
  have eL : encL ((a1 :: as') ++ pre) = 0 :: (1 :: (List.replicate (a1 + 1) 1 ++ encL (as' ++ pre))) := by
    simp [encL, blk, List.replicate_succ]
  have e1 : lay ((a1 :: as') ++ pre) post =
      Tape.mk₂ (0 :: (1 :: (List.replicate (a1 + 1) 1 ++ encL (as' ++ pre)))) (1 :: Y) := by
    simp only [lay, eL, hY]
  rw [e1]
  have h1 := stepL M (0 :: (1 :: (List.replicate (a1 + 1) 1 ++ encL (as' ++ pre)))) (1 :: Y) (by simpa using hA)
  refine Reaches.trans' (reach_of_step M h1) ?_
  simp only [List.headI_cons, List.tail_cons]
  have h2 := stepL M (1 :: (List.replicate (a1 + 1) 1 ++ encL (as' ++ pre))) (0 :: 1 :: Y) (by simpa using hB)
  refine Reaches.trans' (reach_of_step M h2) ?_
  simp only [List.headI_cons, List.tail_cons]
  have hl : cs.length = as'.length := by simpa using hlen.symm
  have h3 := leftChain M as' a1 c0 cs hc hl pre (0 :: 1 :: Y)
  have eg := goalR_eq (a1 :: as') post (by simp) hpost
  rw [hY] at eg
  simp only [lay]
  rw [← eg]
  simpa using h3

end
end Cubes114
