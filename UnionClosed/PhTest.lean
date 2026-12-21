/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhCreate

/-!
# Phase lemmas: the rule test

The X zone is `bitsM xs j` (the bits `xs`, the first `j` marked) with the cursor inserted before bit `k`.
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

/-- The cell of an unmarked bit. -/
def xcell : Bool → Cell
  | false => yx0
  | true => yx1

/-- The cell of a marked bit. -/
def ycell : Bool → Cell
  | false => yy0
  | true => yy1

/-- The bits `xs`, the first `j` marked. -/
def bitsM (xs : List Bool) (j : ℕ) : List Cell := (xs.take j).map ycell ++ (xs.drop j).map xcell

/-- Insert `c` before position `k`. -/
def insAt (k : ℕ) (c : Cell) (l : List Cell) : List Cell := l.take k ++ c :: l.drop k

/-- The X zone: bits `xs` with `j` marked and the cursor `cur` before bit `k`. -/
def Xz (xs : List Bool) (cur : Cell) (k j : ℕ) : List Cell := insAt k cur (bitsM xs j)

/-- Cells that the search for the next unmarked bit passes over. -/
def NonX (a : Cell) : Prop := a = yy0 ∨ a = yy1 ∨ a = ycA ∨ a = ycB

instance : DecidablePred NonX := fun a => by unfold NonX; infer_instance

/-- Cursor cells. -/
def IsCur (a : Cell) : Prop := a = ycA ∨ a = ycB

instance : DecidablePred IsCur := fun a => by unfold IsCur; infer_instance

/-- Processed string cells. -/
def IsProc (a : Cell) : Prop := a = yt0 ∨ a = yt1 ∨ a = yspd

instance : DecidablePred IsProc := fun a => by unfold IsProc; infer_instance

theorem IsProc.isS {a : Cell} (h : IsProc a) : IsS a := by
  rcases h with rfl | rfl | rfl <;> decide

theorem bitsM_full (xs : List Bool) (j : ℕ) (h : xs.length ≤ j) : bitsM xs j = bitsM xs xs.length := by
  unfold bitsM
  rw [List.take_of_length_le h, List.take_length, List.drop_of_length_le h, List.drop_length]

theorem insAt_append_left (k : ℕ) (c : Cell) (A B : List Cell) (h : k ≤ A.length) :
    insAt k c (A ++ B) = (A.take k ++ c :: A.drop k) ++ B := by
  unfold insAt
  rw [List.take_append_of_le_length h, List.drop_append_of_le_length h]
  simp

theorem insAt_append_right (k : ℕ) (c : Cell) (A B : List Cell) (h : A.length ≤ k) :
    insAt k c (A ++ B) = A ++ insAt (k - A.length) c B := by
  unfold insAt
  rw [List.take_append, List.drop_append, List.take_of_length_le h, List.drop_of_length_le h]
  simp

/-- The next unmarked bit `j` is found after cells `pre` that are marks or the cursor. -/
theorem Xz_first (xs : List Bool) (cur : Cell) (k j : ℕ) (hj : j < xs.length) (hc : IsCur cur) :
    ∃ pre rest : List Cell, Xz xs cur k j = pre ++ xcell xs[j] :: rest ∧ (∀ a ∈ pre, NonX a) ∧
      Xz xs cur k (j + 1) = pre ++ ycell xs[j] :: rest := by
  have e1 : bitsM xs j = (xs.take j).map ycell ++ xcell xs[j] :: (xs.drop (j + 1)).map xcell := by
    unfold bitsM; rw [List.drop_eq_getElem_cons hj]; rfl
  have e2 : bitsM xs (j + 1) = (xs.take j).map ycell ++ ycell xs[j] :: (xs.drop (j + 1)).map xcell := by
    unfold bitsM
    rw [List.take_succ, List.getElem?_eq_getElem hj]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]
  have hA : ((xs.take j).map ycell).length = j := by simp; omega
  have hY : ∀ a ∈ (xs.take j).map ycell, NonX a := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    cases x <;> simp [ycell, NonX]
  unfold Xz
  rw [e1, e2]
  by_cases hk : k ≤ j
  · rw [insAt_append_left k cur _ _ (by omega), insAt_append_left k cur _ _ (by omega)]
    refine ⟨((xs.take j).map ycell).take k ++ cur :: ((xs.take j).map ycell).drop k,
      (xs.drop (j + 1)).map xcell, by simp, ?_, by simp⟩
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hY a (List.mem_of_mem_take ha)
    · rcases List.mem_cons.1 ha with rfl | ha
      · rcases hc with rfl | rfl <;> simp [NonX]
      · exact hY a (List.mem_of_mem_drop ha)
  · rw [insAt_append_right k cur _ _ (by omega), insAt_append_right k cur _ _ (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
    have hs : ∀ (a : Cell) (l : List Cell), insAt (k - ((xs.take j).map ycell).length) cur (a :: l) =
        a :: insAt m cur l := by
      intro a l
      rw [hA, hm]
      simp [insAt]
    rw [hs, hs]
    exact ⟨(xs.take j).map ycell, insAt m cur ((xs.drop (j + 1)).map xcell), rfl, hY, rfl⟩

theorem Xz_full (xs : List Bool) (cur : Cell) (k j : ℕ) (hj : xs.length ≤ j) (hc : IsCur cur) :
    (∀ a ∈ Xz xs cur k j, NonX a) ∧ Xz xs cur k (j + 1) = Xz xs cur k j := by
  have h1 : bitsM xs j = xs.map ycell := by
    unfold bitsM
    rw [List.take_of_length_le hj, List.drop_of_length_le hj]; simp
  have h2 : bitsM xs (j + 1) = xs.map ycell := by
    unfold bitsM
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]; simp
  unfold Xz
  rw [h1, h2]
  refine ⟨?_, rfl⟩
  intro a ha
  unfold insAt at ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take ha)
    cases x <;> simp [ycell, NonX]
  · rcases List.mem_cons.1 ha with rfl | ha
    · rcases hc with rfl | rfl <;> simp [NonX]
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop ha)
      cases x <;> simp [ycell, NonX]

/-- The two entry states of a pass over the string. -/
def IsE (e : Fin 67) : Prop := e = qTESTA ∨ e = qPF

/-- State of the lock-step marking for a bit. -/
def Cs (b : Bool) : Fin 67 := if b then qC1 else qC0

/-- State of the search in the X zone for a bit. -/
def XPs (b : Bool) : Fin 67 := if b then qXP1 else qXP0

theorem tr_TESTA_proc : ∀ a, IsProc a → mU.transition qTESTA a = some (a, .right, qTESTA) := by decide
theorem tr_PF_proc : ∀ a, IsProc a → mU.transition qPF a = some (a, .right, qPF) := by decide
theorem tr_C0_S : ∀ a, IsS a → mU.transition qC0 a = some (a, .right, qC0) := by decide
theorem tr_C1_S : ∀ a, IsS a → mU.transition qC1 a = some (a, .right, qC1) := by decide
theorem tr_XP0_N : ∀ a, NonX a → mU.transition qXP0 a = some (a, .right, qXP0) := by decide
theorem tr_XP1_N : ∀ a, NonX a → mU.transition qXP1 a = some (a, .right, qXP1) := by decide
theorem tr_RETL_nb : ∀ a, a ≠ yB → mU.transition qRETL a = some (a, .left, qRETL) := by decide
theorem tr_RETL_b : mU.transition qRETL yB = some (yB, .right, qPF) := by decide

theorem tr_e_proc {e : Fin 67} (he : IsE e) : ∀ a, IsProc a → mU.transition e a = some (a, .right, e) := by
  rcases he with rfl | rfl
  · exact tr_TESTA_proc
  · exact tr_PF_proc

theorem e_mark {e : Fin 67} (he : IsE e) (b : Bool) (L R : List Cell) :
    step mU (cfg e L (scell b :: R)) = some (cfg (Cs b) (tcell b :: L) R) := by
  rcases he with rfl | rfl <;> cases b
  · exact d_TESTA_s0 L R
  · exact d_TESTA_s1 L R
  · exact d_PF_s0 L R
  · exact d_PF_s1 L R

theorem tr_Cs_S (b : Bool) : ∀ a, IsS a → mU.transition (Cs b) a = some (a, .right, Cs b) := by
  cases b
  · exact tr_C0_S
  · exact tr_C1_S

theorem tr_XPs_N (b : Bool) : ∀ a, NonX a → mU.transition (XPs b) a = some (a, .right, XPs b) := by
  cases b
  · exact tr_XP0_N
  · exact tr_XP1_N

theorem Cs_G (b : Bool) (L R : List Cell) :
    step mU (cfg (Cs b) L (yG :: R)) = some (cfg (XPs b) (yG :: L) R) := by
  cases b
  · exact d_C0_G L R
  · exact d_C1_G L R

theorem nonX_ne {a : Cell} (h : NonX a) : a ≠ yB := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem xp_ok (b v : Bool) (hok : b = false ∨ v = true) (c : Cell) (L R : List Cell) :
    step mU (cfg (XPs b) (c :: L) (xcell v :: R)) = some (cfg qRETL L (c :: ycell v :: R)) := by
  cases b <;> cases v
  · exact d_XP0_x0 c L R
  · exact d_XP0_x1 c L R
  · simp at hok
  · exact d_XP1_x1 c L R

theorem xp_fail (c : Cell) (L R : List Cell) :
    step mU (cfg (XPs true) (c :: L) (xcell false :: R)) = some (cfg qFL1 L (c :: ycell false :: R)) :=
  d_XP1_x0 c L R

theorem xpG_ok (c : Cell) (L R : List Cell) :
    step mU (cfg (XPs false) (c :: L) (yG :: R)) = some (cfg qRETL L (c :: yG :: R)) :=
  d_XP0_G c L R

theorem xpG_fail (c : Cell) (L R : List Cell) :
    step mU (cfg (XPs true) (c :: L) (yG :: R)) = some (cfg qFL1 L (c :: yG :: R)) :=
  d_XP1_G c L R

/-- One character of a word that matches (`0`, or `1` over a set bit): mark it, mark the bit, back to `PF`. -/
theorem char_ok {e : Fin 67} (he : IsE e) (pre : List Cell) (hpre : ∀ a ∈ pre, IsProc a) (b : Bool)
    (post : List Cell) (hpost : ∀ a ∈ post, IsS a) (xs : List Bool) (cur : Cell) (hc : IsCur cur) (k j : ℕ)
    (Zt : List Cell) (hok : b = false ∨ xs[j]? = some true) :
    Run mU (cfg e (pre.reverse ++ [yB]) (scell b :: post ++ yG :: (Xz xs cur k j ++ yG :: Zt)))
      (cfg qPF [yB] (pre ++ tcell b :: post ++ yG :: (Xz xs cur k (j + 1) ++ yG :: Zt))) := by
  refine Run.step (e_mark he b _ _) ?_
  have s2 := sweepR' (q := Cs b) id IsS (tr_Cs_S b) post hpost (tcell b :: (pre.reverse ++ [yB]))
    (yG :: (Xz xs cur k j ++ yG :: Zt))
  simp only [List.map_id] at s2
  refine Run.trans s2 ?_
  refine Run.step (Cs_G b _ _) ?_
  by_cases hj : j < xs.length
  · obtain ⟨px, rest, h1, h2, h3⟩ := Xz_first xs cur k j hj hc
    rw [h1, h3]
    have s3 := sweepR' (q := XPs b) id NonX (tr_XPs_N b) px h2
      (yG :: (post.reverse ++ tcell b :: (pre.reverse ++ [yB]))) (xcell xs[j] :: rest ++ yG :: Zt)
    simp only [List.map_id] at s3
    refine Run.trans (by simpa using s3) ?_
    have hv : b = false ∨ xs[j] = true := by
      rcases hok with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [List.getElem?_eq_getElem hj] at h; exact Option.some.inj h)
    obtain ⟨c, L', hcl⟩ : ∃ c L', (px.reverse ++ yG :: (post.reverse ++ tcell b :: (pre.reverse ++ [yB]))) = c :: L' := by
      cases h : px.reverse with
      | nil => exact ⟨yG, _, rfl⟩
      | cons c L' => exact ⟨c, _, rfl⟩
    rw [hcl]
    refine Run.step (xp_ok b xs[j] hv c L' _) ?_
    have hP : ∀ a ∈ px.reverse ++ yG :: (post.reverse ++ tcell b :: pre.reverse), a ≠ yB := by
      intro a ha
      simp only [List.mem_append, List.mem_reverse, List.mem_cons] at ha
      rcases ha with ha | rfl | ha | rfl | ha
      · exact nonX_ne (h2 a ha)
      · decide
      · exact IsS_ne (hpost a ha)
      · exact tcell_ne b
      · exact IsS_ne (hpre a ha).isS
    have := goBack tr_RETL_nb tr_RETL_b _ hP c L' (ycell xs[j] :: (rest ++ yG :: Zt)) (by rw [← hcl]; simp)
    simpa using this
  · have hb : b = false := by
      rcases hok with h | h
      · exact h
      · exfalso
        have := List.getElem?_eq_none (l := xs) (i := j) (by omega)
        rw [this] at h; exact absurd h (by simp)
    subst hb
    obtain ⟨hN, hEq⟩ := Xz_full xs cur k j (by omega) hc
    rw [hEq]
    have s3 := sweepR' (q := XPs false) id NonX (tr_XPs_N false) (Xz xs cur k j) hN
      (yG :: (post.reverse ++ tcell false :: (pre.reverse ++ [yB]))) (yG :: Zt)
    simp only [List.map_id] at s3
    refine Run.trans (by simpa using s3) ?_
    obtain ⟨c, L', hcl⟩ : ∃ c L', ((Xz xs cur k j).reverse ++ yG :: (post.reverse ++ tcell false :: (pre.reverse ++ [yB]))) = c :: L' := by
      cases h : (Xz xs cur k j).reverse with
      | nil => exact ⟨yG, _, rfl⟩
      | cons c L' => exact ⟨c, _, rfl⟩
    rw [hcl]
    refine Run.step (xpG_ok c L' _) ?_
    have hP : ∀ a ∈ (Xz xs cur k j).reverse ++ yG :: (post.reverse ++ tcell false :: pre.reverse), a ≠ yB := by
      intro a ha
      simp only [List.mem_append, List.mem_reverse, List.mem_cons] at ha
      rcases ha with ha | rfl | ha | rfl | ha
      · exact nonX_ne (hN a ha)
      · decide
      · exact IsS_ne (hpost a ha)
      · exact tcell_ne false
      · exact IsS_ne (hpre a ha).isS
    have := goBack tr_RETL_nb tr_RETL_b _ hP c L' (yG :: Zt) (by rw [← hcl]; simp)
    simpa using this

/-- Bit cells of the X zone. -/
def IsXY (a : Cell) : Prop := a = yx0 ∨ a = yx1 ∨ a = yy0 ∨ a = yy1

instance : DecidablePred IsXY := fun a => by unfold IsXY; infer_instance

/-- Cells that `FL1` crosses going left. -/
def IsXC (a : Cell) : Prop := IsXY a ∨ IsCur a

instance : DecidablePred IsXC := fun a => by unfold IsXC; infer_instance

/-- Unmark a bit cell. -/
def cl (a : Cell) : Cell := if a = yy0 then yx0 else if a = yy1 then yx1 else a

theorem NonX_isXC {a : Cell} (h : NonX a) : IsXC a := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem tr_FL1_XC : ∀ a, IsXC a → mU.transition qFL1 a = some (a, .left, qFL1) := by decide

theorem fl1_run (c : Cell) (L' R Q : List Cell) (hQ : ∀ a ∈ Q, IsXC a) (M : List Cell)
    (e : c :: L' = Q ++ yG :: M) :
    Run mU (cfg qFL1 L' (c :: R)) (cfg qXCF (yG :: M) (Q.reverse ++ R)) := by
  cases Q with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Run.step (d_FL1_G _ _) (Run.refl _)
  | cons a Q' =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have s := sweepL' (q := qFL1) id IsXC tr_FL1_XC Q' (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
      c (hQ c List.mem_cons_self) yG M R
    refine Run.trans (by simpa using s) ?_
    refine Run.step (d_FL1_G _ _) ?_
    simpa using Run.refl _

theorem bitsM_XY (xs : List Bool) (j : ℕ) : ∀ a ∈ bitsM xs j, IsXY a := by
  intro a ha
  unfold bitsM at ha
  rcases List.mem_append.1 ha with ha | ha <;>
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    cases x <;> simp [ycell, xcell, IsXY]

theorem cl_bits (xs : List Bool) (j : ℕ) : (bitsM xs j).map cl = bitsM xs 0 := by
  unfold bitsM
  simp only [List.map_append, List.map_map, List.take_zero, List.drop_zero, List.map_nil, List.nil_append]
  have h1 : (cl ∘ ycell) = xcell := by funext x; cases x <;> decide
  have h2 : (cl ∘ xcell) = xcell := by funext x; cases x <;> decide
  rw [h1, h2, ← List.map_append, List.take_append_drop]

theorem Xz_eq (xs : List Bool) (cur : Cell) (k j : ℕ) :
    Xz xs cur k j = (bitsM xs j).take k ++ cur :: (bitsM xs j).drop k := rfl

theorem cl_ne : ∀ a, IsXY a → cl a ≠ yB := by decide

/-- A cleaning pass over the X zone: the `y` marks are removed, the cursor is rewritten. -/
theorem xclean_pass (e n pg nxt : Fin 67) (cur cur' : Cell) (xs : List Bool) (j k : ℕ) (Sl : List Cell)
    (hSl : ∀ a ∈ Sl, a ≠ yB) (hcn : cur' ≠ yB) (Zt : List Cell)
    (hE : ∀ a, IsXY a → mU.transition e a = some (cl a, .right, e))
    (hcur : mU.transition e cur = some (cur', .right, n))
    (hN : ∀ a, IsXY a → mU.transition n a = some (cl a, .right, n))
    (hG : mU.transition n yG = some (yG, .left, pg))
    (hs : ∀ a, a ≠ yB → mU.transition pg a = some (a, .left, pg))
    (hb : mU.transition pg yB = some (yB, .right, nxt)) :
    Run mU (cfg e (yG :: (Sl ++ [yB])) (Xz xs cur k j ++ yG :: Zt))
      (cfg nxt [yB] (Sl.reverse ++ yG :: (Xz xs cur' k 0 ++ yG :: Zt))) := by
  rw [Xz_eq]
  set X := bitsM xs j with hX
  have hA : ∀ a ∈ X.take k, IsXY a := fun a ha => bitsM_XY xs j a (List.mem_of_mem_take ha)
  have hB : ∀ a ∈ X.drop k, IsXY a := fun a ha => bitsM_XY xs j a (List.mem_of_mem_drop ha)
  have e0 : (X.take k ++ cur :: X.drop k) ++ yG :: Zt = X.take k ++ cur :: (X.drop k ++ yG :: Zt) := by simp
  rw [e0]
  have s1 := sweepR' (q := e) cl IsXY hE (X.take k) hA (yG :: (Sl ++ [yB])) (cur :: (X.drop k ++ yG :: Zt))
  refine Run.trans s1 ?_
  refine Run.step (stepR' hcur _ _) ?_
  have s2 := sweepR' (q := n) cl IsXY hN (X.drop k) hB (cur' :: (((X.take k).map cl).reverse ++ yG :: (Sl ++ [yB])))
    (yG :: Zt)
  refine Run.trans s2 ?_
  obtain ⟨c, L'', hcl⟩ : ∃ c L'', (((X.drop k).map cl).reverse ++ cur' :: (((X.take k).map cl).reverse ++ yG :: (Sl ++ [yB]))) = c :: L'' := by
    cases h : ((X.drop k).map cl).reverse with
    | nil => exact ⟨cur', _, rfl⟩
    | cons c L' => exact ⟨c, _, rfl⟩
  rw [hcl]
  refine Run.step (stepL' hG c L'' Zt) ?_
  have hP : ∀ a ∈ ((X.drop k).map cl).reverse ++ cur' :: (((X.take k).map cl).reverse ++ yG :: Sl), a ≠ yB := by
    intro a ha
    simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.mem_map] at ha
    rcases ha with ⟨x, hx, rfl⟩ | rfl | ⟨x, hx, rfl⟩ | rfl | ha
    · exact cl_ne x (hB x hx)
    · exact hcn
    · exact cl_ne x (hA x hx)
    · decide
    · exact hSl a ha
  have := goBack hs hb _ hP c L'' (yG :: Zt) (by rw [← hcl]; simp)
  have e1 : (X.take k).map cl = (bitsM xs 0).take k := by
    rw [← cl_bits xs j, List.map_take]
  have e2 : (X.drop k).map cl = (bitsM xs 0).drop k := by
    rw [← cl_bits xs j, List.map_drop]
  have eP : (((X.drop k).map cl).reverse ++ cur' :: (((X.take k).map cl).reverse ++ yG :: Sl)).reverse ++ yG :: Zt =
      Sl.reverse ++ yG :: (Xz xs cur' k 0 ++ yG :: Zt) := by
    rw [e1, e2]; unfold Xz insAt; simp
  rw [eP] at this
  exact this

theorem xco_A (xs : List Bool) (j k : ℕ) (Sl : List Cell) (hSl : ∀ a ∈ Sl, a ≠ yB) (Zt : List Cell) :
    Run mU (cfg qXCO (yG :: (Sl ++ [yB])) (Xz xs ycA k j ++ yG :: Zt))
      (cfg qPF [yB] (Sl.reverse ++ yG :: (Xz xs ycB k 0 ++ yG :: Zt))) :=
  xclean_pass qXCO qXPA qPGA qPF ycA ycB xs j k Sl hSl (by decide) Zt (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem xco_B (xs : List Bool) (j k : ℕ) (Sl : List Cell) (hSl : ∀ a ∈ Sl, a ≠ yB) (Zt : List Cell) :
    Run mU (cfg qXCO (yG :: (Sl ++ [yB])) (Xz xs ycB k j ++ yG :: Zt))
      (cfg qTESTA [yB] (Sl.reverse ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt))) :=
  xclean_pass qXCO qXPB qPGB qTESTA ycB ycA xs j k Sl hSl (by decide) Zt (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem xcf_A (xs : List Bool) (j k : ℕ) (Sl : List Cell) (hSl : ∀ a ∈ Sl, a ≠ yB) (Zt : List Cell) :
    Run mU (cfg qXCF (yG :: (Sl ++ [yB])) (Xz xs ycA k j ++ yG :: Zt))
      (cfg qSKM1 [yB] (Sl.reverse ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt))) :=
  xclean_pass qXCF qXPC qPGC qSKM1 ycA ycA xs j k Sl hSl (by decide) Zt (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem xcf_B (xs : List Bool) (j k : ℕ) (Sl : List Cell) (hSl : ∀ a ∈ Sl, a ≠ yB) (Zt : List Cell) :
    Run mU (cfg qXCF (yG :: (Sl ++ [yB])) (Xz xs ycB k j ++ yG :: Zt))
      (cfg qCLEAN2 [yB] (Sl.reverse ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt))) :=
  xclean_pass qXCF qXPD qPGD qCLEAN2 ycB ycA xs j k Sl hSl (by decide) Zt (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- A `1` over a clear (or missing) bit: the test of this rule fails; the machine ends in `XCF`. -/
theorem char_fail {e : Fin 67} (he : IsE e) (pre : List Cell) (hpre : ∀ a ∈ pre, IsProc a)
    (post : List Cell) (hpost : ∀ a ∈ post, IsS a) (xs : List Bool) (cur : Cell) (hc : IsCur cur) (k j : ℕ)
    (Zt : List Cell) (hbad : xs[j]? ≠ some true) :
    ∃ j', Run mU (cfg e (pre.reverse ++ [yB]) (scell true :: post ++ yG :: (Xz xs cur k j ++ yG :: Zt)))
      (cfg qXCF (yG :: ((post.reverse ++ tcell true :: pre.reverse) ++ [yB])) (Xz xs cur k j' ++ yG :: Zt)) := by
  have r1 : Run mU (cfg e (pre.reverse ++ [yB]) (scell true :: post ++ yG :: (Xz xs cur k j ++ yG :: Zt)))
      (cfg (Cs true) (tcell true :: (pre.reverse ++ [yB])) (post ++ yG :: (Xz xs cur k j ++ yG :: Zt))) :=
    Run.step (e_mark he true _ _) (Run.refl _)
  have s2 := sweepR' (q := Cs true) id IsS (tr_Cs_S true) post hpost (tcell true :: (pre.reverse ++ [yB]))
    (yG :: (Xz xs cur k j ++ yG :: Zt))
  simp only [List.map_id] at s2
  have r2 := Run.trans r1 (Run.trans s2 (Run.step (Cs_G true _ _) (Run.refl _)))
  by_cases hj : j < xs.length
  · have hxj : xs[j] = false := by
      rw [List.getElem?_eq_getElem hj] at hbad
      cases h : xs[j] with
      | false => rfl
      | true => rw [h] at hbad; exact absurd rfl hbad
    obtain ⟨px, rest, h1, h2, h3⟩ := Xz_first xs cur k j hj hc
    refine ⟨j + 1, ?_⟩
    rw [h1] at r2
    rw [h1, h3]
    have s3 := sweepR' (q := XPs true) id NonX (tr_XPs_N true) px h2
      (yG :: (post.reverse ++ tcell true :: (pre.reverse ++ [yB]))) (xcell xs[j] :: rest ++ yG :: Zt)
    simp only [List.map_id] at s3
    refine Run.trans (by simpa using r2) (Run.trans (by simpa using s3) ?_)
    obtain ⟨c, L', hcl⟩ : ∃ c L', (px.reverse ++ yG :: (post.reverse ++ tcell true :: (pre.reverse ++ [yB]))) = c :: L' := by
      cases h : px.reverse with
      | nil => exact ⟨yG, _, rfl⟩
      | cons c L' => exact ⟨c, _, rfl⟩
    rw [hcl, hxj]
    refine Run.step (xp_fail c L' _) ?_
    have := fl1_run c L' (ycell false :: (rest ++ yG :: Zt)) px.reverse
      (fun a ha => NonX_isXC (h2 a (List.mem_reverse.1 ha))) _ hcl.symm
    simpa [hxj] using this
  · refine ⟨j, ?_⟩
    obtain ⟨hN, hEq⟩ := Xz_full xs cur k j (by omega) hc
    have s3 := sweepR' (q := XPs true) id NonX (tr_XPs_N true) (Xz xs cur k j) hN
      (yG :: (post.reverse ++ tcell true :: (pre.reverse ++ [yB]))) (yG :: Zt)
    simp only [List.map_id] at s3
    refine Run.trans r2 (Run.trans s3 ?_)
    obtain ⟨c, L', hcl⟩ : ∃ c L', ((Xz xs cur k j).reverse ++ yG :: (post.reverse ++ tcell true :: (pre.reverse ++ [yB]))) = c :: L' := by
      cases h : (Xz xs cur k j).reverse with
      | nil => exact ⟨yG, _, rfl⟩
      | cons c L' => exact ⟨c, _, rfl⟩
    rw [hcl]
    refine Run.step (xpG_fail c L' _) ?_
    have := fl1_run c L' (yG :: Zt) (Xz xs cur k j).reverse
      (fun a ha => NonX_isXC (hN a (List.mem_reverse.1 ha))) _ hcl.symm
    simpa using this

end ConjectureMachines.UC
