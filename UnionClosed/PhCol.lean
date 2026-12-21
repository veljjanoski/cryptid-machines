/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhRules

/-!
# Phase lemmas: the `Z` update and the increment of `X`
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

/-- Scan left over the cells `Q` (all satisfying `P`) up to a gap, then step right. -/
theorem scanL_R (q q' : Fin 67) (P : Cell → Prop)
    (hP : ∀ a, P a → mU.transition q a = some (a, .left, q))
    (hG : mU.transition q yG = some (yG, .right, q'))
    (Q : List Cell) (hQ : ∀ a ∈ Q, P a) (M : List Cell) (c : Cell) (L' R : List Cell)
    (e : c :: L' = Q ++ yG :: M) :
    Run mU (cfg q L' (c :: R)) (cfg q' (yG :: M) (Q.reverse ++ R)) := by
  cases Q with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Run.step (stepR' hG _ _) (Run.refl _)
  | cons a Q' =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have s := sweepL' (q := q) id P hP Q' (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
      c (hQ c List.mem_cons_self) yG M R
    refine Run.trans (by simpa using s) ?_
    refine Run.step (stepR' hG _ _) ?_
    simpa using Run.refl _

/-- Same, but the gap is crossed to the left. -/
theorem scanL_L (q q' : Fin 67) (P : Cell → Prop)
    (hP : ∀ a, P a → mU.transition q a = some (a, .left, q))
    (hG : mU.transition q yG = some (yG, .left, q'))
    (Q : List Cell) (hQ : ∀ a ∈ Q, P a) (m0 : Cell) (M' : List Cell) (c : Cell) (L' R : List Cell)
    (e : c :: L' = Q ++ yG :: m0 :: M') :
    Run mU (cfg q L' (c :: R)) (cfg q' M' (m0 :: yG :: (Q.reverse ++ R))) := by
  cases Q with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact Run.step (stepL' hG _ _ _) (Run.refl _)
  | cons a Q' =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have s := sweepL' (q := q) id P hP Q' (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
      c (hQ c List.mem_cons_self) yG (m0 :: M') R
    refine Run.trans (by simpa using s) ?_
    refine Run.step (stepL' hG _ _ _) ?_
    simpa using Run.refl _

/-- Token cells. -/
def IsZ (a : Cell) : Prop := a = yzp ∨ a = yzn ∨ a = yzd

instance : DecidablePred IsZ := fun a => by unfold IsZ; infer_instance

/-- Bit cells without the cursor. -/
def IsXB (a : Cell) : Prop := a = yx0 ∨ a = yx1

instance : DecidablePred IsXB := fun a => by unfold IsXB; infer_instance

/-- Bit cells and the cursor `cA`. -/
def IsXA (a : Cell) : Prop := a = yx0 ∨ a = yx1 ∨ a = ycA

instance : DecidablePred IsXA := fun a => by unfold IsXA; infer_instance

theorem IsZ_ne : ∀ a, IsZ a → a ≠ yB := by decide
theorem IsXB_ne : ∀ a, IsXB a → a ≠ yB := by decide
theorem IsXA_ne : ∀ a, IsXA a → a ≠ yB := by decide

theorem tr_ZX1_x : ∀ a, IsXB a → mU.transition qZX1 a = some (a, .right, qZX1) := by decide
theorem tr_ZM_x : ∀ a, IsXB a → mU.transition qZM a = some (a, .right, qZM) := by decide
theorem tr_ZPL_x : ∀ a, IsXB a → mU.transition qZPL a = some (a, .right, qZPL) := by decide
theorem tr_ZAm_z : ∀ a, IsZ a → mU.transition qZAm a = some (a, .right, qZAm) := by decide
theorem tr_ZAp_z : ∀ a, IsZ a → mU.transition qZAp a = some (a, .right, qZAp) := by decide
theorem tr_ZR_z : ∀ a, IsZ a → mU.transition qZR a = some (a, .left, qZR) := by decide
theorem tr_I1_x : ∀ a, IsXA a → mU.transition qI1 a = some (a, .left, qI1) := by decide

theorem xcell_XB (b : Bool) : IsXB (xcell b) := by cases b <;> simp [xcell, IsXB]

theorem map_xcell_XB (xs : List Bool) : ∀ a ∈ xs.map xcell, IsXB a := by
  intro a ha; obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha; exact xcell_XB x

theorem bitsM_zero (xs : List Bool) : bitsM xs 0 = xs.map xcell := by simp [bitsM]

/-- The token that records the value of a bit. -/
def tokOf (b : Bool) : Cell := if b then yzp else yzn

/-- The state that skips the rest of the bits, for a bit value. -/
def Zs (b : Bool) : Fin 67 := if b then qZPL else qZM

/-- The state that goes to the end of the tokens, for a bit value. -/
def ZAs (b : Bool) : Fin 67 := if b then qZAp else qZAm

theorem d_ZX2_b (b : Bool) (L R : List Cell) :
    step mU (cfg qZX2 L (xcell b :: R)) = some (cfg (Zs b) (xcell b :: L) R) := by
  cases b
  · exact d_ZX2_x0 L R
  · exact d_ZX2_x1 L R

theorem tr_Zs_x (b : Bool) : ∀ a, IsXB a → mU.transition (Zs b) a = some (a, .right, Zs b) := by
  cases b
  · exact tr_ZM_x
  · exact tr_ZPL_x

theorem d_Zs_G (b : Bool) (L R : List Cell) :
    step mU (cfg (Zs b) L (yG :: R)) = some (cfg (ZAs b) (yG :: L) R) := by
  cases b
  · exact d_ZM_G L R
  · exact d_ZPL_G L R

theorem tr_ZAs_z (b : Bool) : ∀ a, IsZ a → mU.transition (ZAs b) a = some (a, .right, ZAs b) := by
  cases b
  · exact tr_ZAm_z
  · exact tr_ZAp_z

theorem d_ZAs_B (b : Bool) (c : Cell) (L R : List Cell) :
    step mU (cfg (ZAs b) (c :: L) (yB :: R)) = some (cfg qZR L (c :: tokOf b :: R)) := by
  cases b
  · exact d_ZAm_B c L R
  · exact d_ZAp_B c L R

/-- A closed value of `X`: its token is appended to `Z` and the machine goes to the increment of `X`. -/
theorem zupd (xs : List Bool) (k : ℕ) (hk : k < xs.length) (Zl : List Cell) (hZ : ∀ a ∈ Zl, IsZ a)
    (L0 : List Cell) :
    Run mU (cfg qZX1 (yG :: L0) (Xz xs ycA k 0 ++ yG :: Zl))
      (cfg qINCX (yG :: L0) (Xz xs ycA k 0 ++ yG :: (Zl ++ [tokOf xs[k]]))) := by
  have hX : Xz xs ycA k 0 = (xs.map xcell).take k ++ ycA :: (xs.map xcell).drop k := by
    rw [Xz_eq, bitsM_zero]
  have hdrop : (xs.map xcell).drop k = xcell xs[k] :: (xs.map xcell).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
  rw [hX, hdrop]
  generalize hA : (xs.map xcell).take k = A
  generalize hB : (xs.map xcell).drop (k + 1) = B'
  have hAx : ∀ a ∈ A, IsXB a := by
    intro a ha; rw [← hA] at ha; exact map_xcell_XB xs a (List.mem_of_mem_take ha)
  have hBx : ∀ a ∈ B', IsXB a := by
    intro a ha; rw [← hB] at ha; exact map_xcell_XB xs a (List.mem_of_mem_drop ha)
  generalize hb : xs[k] = b
  have e0 : (A ++ ycA :: xcell b :: B') ++ yG :: Zl = A ++ (ycA :: xcell b :: (B' ++ yG :: Zl)) := by simp
  rw [e0]
  have s1 := sweepR' (q := qZX1) id IsXB tr_ZX1_x A hAx (yG :: L0) (ycA :: xcell b :: (B' ++ yG :: Zl))
  simp only [List.map_id] at s1
  refine Run.trans s1 (Run.step (d_ZX1_cA _ _) (Run.step (d_ZX2_b b _ _) ?_))
  have s2 := sweepR' (q := Zs b) id IsXB (tr_Zs_x b) B' hBx (xcell b :: ycA :: (A.reverse ++ yG :: L0)) (yG :: Zl)
  simp only [List.map_id] at s2
  refine Run.trans s2 (Run.step (d_Zs_G b _ _) ?_)
  have s3 := sweepR' (q := ZAs b) id IsZ (tr_ZAs_z b) Zl hZ
    (yG :: (B'.reverse ++ xcell b :: ycA :: (A.reverse ++ yG :: L0))) []
  simp only [List.map_id] at s3
  rw [cfg_nil_R] at s3
  refine Run.trans (by simpa using s3) ?_
  -- the reversed X zone
  obtain ⟨m0, M'', hXR⟩ : ∃ m0 M'', B'.reverse ++ xcell b :: ycA :: A.reverse = m0 :: M'' := by
    cases h : B'.reverse with
    | nil => exact ⟨xcell b, _, rfl⟩
    | cons c L'' => exact ⟨c, _, rfl⟩
  obtain ⟨c, L', hcl⟩ : ∃ c L', Zl.reverse ++ yG :: (B'.reverse ++ xcell b :: ycA :: (A.reverse ++ yG :: L0)) = c :: L' := by
    cases h : Zl.reverse with
    | nil => exact ⟨yG, _, rfl⟩
    | cons c L'' => exact ⟨c, _, rfl⟩
  rw [hcl]
  refine Run.step (d_ZAs_B b c L' []) ?_
  have hZr : ∀ a ∈ Zl.reverse, IsZ a := fun a ha => hZ a (List.mem_reverse.1 ha)
  have eM : B'.reverse ++ xcell b :: ycA :: (A.reverse ++ yG :: L0) = m0 :: (M'' ++ yG :: L0) := by
    have : (B'.reverse ++ xcell b :: ycA :: A.reverse) ++ yG :: L0 = (m0 :: M'') ++ yG :: L0 := by rw [hXR]
    simpa using this
  have z1 := scanL_L qZR qI1 IsZ tr_ZR_z (by decide) Zl.reverse hZr m0 (M'' ++ yG :: L0) c L' [tokOf b]
    (by rw [← hcl, eM])
  refine Run.trans z1 ?_
  have hXA : ∀ a ∈ m0 :: M'', IsXA a := by
    rw [← hXR]
    intro a ha
    simp only [List.mem_append, List.mem_reverse, List.mem_cons] at ha
    rcases ha with ha | rfl | rfl | ha
    · have := hBx a ha; rcases this with h | h <;> simp [h, IsXA]
    · rcases (xcell_XB b) with h | h <;> simp [h, IsXA]
    · simp [IsXA]
    · have := hAx a ha; rcases this with h | h <;> simp [h, IsXA]
  have z2 := scanL_R qI1 qINCX IsXA tr_I1_x (by decide) (m0 :: M'') hXA L0 m0 (M'' ++ yG :: L0)
    (yG :: (Zl.reverse.reverse ++ [tokOf b])) (by simp)
  have e1 : (m0 :: M'' ++ yG :: L0) = m0 :: (M'' ++ yG :: L0) := rfl
  refine Run.trans (by simpa using z2) ?_
  have hr : M''.reverse ++ [m0] = A ++ ycA :: xcell b :: B' := by
    have := congrArg List.reverse hXR
    simpa using this.symm
  have e2 : M''.reverse ++ m0 :: yG :: (Zl ++ [tokOf b]) = A ++ ycA :: xcell b :: (B' ++ yG :: (Zl ++ [tokOf b])) := by
    have : M''.reverse ++ m0 :: yG :: (Zl ++ [tokOf b]) = (M''.reverse ++ [m0]) ++ yG :: (Zl ++ [tokOf b]) := by simp
    rw [this, hr]; simp
  rw [e2]
  have e3 : (A ++ ycA :: xcell b :: B' ++ yG :: (Zl ++ [tokOf b])) = A ++ ycA :: xcell b :: (B' ++ yG :: (Zl ++ [tokOf b])) := by simp
  rw [e3]
  exact Run.refl _

@[simp] theorem yx0_ne_yx1 : (yx0 : Cell) ≠ yx1 := by decide
@[simp] theorem yx1_ne_yx0 : (yx1 : Cell) ≠ yx0 := by decide
@[simp] theorem ycA_ne_yx0 : (ycA : Cell) ≠ yx0 := by decide
@[simp] theorem ycA_ne_yx1 : (ycA : Cell) ≠ yx1 := by decide
@[simp] theorem yx0_ne_ycA : (yx0 : Cell) ≠ ycA := by decide
@[simp] theorem yx1_ne_ycA : (yx1 : Cell) ≠ ycA := by decide

/-- Increment of a little-endian bit list; the flag tells that it wrapped around. -/
def incBits : List Bool → List Bool × Bool
  | [] => ([], true)
  | false :: t => (true :: t, false)
  | true :: t => (false :: (incBits t).1, (incBits t).2)

/-- The same increment on the cells of the `X` zone (the cursor is transparent). -/
def incC : List Cell → List Cell × Bool
  | [] => ([], true)
  | c :: t =>
    if c = yx0 then (yx1 :: t, false)
    else if c = yx1 then (yx0 :: (incC t).1, (incC t).2)
    else (c :: (incC t).1, (incC t).2)

theorem incBits_length : ∀ xs : List Bool, (incBits xs).1.length = xs.length
  | [] => rfl
  | false :: t => rfl
  | true :: t => by simp [incBits, incBits_length t]

theorem incC_map : ∀ xs : List Bool,
    incC (xs.map xcell) = ((incBits xs).1.map xcell, (incBits xs).2)
  | [] => rfl
  | false :: t => by simp [incC, incBits, xcell]
  | true :: t => by
    simp only [List.map_cons, incC, incBits, xcell]
    simp [incC_map t]

theorem insAt_zero (c : Cell) (l : List Cell) : insAt 0 c l = c :: l := by simp [insAt]
theorem insAt_succ (k : ℕ) (c a : Cell) (l : List Cell) : insAt (k + 1) c (a :: l) = a :: insAt k c l := by
  simp [insAt]
theorem insAt_nil (k : ℕ) (c : Cell) : insAt k c [] = [c] := by simp [insAt]

theorem incC_insAt : ∀ (xs : List Bool) (k : ℕ),
    incC (insAt k ycA (xs.map xcell)) = (insAt k ycA ((incBits xs).1.map xcell), (incBits xs).2)
  | [], k => by simp [insAt_nil, incC, incBits]
  | b :: xs, 0 => by
    rw [List.map_cons, insAt_zero, incC]
    simp only [show ¬ (ycA = yx0) by decide, show ¬ (ycA = yx1) by decide, if_false]
    have := incC_map (b :: xs)
    rw [List.map_cons] at this
    rw [this, insAt_zero]
  | false :: xs, k + 1 => by
    simp [List.map_cons, insAt_succ, incC, incBits, xcell]
  | true :: xs, k + 1 => by
    simp only [List.map_cons, insAt_succ, incC, incBits, xcell]
    simp [incC_insAt xs k]

theorem incx_ok : ∀ (c : List Cell), (∀ a ∈ c, IsXA a) → (incC c).2 = false →
    ∀ (P : List Cell), (∀ a ∈ P, a ≠ yB) → ∀ R : List Cell,
    Run mU (cfg qINCX (P ++ [yB]) (c ++ R)) (cfg qTESTA [yB] (P.reverse ++ (incC c).1 ++ R)) := by
  intro c
  induction c with
  | nil => intro _ h; simp [incC] at h
  | cons a t ih =>
    intro hc h P hP R
    have ha := hc a List.mem_cons_self
    have ht : ∀ x ∈ t, IsXA x := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    by_cases h0 : a = yx0
    · subst h0
      obtain ⟨c0, L', hcl⟩ : ∃ c0 L', P ++ [yB] = c0 :: L' := by
        cases P with
        | nil => exact ⟨yB, [], rfl⟩
        | cons c0 P' => exact ⟨c0, P' ++ [yB], rfl⟩
      rw [hcl]
      refine Run.step (d_INCX_x0 c0 L' _) ?_
      have g := goBack tr_GOL4_nb tr_GOL4_b P hP c0 L' (yx1 :: (t ++ R)) hcl.symm
      simpa [incC] using g
    · by_cases h1 : a = yx1
      · subst h1
        refine Run.step (d_INCX_x1 _ _) ?_
        have hh : (incC t).2 = false := by simpa [incC] using h
        have := ih ht hh (yx0 :: P) (by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · decide
          · exact hP x hx) R
        simpa [incC] using this
      · have hcA : a = ycA := by
          rcases ha with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        subst hcA
        refine Run.step (d_INCX_cA _ _) ?_
        have hh : (incC t).2 = false := by simpa [incC] using h
        have := ih ht hh (ycA :: P) (by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · decide
          · exact hP x hx) R
        simpa [incC] using this

theorem incx_ovf : ∀ (c : List Cell), (∀ a ∈ c, IsXA a) → (incC c).2 = true →
    ∀ (L R : List Cell),
    Run mU (cfg qINCX L (c ++ yG :: R)) (cfg qPE0 (yG :: ((incC c).1.reverse ++ L)) R) := by
  intro c
  induction c with
  | nil => intro _ _ L R; exact Run.step (d_INCX_G _ _) (by simpa [incC] using Run.refl _)
  | cons a t ih =>
    intro hc h L R
    have ha := hc a List.mem_cons_self
    have ht : ∀ x ∈ t, IsXA x := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    by_cases h0 : a = yx0
    · subst h0; simp [incC] at h
    · by_cases h1 : a = yx1
      · subst h1
        refine Run.step (d_INCX_x1 _ _) ?_
        have hh : (incC t).2 = true := by simpa [incC] using h
        have := ih ht hh (yx0 :: L) R
        simpa [incC] using this
      · have hcA : a = ycA := by
          rcases ha with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        subst hcA
        refine Run.step (d_INCX_cA _ _) ?_
        have hh : (incC t).2 = true := by simpa [incC] using h
        have := ih ht hh (ycA :: L) R
        simpa [incC] using this

end ConjectureMachines.UC
