/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhS

/-!
# Phase lemmas: creating the X zone

From `CREATE0` on the string `s` (first word `w` of length `W ≥ 1`) to `TESTA` on `S G cA x0^W G`.
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

/-- The processed cell of a bit. -/
def tcell : Bool → Cell
  | false => yt0
  | true => yt1

/-- The unprocessed cell of a bit. -/
def scell : Bool → Cell
  | false => ys0
  | true => ys1

/-- The cells of the string zone: the first `k` bits of `w` processed, the others not. -/
def Smark (w : List Bool) (k : ℕ) : List Cell := (w.take k).map tcell ++ (w.drop k).map scell

/-- The cells of a string zone. -/
def IsS (a : Cell) : Prop := a = ys0 ∨ a = ys1 ∨ a = ysp ∨ a = yt0 ∨ a = yt1 ∨ a = yspd

instance : DecidablePred IsS := fun a => by unfold IsS; infer_instance

theorem Smark_step (w : List Bool) (k : ℕ) (hk : k < w.length) :
    ∃ b : Bool, Smark w k = (w.take k).map tcell ++ scell b :: (w.drop (k + 1)).map scell ∧
      Smark w (k + 1) = (w.take k).map tcell ++ tcell b :: (w.drop (k + 1)).map scell := by
  refine ⟨w[k], ?_, ?_⟩
  · unfold Smark
    rw [List.drop_eq_getElem_cons hk]
    rfl
  · unfold Smark
    rw [List.take_succ, List.getElem?_eq_getElem hk]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]

theorem tr_CLOOP_t : ∀ a, (a = yt0 ∨ a = yt1) → mU.transition qCLOOP a = some (a, .right, qCLOOP) := by decide
theorem tr_CR1_S : ∀ a, IsS a → mU.transition qCR1 a = some (a, .right, qCR1) := by decide
theorem tr_CR2_x : ∀ a, (a = ycA ∨ a = yx0) → mU.transition qCR2 a = some (a, .right, qCR2) := by decide
theorem tr_GOL2_nb : ∀ a, a ≠ yB → mU.transition qGOL2 a = some (a, .left, qGOL2) := by decide
theorem tr_GOL2_b : mU.transition qGOL2 yB = some (yB, .right, qCLOOP) := by decide

theorem clo_mark (b : Bool) (L R : List Cell) :
    step mU (cfg qCLOOP L (scell b :: R)) = some (cfg qCR1 (tcell b :: L) R) := by
  cases b
  · exact d_CLOOP_s0 L R
  · exact d_CLOOP_s1 L R

theorem tcell_ne (b : Bool) : tcell b ≠ yB := by cases b <;> decide
theorem scell_ne (b : Bool) : scell b ≠ yB := by cases b <;> decide
theorem IsS_ne {a : Cell} (h : IsS a) : a ≠ yB := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- One round of the creation loop: mark the next bit, append one `x0`. -/
theorem create_iter (w : List Bool) (rest : List Cell) (hrest : ∀ a ∈ rest, IsS a) (k : ℕ)
    (hk : k < w.length) :
    Run mU (cfg qCLOOP [yB] (Smark w k ++ rest ++ [yG, ycA] ++ List.replicate k yx0 ++ [yG]))
      (cfg qCLOOP [yB] (Smark w (k + 1) ++ rest ++ [yG, ycA] ++ List.replicate (k + 1) yx0 ++ [yG])) := by
  obtain ⟨b, h1, h2⟩ := Smark_step w k hk
  set tpre := (w.take k).map tcell with htpre
  set sufs := (w.drop (k + 1)).map scell with hsufs
  rw [h1, h2]
  -- skip the processed cells
  have s1 := sweepR' (q := qCLOOP) id (fun a => a = yt0 ∨ a = yt1) tr_CLOOP_t tpre
    (by
      intro a ha
      simp only [htpre, List.mem_map] at ha
      obtain ⟨x, _, rfl⟩ := ha
      cases x <;> simp [tcell])
    [yB] (scell b :: sufs ++ rest ++ [yG, ycA] ++ List.replicate k yx0 ++ [yG])
  simp only [List.map_id] at s1
  refine Run.trans (by simpa using s1) ?_
  refine Run.step (clo_mark b _ _) ?_
  -- cross the rest of S
  have s2 := sweepR' (q := qCR1) id IsS tr_CR1_S (sufs ++ rest)
    (by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · simp only [hsufs, List.mem_map] at ha
        obtain ⟨x, _, rfl⟩ := ha
        cases x <;> simp [scell, IsS]
      · exact hrest a ha)
    (tcell b :: (tpre.reverse ++ [yB])) ([yG, ycA] ++ List.replicate k yx0 ++ [yG])
  simp only [List.map_id] at s2
  refine Run.trans (by simpa using s2) ?_
  refine Run.step (d_CR1_G _ _) ?_
  have s3 := sweepR' (q := qCR2) id (fun a => a = ycA ∨ a = yx0) tr_CR2_x (ycA :: List.replicate k yx0)
    (by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact Or.inl rfl
      · exact Or.inr (List.eq_of_mem_replicate ha))
    (yG :: (rest.reverse ++ (sufs.reverse ++ tcell b :: (tpre.reverse ++ [yB])))) [yG]
  simp only [List.map_id] at s3
  refine Run.trans (by simpa using s3) ?_
  refine Run.step (d_CR2_G _ _) ?_
  rw [cfg_nil_R]
  refine Run.step (d_CR3_B _ _ _) ?_
  have hP : ∀ a ∈ yx0 :: ((ycA :: List.replicate k yx0).reverse ++ yG ::
      (rest.reverse ++ (sufs.reverse ++ tcell b :: tpre.reverse))), a ≠ yB := by
    intro a ha
    simp only [List.mem_cons, List.mem_append, List.mem_reverse, List.mem_replicate, hsufs, htpre,
      List.mem_map] at ha
    rcases ha with rfl | ((rfl | ⟨_, rfl⟩) | rfl | ha)
    · decide
    · decide
    · decide
    · decide
    · rcases ha with ha | (ha | rfl | ha)
      · exact IsS_ne (hrest a ha)
      · obtain ⟨x, _, rfl⟩ := ha; exact scell_ne x
      · exact tcell_ne b
      · obtain ⟨x, _, rfl⟩ := ha; exact tcell_ne x
  have := goBack tr_GOL2_nb tr_GOL2_b _ hP yx0
    ((ycA :: List.replicate k yx0).reverse ++ yG :: (rest.reverse ++ (sufs.reverse ++ tcell b :: (tpre.reverse ++ [yB]))))
    [yG] (by simp)
  simpa [List.reverse_append, List.replicate_succ', List.reverse_cons] using this

/-- Unprocessed string cells. -/
def IsU (a : Cell) : Prop := a = ys0 ∨ a = ys1 ∨ a = ysp

instance : DecidablePred IsU := fun a => by unfold IsU; infer_instance

theorem IsU.isS {a : Cell} (h : IsU a) : IsS a := by
  rcases h with rfl | rfl | rfl <;> decide

theorem create_loop (w : List Bool) (rest : List Cell) (hrest : ∀ a ∈ rest, IsS a) :
    ∀ n k, k + n = w.length →
      Run mU (cfg qCLOOP [yB] (Smark w k ++ rest ++ [yG, ycA] ++ List.replicate k yx0 ++ [yG]))
        (cfg qCLOOP [yB] (Smark w w.length ++ rest ++ [yG, ycA] ++ List.replicate w.length yx0 ++ [yG])) := by
  intro n
  induction n with
  | zero => intro k hk; simp only [Nat.add_zero] at hk; subst hk; exact Run.refl _
  | succ n ih =>
    intro k hk
    exact Run.trans (create_iter w rest hrest k (by omega)) (ih (k + 1) (by omega))

theorem tr_CREATE0_ : True := trivial
theorem tr_SC1_S : ∀ a, IsU a → mU.transition qSC1 a = some (a, .right, qSC1) := by decide
theorem tr_GOLR_b : mU.transition qGOLR yB = some (yB, .right, qINC) := by decide

theorem scell_IsU (b : Bool) : IsU (scell b) := by cases b <;> simp [IsU, scell]

/-- The creation starts: append the cursor `cA` and a closing `G`, back to the first cell. -/
theorem create_start (b : Bool) (w' : List Bool) (rest : List Cell) (hrest : ∀ a ∈ rest, IsU a) :
    Run mU (cfg qCREATE0 [yB] ((b :: w').map scell ++ rest ++ [yG]))
      (cfg qCLOOP [yB] (Smark (b :: w') 0 ++ rest ++ [yG, ycA] ++ List.replicate 0 yx0 ++ [yG])) := by
  have step1 : step mU (cfg qCREATE0 [yB] (scell b :: (w'.map scell ++ rest ++ [yG]))) =
      some (cfg qSC1 (scell b :: [yB]) (w'.map scell ++ rest ++ [yG])) := by
    cases b
    · exact stepR' (by decide) _ _
    · exact stepR' (by decide) _ _
  refine Run.step (by simpa using step1) ?_
  have s1 := sweepR' (q := qSC1) id IsU tr_SC1_S (w'.map scell ++ rest)
    (by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
        exact scell_IsU x
      · exact hrest a ha)
    (scell b :: [yB]) [yG]
  simp only [List.map_id] at s1
  refine Run.trans (by simpa using s1) ?_
  refine Run.step (d_SC1_G _ _) ?_
  rw [cfg_nil_R]
  refine Run.step (d_SC2_B _ _) ?_
  rw [cfg_nil_R]
  refine Run.step (d_SC3_B ycA _ _) ?_
  have hP : ∀ a ∈ ycA :: yG :: (rest.reverse ++ ((w'.map scell).reverse ++ [scell b])), a ≠ yB := by
    intro a ha
    simp only [List.mem_cons, List.mem_append, List.mem_reverse, List.mem_map, List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl | rfl | ha | ⟨x, _, rfl⟩ | rfl
    · decide
    · decide
    · exact IsS_ne (hrest a ha).isS
    · exact scell_ne x
    · exact scell_ne b
  have := goBack tr_GOL2_nb tr_GOL2_b _ hP ycA
    (yG :: (rest.reverse ++ ((w'.map scell).reverse ++ scell b :: [yB]))) [yG] (by simp)
  simpa [Smark, List.reverse_append] using this

theorem tr_CLGL_nb : ∀ a, a ≠ yB → mU.transition qCLGL a = some (a, .left, qCLGL) := by decide
theorem tr_CLGL_b : mU.transition qCLGL yB = some (yB, .right, qCLEAN1) := by decide

theorem cloop_stop (e : Cell) (he : e = ysp ∨ e = yG) (c : Cell) (L R : List Cell) :
    step mU (cfg qCLOOP (c :: L) (e :: R)) = some (cfg qCLGL L (c :: e :: R)) := by
  rcases he with rfl | rfl
  · exact d_CLOOP_sp c L R
  · exact d_CLOOP_G c L R

/-- The creation loop ends: all `W ≥ 1` bits are processed; scan back to the first cell. -/
theorem end_a (w : List Bool) (hw : w ≠ []) (e : Cell) (he : e = ysp ∨ e = yG) (R : List Cell) :
    Run mU (cfg qCLOOP [yB] (w.map tcell ++ e :: R)) (cfg qCLEAN1 [yB] (w.map tcell ++ e :: R)) := by
  have s1 := sweepR' (q := qCLOOP) id (fun a => a = yt0 ∨ a = yt1) tr_CLOOP_t (w.map tcell)
    (by
      intro a ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
      cases x <;> simp [tcell])
    [yB] (e :: R)
  simp only [List.map_id] at s1
  refine Run.trans s1 ?_
  obtain ⟨c, L', hcl⟩ : ∃ c L', ((w.map tcell).reverse ++ [yB]) = c :: L' := by
    cases h : (w.map tcell).reverse with
    | nil => exfalso; simp at h; exact hw h
    | cons c L' => exact ⟨c, L' ++ [yB], by simp⟩
  rw [hcl]
  refine Run.step (cloop_stop e he c L' R) ?_
  have hP : ∀ a ∈ (w.map tcell).reverse, a ≠ yB := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
    exact tcell_ne x
  have := goBack tr_CLGL_nb tr_CLGL_b _ hP c L' (e :: R) hcl.symm
  simpa using this

/-- Remove the processed mark of a string cell. -/
def unm (a : Cell) : Cell :=
  if a = yt0 then ys0 else if a = yt1 then ys1 else if a = yspd then ysp else a

theorem tr_CLEAN1_S : ∀ a, IsS a → mU.transition qCLEAN1 a = some (unm a, .right, qCLEAN1) := by decide
theorem unm_ne : ∀ a, IsS a → unm a ≠ yB := by decide
theorem tr_GOL4_nb : ∀ a, a ≠ yB → mU.transition qGOL4 a = some (a, .left, qGOL4) := by decide
theorem tr_GOL4_b : mU.transition qGOL4 yB = some (yB, .right, qTESTA) := by decide

theorem unm_U {a : Cell} (h : IsU a) : unm a = a := by
  rcases h with rfl | rfl | rfl <;> decide

theorem unm_tcell (b : Bool) : unm (tcell b) = scell b := by cases b <;> decide

/-- Clean the marks of the string zone `l` (followed by `G`) and go back to the first cell, in state `TESTA`. -/
theorem clean1_end (l : List Cell) (hl : ∀ a ∈ l, IsS a) (hne : l ≠ []) (R : List Cell) :
    Run mU (cfg qCLEAN1 [yB] (l ++ yG :: R)) (cfg qTESTA [yB] (l.map unm ++ yG :: R)) := by
  have s1 := sweepR' (q := qCLEAN1) unm IsS tr_CLEAN1_S l hl [yB] (yG :: R)
  refine Run.trans s1 ?_
  obtain ⟨c, L', hcl⟩ : ∃ c L', ((l.map unm).reverse ++ [yB]) = c :: L' := by
    cases h : (l.map unm).reverse with
    | nil => exfalso; simp at h; exact hne h
    | cons c L' => exact ⟨c, L' ++ [yB], by simp⟩
  rw [hcl]
  refine Run.step (d_CLEAN1_G c L' R) ?_
  have hP : ∀ a ∈ (l.map unm).reverse, a ≠ yB := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
    exact unm_ne x (hl x hx)
  have := goBack tr_GOL4_nb tr_GOL4_b _ hP c L' (yG :: R) hcl.symm
  simpa using this

/-- The whole creation, for a first word `b :: w'` and the rest of the string zone `rest`. -/
theorem create_run (b : Bool) (w' : List Bool) (rest : List Cell) (hrest : ∀ a ∈ rest, IsU a)
    (hr2 : rest = [] ∨ ∃ r', rest = ysp :: r') :
    Run mU (cfg qCREATE0 [yB] ((b :: w').map scell ++ rest ++ [yG]))
      (cfg qTESTA [yB] ((b :: w').map scell ++ rest ++ [yG, ycA] ++ List.replicate (b :: w').length yx0 ++ [yG])) := by
  have hrS : ∀ a ∈ rest, IsS a := fun a ha => (hrest a ha).isS
  refine Run.trans (create_start b w' rest hrest) ?_
  refine Run.trans (create_loop (b :: w') rest hrS (b :: w').length 0 (by simp)) ?_
  have hS : Smark (b :: w') (b :: w').length = (b :: w').map tcell := by
    simp [Smark]
  rw [hS]
  have hne : (b :: w') ≠ [] := by simp
  have hl : ∀ a ∈ (b :: w').map tcell ++ rest, IsS a := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
      cases x <;> simp [tcell, IsS]
    · exact hrS a ha
  have hmap : ((b :: w').map tcell ++ rest).map unm = (b :: w').map scell ++ rest := by
    rw [List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro x _; exact unm_tcell x
    · conv_rhs => rw [← List.map_id rest]
      apply List.map_congr_left
      intro x hx; exact unm_U (hrest x hx)
  rcases hr2 with rfl | ⟨r', rfl⟩
  · -- the first word is the whole string
    have e1 : (b :: w').map tcell ++ [] ++ [yG, ycA] ++ List.replicate (b :: w').length yx0 ++ [yG] =
        (b :: w').map tcell ++ yG :: ([ycA] ++ List.replicate (b :: w').length yx0 ++ [yG]) := by simp
    rw [e1]
    refine Run.trans (end_a (b :: w') hne yG (Or.inr rfl) ([ycA] ++ List.replicate (b :: w').length yx0 ++ [yG])) ?_
    have := clean1_end ((b :: w').map tcell) (by simpa using hl) (by simp)
      ([ycA] ++ List.replicate (b :: w').length yx0 ++ [yG])
    have hm : ((b :: w').map tcell).map unm = (b :: w').map scell := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _; exact unm_tcell x
    rw [hm] at this
    simpa using this
  · have e1 : (b :: w').map tcell ++ ysp :: r' ++ [yG, ycA] ++ List.replicate (b :: w').length yx0 ++ [yG] =
        (b :: w').map tcell ++ ysp :: (r' ++ [yG, ycA] ++ List.replicate (b :: w').length yx0 ++ [yG]) := by simp
    rw [e1]
    refine Run.trans (end_a (b :: w') hne ysp (Or.inl rfl)
      (r' ++ [yG, ycA] ++ List.replicate (b :: w').length yx0 ++ [yG])) ?_
    have e3 : (b :: w').map tcell ++ ysp :: (r' ++ [yG, ycA] ++ List.replicate (b :: w').length yx0 ++ [yG]) =
        ((b :: w').map tcell ++ ysp :: r') ++ yG :: ([ycA] ++ List.replicate (b :: w').length yx0 ++ [yG]) := by simp
    rw [e3]
    have := clean1_end ((b :: w').map tcell ++ ysp :: r') (by simpa using hl) (by simp)
      ([ycA] ++ List.replicate (b :: w').length yx0 ++ [yG])
    have hm : ((b :: w').map tcell ++ ysp :: r').map unm = (b :: w').map scell ++ ysp :: r' := by
      rw [List.map_append, List.map_map]
      congr 1
      · apply List.map_congr_left
        intro x _; exact unm_tcell x
      · simp only [List.map_cons]
        refine congrArg₂ _ (by decide) ?_
        conv_rhs => rw [← List.map_id r']
        apply List.map_congr_left
        intro x hx; exact unm_U (hrest x (List.mem_cons_of_mem _ hx))
    rw [hm] at this
    simpa using this

/-- Width 0: the first character is `;`, the string is skipped (back to `INC`). -/
theorem create_skip (R : List Cell) :
    Run mU (cfg qCREATE0 [yB] (ysp :: R)) (cfg qINC [yB] (ysp :: R)) := by
  refine Run.step (d_CREATE0_sp yB [] _) ?_
  refine Run.step (d_GOLR_B _ _) ?_
  exact Run.refl _

theorem enc_wordToks (w : List Bool) : enc (wordToks w) = w.map scell := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [wordToks, enc, encTok, scell] at ih ⊢ <;> exact ih

theorem str_decomp : ∀ s : Str, ∃ tl, s = wordToks (splitWords s).1 ++ tl ∧ (tl = [] ∨ ∃ t, tl = Tok.sc :: t)
  | [] => ⟨[], by simp [splitWords, wordToks]⟩
  | Tok.sc :: t => ⟨Tok.sc :: t, by simp [splitWords, wordToks], Or.inr ⟨t, rfl⟩⟩
  | Tok.z :: t => by
    obtain ⟨tl, h, h2⟩ := str_decomp t
    exact ⟨tl, by simp [splitWords, wordToks]; exact h, h2⟩
  | Tok.o :: t => by
    obtain ⟨tl, h, h2⟩ := str_decomp t
    exact ⟨tl, by simp [splitWords, wordToks]; exact h, h2⟩

theorem enc_IsU (t : Str) : ∀ a ∈ enc t, IsU a := by
  intro a ha
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 ha
  cases d <;> simp [encTok, IsU]

/-- The creation, for a string of width 0: it is skipped. -/
theorem create_string0 (s : Str) (hs : s ≠ []) (hW : strW s = 0) :
    Run mU (cfg qCREATE0 [yB] (enc s ++ [yG])) (cfg qINC [yB] (enc s ++ [yG])) := by
  obtain ⟨tl, h, h2⟩ := str_decomp s
  have hw : (splitWords s).1 = [] := List.length_eq_zero_iff.1 hW
  rw [hw] at h
  simp only [wordToks, List.nil_append] at h
  rcases h2 with rfl | ⟨t, rfl⟩
  · exact absurd h hs
  · rw [h]
    exact create_skip (enc t ++ [yG])

/-- The creation, for a string of width `W ≥ 1`: `S G cA x0^W G`, ready to test the first rule. -/
theorem create_string (s : Str) (hW : 1 ≤ strW s) :
    Run mU (cfg qCREATE0 [yB] (enc s ++ [yG]))
      (cfg qTESTA [yB] (enc s ++ [yG, ycA] ++ List.replicate (strW s) yx0 ++ [yG])) := by
  obtain ⟨tl, h, h2⟩ := str_decomp s
  have hcases : ∃ b w', (splitWords s).1 = b :: w' := by
    cases hw : (splitWords s).1 with
    | nil => simp [strW, hw] at hW
    | cons b w' => exact ⟨b, w', rfl⟩
  obtain ⟨b, w', hw⟩ := hcases
  have hWl : strW s = (b :: w').length := by simp [strW, hw]
  have hE : enc s = (b :: w').map scell ++ enc tl := by
    conv_lhs => rw [h]
    rw [hw, enc_append, enc_wordToks]
  rw [hE, hWl]
  have := create_run b w' (enc tl) (enc_IsU tl)
    (by
      rcases h2 with rfl | ⟨t, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨enc t, rfl⟩)
  exact this

end ConjectureMachines.UC
