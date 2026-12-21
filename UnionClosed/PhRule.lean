/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhTest

/-!
# Phase lemmas: scanning the words of a rule
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

/-- The word `w`, laid over the bits of `xs` from position `j`, has all its `1`s over set bits. -/
def satFrom (xs : List Bool) : ℕ → List Bool → Prop
  | _, [] => True
  | j, b :: w => (b = true → xs[j]? = some true) ∧ satFrom xs (j + 1) w

theorem IsE_PF : IsE qPF := Or.inr rfl

/-- Sweep the processed cells in state `e`, from a middle position. -/
theorem sweep_proc {e : Fin 67} (he : IsE e) (Q P R : List Cell) (hP : ∀ a ∈ P, IsProc a) :
    Run mU (cfg e (Q.reverse ++ [yB]) (P ++ R)) (cfg e ((Q ++ P).reverse ++ [yB]) R) := by
  have s := sweepR' (q := e) id IsProc (tr_e_proc he) P hP (Q.reverse ++ [yB]) R
  simp only [List.map_id] at s
  simpa using s

/-- A non-empty word that fits over the bits: all its characters are processed, the head is back at the start. -/
theorem word_ok (w : List Bool) (hw : w ≠ []) :
    ∀ (e : Fin 67) (he : IsE e) (Qp : List Cell) (hQp : ∀ a ∈ Qp, IsProc a) (post : List Cell)
      (hpost : ∀ a ∈ post, IsS a) (xs : List Bool) (cur : Cell) (hc : IsCur cur) (k j : ℕ) (Zt : List Cell)
      (hsat : satFrom xs j w),
    Run mU (cfg e (Qp.reverse ++ [yB]) (w.map scell ++ post ++ yG :: (Xz xs cur k j ++ yG :: Zt)))
      (cfg qPF [yB] (Qp ++ w.map tcell ++ post ++ yG :: (Xz xs cur k (j + w.length) ++ yG :: Zt))) := by
  induction w with
  | nil => exact absurd rfl hw
  | cons b w' ih =>
    intro e he Qp hQp post hpost xs cur hc k j Zt hsat
    have hok : b = false ∨ xs[j]? = some true := by
      cases b
      · exact Or.inl rfl
      · exact Or.inr (hsat.1 rfl)
    have r1 := char_ok he Qp hQp b (w'.map scell ++ post)
      (by
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
          cases x <;> simp [scell, IsS]
        · exact hpost a ha)
      xs cur hc k j Zt hok
    cases w' with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.nil_append, List.length_cons, List.length_nil] at r1 ⊢
      simpa using r1
    | cons c w'' =>
      have hQ' : ∀ a ∈ Qp ++ [tcell b], IsProc a := by
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact hQp a ha
        · rw [List.mem_singleton] at ha; subst ha; cases b <;> simp [tcell, IsProc]
      have r2 := sweep_proc IsE_PF [] (Qp ++ [tcell b])
        (((c :: w'').map scell ++ post) ++ yG :: (Xz xs cur k (j + 1) ++ yG :: Zt)) hQ'
      have ih' := ih (by simp) qPF IsE_PF (Qp ++ [tcell b]) hQ' post hpost xs cur hc k (j + 1) Zt hsat.2
      refine Run.trans r1 (Run.trans (by simpa using r2) ?_)
      have e1 : (Qp ++ [tcell b] ++ (c :: w'').map tcell ++ post ++ yG :: (Xz xs cur k (j + 1 + (c :: w'').length) ++ yG :: Zt))
          = Qp ++ (tcell b :: (c :: w'').map tcell) ++ post ++ yG :: (Xz xs cur k (j + (b :: c :: w'').length) ++ yG :: Zt) := by
        simp only [List.length_cons]; rw [show j + 1 + (w''.length + 1) = j + (w''.length + 1 + 1) by omega]; simp
      rw [e1] at ih'
      simpa using ih'

theorem Smark_cons_succ (b : Bool) (w : List Bool) (m : ℕ) : Smark (b :: w) (m + 1) = tcell b :: Smark w m := by
  simp [Smark]

theorem Smark_zero (w : List Bool) : Smark w 0 = w.map scell := by simp [Smark]

/-- A word with a `1` over a clear bit: the scan stops in `XCF` after the failing character. -/
theorem word_fail (w : List Bool) :
    ∀ (e : Fin 67) (he : IsE e) (Qp : List Cell) (hQp : ∀ a ∈ Qp, IsProc a) (post : List Cell)
      (hpost : ∀ a ∈ post, IsS a) (xs : List Bool) (cur : Cell) (hc : IsCur cur) (k j : ℕ) (Zt : List Cell)
      (hsat : ¬ satFrom xs j w),
    ∃ m j' : ℕ, 1 ≤ m ∧
      Run mU (cfg e (Qp.reverse ++ [yB]) (w.map scell ++ post ++ yG :: (Xz xs cur k j ++ yG :: Zt)))
        (cfg qXCF (yG :: ((Qp ++ Smark w m ++ post).reverse ++ [yB])) (Xz xs cur k j' ++ yG :: Zt)) := by
  induction w with
  | nil => intro e he Qp hQp post hpost xs cur hc k j Zt hsat; exact absurd trivial hsat
  | cons b w' ih =>
    intro e he Qp hQp post hpost xs cur hc k j Zt hsat
    have hpost' : ∀ a ∈ w'.map scell ++ post, IsS a := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
        cases x <;> simp [scell, IsS]
      · exact hpost a ha
    by_cases hb : b = true ∧ xs[j]? ≠ some true
    · obtain ⟨rfl, hbad⟩ := hb
      obtain ⟨j', r⟩ := char_fail he Qp hQp (w'.map scell ++ post) hpost' xs cur hc k j Zt hbad
      refine ⟨1, j', le_refl _, ?_⟩
      have e1 : Qp ++ Smark (true :: w') 1 ++ post = Qp ++ tcell true :: (w'.map scell ++ post) := by
        simp [Smark]
      rw [e1]
      simpa [List.reverse_append, List.append_assoc] using r
    · have hok : b = false ∨ xs[j]? = some true := by
        cases b
        · exact Or.inl rfl
        · exact Or.inr (by by_contra h; exact hb ⟨rfl, h⟩)
      have hsat' : ¬ satFrom xs (j + 1) w' := fun h => hsat ⟨fun hb' => by subst hb'; exact (hok.resolve_left (by simp)), h⟩
      have r1 := char_ok he Qp hQp b (w'.map scell ++ post) hpost' xs cur hc k j Zt hok
      have hQ' : ∀ a ∈ Qp ++ [tcell b], IsProc a := by
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact hQp a ha
        · rw [List.mem_singleton] at ha; subst ha; cases b <;> simp [tcell, IsProc]
      have r2 := sweep_proc IsE_PF [] (Qp ++ [tcell b])
        ((w'.map scell ++ post) ++ yG :: (Xz xs cur k (j + 1) ++ yG :: Zt)) hQ'
      obtain ⟨m, j', hm, r3⟩ := ih qPF IsE_PF (Qp ++ [tcell b]) hQ' post hpost xs cur hc k (j + 1) Zt hsat'
      refine ⟨m + 1, j', by omega, ?_⟩
      refine Run.trans (by simpa using r1) (Run.trans (by simpa using r2) ?_)
      have e1 : Qp ++ Smark (b :: w') (m + 1) ++ post = (Qp ++ [tcell b]) ++ Smark w' m ++ post := by
        rw [Smark_cons_succ]; simp
      rw [e1]
      simpa using r3

/-- The processed cell of a token. -/
def tT : Tok → Cell
  | Tok.z => yt0
  | Tok.o => yt1
  | Tok.sc => yspd

/-- The string zone of a string whose characters are all processed. -/
def tproc (u : Str) : List Cell := u.map tT

theorem tproc_IsProc (u : Str) : ∀ a ∈ tproc u, IsProc a := by
  intro a ha
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 ha
  cases d <;> simp [tT, IsProc]

theorem enc_IsS (u : Str) : ∀ a ∈ enc u, IsS a := fun a ha => (enc_IsU u a ha).isS

theorem tproc_append (u v : Str) : tproc (u ++ v) = tproc u ++ tproc v := List.map_append

theorem enc_wordToks' (w : List Bool) : enc (wordToks w) = w.map scell := enc_wordToks w

theorem tproc_wordToks (w : List Bool) : tproc (wordToks w) = w.map tcell := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [wordToks, tproc, tT, tcell] at ih ⊢ <;> exact ih

theorem unm_tT (d : Tok) : unm (tT d) = encTok d := by cases d <;> decide

theorem tproc_unm (u : Str) : (tproc u).map unm = enc u := by
  unfold tproc enc
  rw [List.map_map]
  apply List.map_congr_left
  intro d _; exact unm_tT d

theorem tr_SO_S : ∀ a, IsS a → mU.transition qSO a = some (a, .right, qSO) := by decide
theorem tr_CLEAN3_S : ∀ a, IsS a → mU.transition qCLEAN3 a = some (unm a, .right, qCLEAN3) := by decide
theorem tr_CLEAN2_S : ∀ a, IsS a → mU.transition qCLEAN2 a = some (unm a, .right, qCLEAN2) := by decide
theorem tr_GOL3_nb : ∀ a, a ≠ yB → mU.transition qGOL3 a = some (a, .left, qGOL3) := by decide
theorem tr_GOL3_b : mU.transition qGOL3 yB = some (yB, .right, qCLEAN3) := by decide

/-- The terminator `;` of a word that was met in a scan state. -/
theorem term_sp {e : Fin 67} (he : IsE e) (Qp post Y : List Cell) (hpost : ∀ a ∈ post, IsS a) :
    Run mU (cfg e (Qp.reverse ++ [yB]) (ysp :: post ++ yG :: Y))
      (cfg qXCO (yG :: ((Qp ++ yspd :: post).reverse ++ [yB])) Y) := by
  have h1 : step mU (cfg e (Qp.reverse ++ [yB]) (ysp :: (post ++ yG :: Y))) =
      some (cfg qSO (yspd :: (Qp.reverse ++ [yB])) (post ++ yG :: Y)) := by
    rcases he with rfl | rfl
    · exact d_TESTA_sp _ _
    · exact d_PF_sp _ _
  refine Run.step (by simpa using h1) ?_
  have s := sweepR' (q := qSO) id IsS tr_SO_S post hpost (yspd :: (Qp.reverse ++ [yB])) (yG :: Y)
  simp only [List.map_id] at s
  refine Run.trans s (Run.step (d_SO_G _ _) ?_)
  simpa using Run.refl _

/-- The end of the string met in state `PF` (the end of the last word). -/
theorem term_G (Qp Y : List Cell) :
    Run mU (cfg qPF (Qp.reverse ++ [yB]) (yG :: Y)) (cfg qXCO (yG :: (Qp.reverse ++ [yB])) Y) :=
  Run.step (d_PF_G _ _) (Run.refl _)

/-- A column test that finds all rules satisfied: back to the start, clean the string. -/
theorem exit_closed (P : List Cell) (hP : ∀ a ∈ P, IsProc a) (Y : List Cell) :
    Run mU (cfg qTESTA (P.reverse ++ [yB]) (yG :: Y))
      (cfg qZX1 (yG :: ((P.map unm).reverse ++ [yB])) Y) := by
  obtain ⟨c, L', hcl⟩ : ∃ c L', (P.reverse ++ [yB]) = c :: L' := by
    cases h : P.reverse with
    | nil => exact ⟨yB, [], rfl⟩
    | cons c L' => exact ⟨c, L' ++ [yB], by simp⟩
  rw [hcl]
  refine Run.step (d_TESTA_G c L' Y) ?_
  have hP' : ∀ a ∈ P.reverse, a ≠ yB := fun a ha => IsS_ne (IsProc.isS (hP a (List.mem_reverse.1 ha)))
  have g := goBack tr_GOL3_nb tr_GOL3_b P.reverse hP' c L' (yG :: Y) hcl.symm
  refine Run.trans (by simpa using g) ?_
  have s := sweepR' (q := qCLEAN3) unm IsS tr_CLEAN3_S P (fun a ha => (hP a ha).isS) [yB] (yG :: Y)
  refine Run.trans s (Run.step (d_CLEAN3_G _ _) ?_)
  exact Run.refl _

/-- The clean-up after a rule failed in its conclusion. -/
theorem exit_open (Sf : List Cell) (hS : ∀ a ∈ Sf, IsS a) (Y : List Cell) :
    Run mU (cfg qCLEAN2 [yB] (Sf ++ yG :: Y)) (cfg qINCX (yG :: ((Sf.map unm).reverse ++ [yB])) Y) := by
  have s := sweepR' (q := qCLEAN2) unm IsS tr_CLEAN2_S Sf hS [yB] (yG :: Y)
  exact Run.trans s (Run.step (d_CLEAN2_G _ _) (Run.refl _))

/-- Mark a string cell as processed. -/
def tm (a : Cell) : Cell := if a = ys0 then yt0 else if a = ys1 then yt1 else a

/-- Cells that `SKM1` crosses. -/
def IsN (a : Cell) : Prop := a = yt0 ∨ a = yt1 ∨ a = yspd ∨ a = ys0 ∨ a = ys1

instance : DecidablePred IsN := fun a => by unfold IsN; infer_instance

/-- The two letters of a word. -/
def IsL (a : Cell) : Prop := a = ys0 ∨ a = ys1

instance : DecidablePred IsL := fun a => by unfold IsL; infer_instance

theorem tr_SKM1_N : ∀ a, IsN a → mU.transition qSKM1 a = some (tm a, .right, qSKM1) := by decide
theorem tr_SKM2_L : ∀ a, IsL a → mU.transition qSKM2 a = some (tm a, .right, qSKM2) := by decide
theorem tm_proc : ∀ a, IsProc a → tm a = a := by decide
theorem tm_N_proc : ∀ a, IsN a → IsProc (tm a) := by decide
theorem tm_scell (x : Bool) : tm (scell x) = tcell x := by cases x <;> decide
theorem tm_tcell (x : Bool) : tm (tcell x) = tcell x := by cases x <;> decide

theorem Smark_map_tm (w : List Bool) (m : ℕ) : (Smark w m).map tm = w.map tcell := by
  unfold Smark
  rw [List.map_append, List.map_map, List.map_map]
  have h1 : (tm ∘ tcell) = tcell := by funext x; exact tm_tcell x
  have h2 : (tm ∘ scell) = tcell := by funext x; exact tm_scell x
  rw [h1, h2, ← List.map_append, List.take_append_drop]

theorem Smark_IsN (w : List Bool) (m : ℕ) : ∀ a ∈ Smark w m, IsN a := by
  intro a ha
  unfold Smark at ha
  rcases List.mem_append.1 ha with ha | ha <;>
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    cases x <;> simp [tcell, scell, IsN]

theorem tproc_IsN (u : Str) : ∀ a ∈ tproc u, IsN a := by
  intro a ha
  have := tproc_IsProc u a ha
  rcases this with h | h | h <;> simp [IsN, h]

theorem map_tm_tproc (u : Str) : (tproc u).map tm = tproc u := by
  conv_rhs => rw [← List.map_id (tproc u)]
  apply List.map_congr_left
  intro a ha; exact tm_proc a (tproc_IsProc u a ha)

/-- Skip the rest of a word that already failed, then the terminator `;`. -/
theorem skm1_sp (P post : List Cell) (hP : ∀ a ∈ P, IsN a) (R : List Cell) :
    Run mU (cfg qSKM1 [yB] (P ++ ysp :: R))
      (cfg qSKA2 (yspd :: ((P.map tm).reverse ++ [yB])) R) := by
  have s := sweepR' (q := qSKM1) tm IsN tr_SKM1_N P hP [yB] (ysp :: R)
  exact Run.trans s (Run.step (d_SKM1_sp _ _) (Run.refl _))

/-- Same, but the string ends. -/
theorem skm1_G (P : List Cell) (hP : ∀ a ∈ P, IsN a) (hne : P ≠ []) (Y : List Cell) :
    Run mU (cfg qSKM1 [yB] (P ++ yG :: Y)) (cfg qTESTA ((P.map tm).reverse ++ [yB]) (yG :: Y)) := by
  have s := sweepR' (q := qSKM1) tm IsN tr_SKM1_N P hP [yB] (yG :: Y)
  refine Run.trans s ?_
  obtain ⟨c, L'', hcl⟩ : ∃ c L'', (P.map tm).reverse = c :: L'' := by
    cases h : (P.map tm).reverse with
    | nil => exfalso; simp at h; exact hne h
    | cons c L'' => exact ⟨c, L'', rfl⟩
  have hc : IsProc c := by
    have : c ∈ (P.map tm).reverse := by rw [hcl]; exact List.mem_cons_self
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 this)
    exact tm_N_proc x (hP x hx)
  rw [hcl]
  simp only [List.cons_append]
  refine Run.step (d_SKM1_G c (L'' ++ [yB]) Y) ?_
  refine Run.step (stepR' (tr_TESTA_proc c hc) _ _) ?_
  exact Run.refl _

/-- The conclusion word of a failed premise is skipped; it ends with `;`. -/
theorem ska2_sp (b : List Bool) (L0 R : List Cell) :
    Run mU (cfg qSKA2 L0 (b.map scell ++ ysp :: R)) (cfg qTESTA (yspd :: ((b.map tcell).reverse ++ L0)) R) := by
  cases b with
  | nil => exact Run.step (d_SKA2_sp _ _) (Run.refl _)
  | cons c b' =>
    have hs : step mU (cfg qSKA2 L0 (scell c :: (b'.map scell ++ ysp :: R))) =
        some (cfg qSKM2 (tcell c :: L0) (b'.map scell ++ ysp :: R)) := by
      cases c
      · exact d_SKA2_s0 _ _
      · exact d_SKA2_s1 _ _
    refine Run.step (by simpa using hs) ?_
    have s := sweepR' (q := qSKM2) tm IsL tr_SKM2_L (b'.map scell)
      (by intro a ha; obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha; cases x <;> simp [scell, IsL])
      (tcell c :: L0) (ysp :: R)
    refine Run.trans s (Run.step (d_SKM2_sp _ _) ?_)
    have e1 : (b'.map scell).map tm = b'.map tcell := by
      rw [List.map_map]; apply List.map_congr_left; intro x _; exact tm_scell x
    rw [e1]
    simpa using Run.refl _

/-- Same, the string ends after the word (the previous cell is the processed `;`). -/
theorem ska2_G (b : List Bool) (L1 R : List Cell) :
    Run mU (cfg qSKA2 (yspd :: L1) (b.map scell ++ yG :: R))
      (cfg qTESTA ((b.map tcell).reverse ++ yspd :: L1) (yG :: R)) := by
  cases b with
  | nil =>
    refine Run.step (d_SKA2_G yspd L1 R) ?_
    refine Run.step (d_TESTA_spd _ _) ?_
    simpa using Run.refl _
  | cons c b' =>
    have hs : step mU (cfg qSKA2 (yspd :: L1) (scell c :: (b'.map scell ++ yG :: R))) =
        some (cfg qSKM2 (tcell c :: yspd :: L1) (b'.map scell ++ yG :: R)) := by
      cases c
      · exact d_SKA2_s0 _ _
      · exact d_SKA2_s1 _ _
    refine Run.step (by simpa using hs) ?_
    have s := sweepR' (q := qSKM2) tm IsL tr_SKM2_L (b'.map scell)
      (by intro a ha; obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha; cases x <;> simp [scell, IsL])
      (tcell c :: yspd :: L1) (yG :: R)
    have e1 : (b'.map scell).map tm = b'.map tcell := by
      rw [List.map_map]; apply List.map_congr_left; intro x _; exact tm_scell x
    rw [e1] at s
    refine Run.trans s ?_
    obtain ⟨c', L'', hcl, hc⟩ : ∃ c' L'', ((b'.map tcell).reverse ++ tcell c :: yspd :: L1) = c' :: L'' ∧ IsProc c' := by
      cases h : (b'.map tcell).reverse with
      | nil => exact ⟨tcell c, _, rfl, by cases c <;> simp [tcell, IsProc]⟩
      | cons c' L'' =>
        refine ⟨c', _, rfl, ?_⟩
        have : c' ∈ (b'.map tcell).reverse := by rw [h]; exact List.mem_cons_self
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 this)
        cases x <;> simp [tcell, IsProc]
    rw [hcl]
    refine Run.step (d_SKM2_G c' L'' R) ?_
    refine Run.step (stepR' (tr_TESTA_proc c' hc) _ _) ?_
    have : (b'.map tcell).reverse ++ tcell c :: yspd :: L1 = ((c :: b').map tcell).reverse ++ yspd :: L1 := by simp
    rw [← hcl, this]
    exact Run.refl _

end ConjectureMachines.UC
