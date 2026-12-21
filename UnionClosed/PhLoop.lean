/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhRule

/-!
# Phase lemmas: the end of a word, and a failing word
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

theorem IsProc_append {P Q : List Cell} (hP : ∀ a ∈ P, IsProc a) (hQ : ∀ a ∈ Q, IsProc a) :
    ∀ a ∈ P ++ Q, IsProc a := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact hP a ha
  · exact hQ a ha

theorem IsProc_spd : IsProc yspd := Or.inr (Or.inr rfl)

theorem nb_of_IsProc (Qp : List Cell) (hQp : ∀ a ∈ Qp, IsProc a) : ∀ a ∈ Qp.reverse, a ≠ yB :=
  fun a ha => IsS_ne (hQp a (List.mem_reverse.1 ha)).isS

/-- The end of a premise, met at `;`. The state changes to `PF`, the cursor to the conclusion role. -/
theorem prem_end_sc {e : Fin 67} (he : IsE e) (Qp : List Cell) (hQp : ∀ a ∈ Qp, IsProc a) (post : List Cell)
    (hpost : ∀ a ∈ post, IsS a) (xs : List Bool) (k j : ℕ) (Zt : List Cell) :
    Run mU (cfg e (Qp.reverse ++ [yB]) (ysp :: post ++ yG :: (Xz xs ycA k j ++ yG :: Zt)))
      (cfg qPF ((Qp ++ [yspd]).reverse ++ [yB]) (post ++ yG :: (Xz xs ycB k 0 ++ yG :: Zt))) := by
  refine Run.trans (term_sp he Qp post _ hpost) ?_
  have hnb : ∀ a ∈ (Qp ++ yspd :: post).reverse, a ≠ yB := by
    intro a ha
    rcases List.mem_append.1 (List.mem_reverse.1 ha) with ha | ha
    · exact IsS_ne (hQp a ha).isS
    · rcases List.mem_cons.1 ha with rfl | ha
      · decide
      · exact IsS_ne (hpost a ha)
  have x := xco_A xs j k (Qp ++ yspd :: post).reverse hnb Zt
  refine Run.trans x ?_
  have hP : ∀ a ∈ Qp ++ [yspd], IsProc a := IsProc_append hQp (by simp [IsProc_spd])
  have s := sweep_proc IsE_PF [] (Qp ++ [yspd]) (post ++ yG :: (Xz xs ycB k 0 ++ yG :: Zt)) hP
  simp only [List.reverse_reverse, List.append_assoc, List.singleton_append, List.cons_append] at x s ⊢
  simpa using s

/-- The end of a conclusion, met at `;`: the next rule starts. -/
theorem concl_end_sc {e : Fin 67} (he : IsE e) (Qp : List Cell) (hQp : ∀ a ∈ Qp, IsProc a) (post : List Cell)
    (hpost : ∀ a ∈ post, IsS a) (xs : List Bool) (k j : ℕ) (Zt : List Cell) :
    Run mU (cfg e (Qp.reverse ++ [yB]) (ysp :: post ++ yG :: (Xz xs ycB k j ++ yG :: Zt)))
      (cfg qTESTA ((Qp ++ [yspd]).reverse ++ [yB]) (post ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt))) := by
  refine Run.trans (term_sp he Qp post _ hpost) ?_
  have hnb : ∀ a ∈ (Qp ++ yspd :: post).reverse, a ≠ yB := by
    intro a ha
    rcases List.mem_append.1 (List.mem_reverse.1 ha) with ha | ha
    · exact IsS_ne (hQp a ha).isS
    · rcases List.mem_cons.1 ha with rfl | ha
      · decide
      · exact IsS_ne (hpost a ha)
  have x := xco_B xs j k (Qp ++ yspd :: post).reverse hnb Zt
  refine Run.trans x ?_
  have hP : ∀ a ∈ Qp ++ [yspd], IsProc a := IsProc_append hQp (by simp [IsProc_spd])
  have s := sweep_proc (e := qTESTA) (Or.inl rfl) [] (Qp ++ [yspd]) (post ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt)) hP
  simp only [List.reverse_reverse, List.append_assoc, List.singleton_append, List.cons_append] at x s ⊢
  simpa using s

/-- The premise reaches the end of the string: the conclusion is empty and the role changes. -/
theorem prem_end_G (Qp : List Cell) (hQp : ∀ a ∈ Qp, IsProc a) (xs : List Bool) (k j : ℕ) (Zt : List Cell) :
    Run mU (cfg qPF (Qp.reverse ++ [yB]) (yG :: (Xz xs ycA k j ++ yG :: Zt)))
      (cfg qPF (Qp.reverse ++ [yB]) (yG :: (Xz xs ycB k 0 ++ yG :: Zt))) := by
  refine Run.trans (term_G Qp _) ?_
  have x := xco_A xs j k Qp.reverse (nb_of_IsProc Qp hQp) Zt
  refine Run.trans x ?_
  have s := sweep_proc IsE_PF [] Qp (yG :: (Xz xs ycB k 0 ++ yG :: Zt)) hQp
  simp only [List.reverse_reverse, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at x s ⊢
  simpa using s

/-- The conclusion reaches the end of the string: the next rule start is the end. -/
theorem concl_end_G (Qp : List Cell) (hQp : ∀ a ∈ Qp, IsProc a) (xs : List Bool) (k j : ℕ) (Zt : List Cell) :
    Run mU (cfg qPF (Qp.reverse ++ [yB]) (yG :: (Xz xs ycB k j ++ yG :: Zt)))
      (cfg qTESTA (Qp.reverse ++ [yB]) (yG :: (Xz xs ycA k 0 ++ yG :: Zt))) := by
  refine Run.trans (term_G Qp _) ?_
  have x := xco_B xs j k Qp.reverse (nb_of_IsProc Qp hQp) Zt
  refine Run.trans x ?_
  have s := sweep_proc (e := qTESTA) (Or.inl rfl) [] Qp (yG :: (Xz xs ycA k 0 ++ yG :: Zt)) hQp
  simp only [List.reverse_reverse, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at x s ⊢
  simpa using s

theorem Smark_map_unm (w : List Bool) (m : ℕ) : (Smark w m).map unm = w.map scell := by
  unfold Smark
  rw [List.map_append, List.map_map, List.map_map]
  have h1 : (unm ∘ tcell) = scell := by funext x; exact unm_tcell x
  have h2 : (unm ∘ scell) = scell := by funext x; cases x <;> decide
  rw [h1, h2, ← List.map_append, List.take_append_drop]

theorem Smark_IsS (w : List Bool) (m : ℕ) : ∀ a ∈ Smark w m, IsS a := by
  intro a ha
  have := Smark_IsN w m a ha
  rcases this with h | h | h | h | h <;> simp [IsS, h]

theorem Smark_length (w : List Bool) (m : ℕ) : (Smark w m).length = w.length := by
  simp [Smark]
  omega

/-- A premise that fails: the rest of the rule is skipped (state `SKM1`, whole string processed up to `P`). -/
theorem failA_skm1 {e : Fin 67} (he : IsE e) (a : List Bool) (Qp : List Cell) (hQp : ∀ x ∈ Qp, IsProc x)
    (post : List Cell) (hpost : ∀ x ∈ post, IsS x) (xs : List Bool) (k : ℕ) (Zt : List Cell)
    (hsat : ¬ satFrom xs 0 a) :
    ∃ P : List Cell, (∀ x ∈ P, IsN x) ∧ P.map tm = Qp ++ a.map tcell ∧ P ≠ [] ∧
      Run mU (cfg e (Qp.reverse ++ [yB]) (a.map scell ++ post ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt)))
        (cfg qSKM1 [yB] (P ++ post ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt))) := by
  obtain ⟨m, j', hm, r⟩ := word_fail a e he Qp hQp post hpost xs ycA (Or.inl rfl) k 0 Zt hsat
  have hnb : ∀ x ∈ Qp ++ Smark a m ++ post, x ≠ yB := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact IsS_ne (hQp x hx).isS
      · exact IsS_ne (Smark_IsS a m x hx)
    · exact IsS_ne (hpost x hx)
  have hnb' : ∀ x ∈ (Qp ++ Smark a m ++ post).reverse, x ≠ yB := fun x hx => hnb x (List.mem_reverse.1 hx)
  have x := xcf_A xs j' k _ hnb' Zt
  refine ⟨Qp ++ Smark a m, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · have := hQp y hy
      rcases this with h | h | h <;> simp [IsN, h]
    · exact Smark_IsN a m y hy
  · rw [List.map_append, Smark_map_tm]
    congr 1
    conv_rhs => rw [← List.map_id Qp]
    apply List.map_congr_left
    intro y hy; exact tm_proc y (hQp y hy)
  · intro h
    have := congrArg List.length h
    have ha : a ≠ [] := fun h' => hsat (by subst h'; trivial)
    simp only [List.length_append, List.length_nil, Smark_length] at this
    have := List.length_pos_iff.2 ha
    omega
  · refine Run.trans r (by simpa using x)

/-- A conclusion that fails: the rule is not closed; clean up and go to the increment of `X`. -/
theorem failB_open (b : List Bool) (Qp : List Cell) (hQp : ∀ x ∈ Qp, IsProc x)
    (post : List Cell) (hpost : ∀ x ∈ post, IsS x) (xs : List Bool) (k : ℕ) (Zt : List Cell)
    (hsat : ¬ satFrom xs 0 b) :
    Run mU (cfg qPF (Qp.reverse ++ [yB]) (b.map scell ++ post ++ yG :: (Xz xs ycB k 0 ++ yG :: Zt)))
      (cfg qINCX (yG :: ((Qp.map unm ++ b.map scell ++ post.map unm).reverse ++ [yB]))
        (Xz xs ycA k 0 ++ yG :: Zt)) := by
  obtain ⟨m, j', hm, r⟩ := word_fail b qPF IsE_PF Qp hQp post hpost xs ycB (Or.inr rfl) k 0 Zt hsat
  have hS : ∀ x ∈ Qp ++ Smark b m ++ post, IsS x := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact (hQp x hx).isS
      · exact Smark_IsS b m x hx
    · exact hpost x hx
  have hnb' : ∀ x ∈ (Qp ++ Smark b m ++ post).reverse, x ≠ yB := fun x hx => IsS_ne (hS x (List.mem_reverse.1 hx))
  have x := xcf_B xs j' k _ hnb' Zt
  refine Run.trans r (Run.trans (by simpa using x) ?_)
  have ex := exit_open (Qp ++ Smark b m ++ post) hS (Xz xs ycA k 0 ++ yG :: Zt)
  have e1 : (Qp ++ Smark b m ++ post).map unm = Qp.map unm ++ b.map scell ++ post.map unm := by
    rw [List.map_append, List.map_append, Smark_map_unm]
  rw [e1] at ex
  simpa using ex

theorem proc_map_tcell (b : List Bool) : ∀ a ∈ b.map tcell, IsProc a := by
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
  cases x <;> simp [tcell, IsProc]

/-- A premise that is satisfied and ends at `;`: the conclusion is next. -/
theorem prem_done_sc (a : List Bool) (Qp : List Cell) (hQp : ∀ x ∈ Qp, IsProc x)
    (post : List Cell) (hpost : ∀ x ∈ post, IsS x) (xs : List Bool) (k : ℕ) (Zt : List Cell)
    (hsat : satFrom xs 0 a) :
    Run mU (cfg qTESTA (Qp.reverse ++ [yB]) (a.map scell ++ ysp :: post ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt)))
      (cfg qPF ((Qp ++ a.map tcell ++ [yspd]).reverse ++ [yB]) (post ++ yG :: (Xz xs ycB k 0 ++ yG :: Zt))) := by
  cases a with
  | nil => simpa using prem_end_sc (Or.inl rfl) Qp hQp post hpost xs k 0 Zt
  | cons c a' =>
    have hp : ∀ x ∈ ysp :: post, IsS x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [IsS]
      · exact hpost x hx
    have w := word_ok (c :: a') (by simp) qTESTA (Or.inl rfl) Qp hQp (ysp :: post) hp xs ycA (Or.inl rfl) k 0 Zt hsat
    refine Run.trans (by simpa using w) ?_
    have hP := IsProc_append hQp (proc_map_tcell (c :: a'))
    have s := sweep_proc IsE_PF [] (Qp ++ (c :: a').map tcell)
      (ysp :: post ++ yG :: (Xz xs ycA k (0 + (c :: a').length) ++ yG :: Zt)) hP
    refine Run.trans (by simpa using s) ?_
    have := prem_end_sc IsE_PF (Qp ++ (c :: a').map tcell) hP post hpost xs k (0 + (c :: a').length) Zt
    simpa using this

/-- A premise that is satisfied and ends with the string. -/
theorem prem_done_G (a : List Bool) (ha : a ≠ []) (Qp : List Cell) (hQp : ∀ x ∈ Qp, IsProc x)
    (xs : List Bool) (k : ℕ) (Zt : List Cell) (hsat : satFrom xs 0 a) :
    Run mU (cfg qTESTA (Qp.reverse ++ [yB]) (a.map scell ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt)))
      (cfg qPF ((Qp ++ a.map tcell).reverse ++ [yB]) (yG :: (Xz xs ycB k 0 ++ yG :: Zt))) := by
  cases a with
  | nil => exact absurd rfl ha
  | cons c a' =>
    have w := word_ok (c :: a') (by simp) qTESTA (Or.inl rfl) Qp hQp [] (by simp) xs ycA (Or.inl rfl) k 0 Zt hsat
    refine Run.trans (by simpa using w) ?_
    have hP := IsProc_append hQp (proc_map_tcell (c :: a'))
    have s := sweep_proc IsE_PF [] (Qp ++ (c :: a').map tcell)
      (yG :: (Xz xs ycA k (0 + (c :: a').length) ++ yG :: Zt)) hP
    refine Run.trans (by simpa using s) ?_
    have := prem_end_G (Qp ++ (c :: a').map tcell) hP xs k (0 + (c :: a').length) Zt
    simpa using this

/-- A conclusion that is satisfied and ends at `;`: the next rule starts. -/
theorem concl_done_sc (b : List Bool) (Qp : List Cell) (hQp : ∀ x ∈ Qp, IsProc x)
    (post : List Cell) (hpost : ∀ x ∈ post, IsS x) (xs : List Bool) (k : ℕ) (Zt : List Cell)
    (hsat : satFrom xs 0 b) :
    Run mU (cfg qPF (Qp.reverse ++ [yB]) (b.map scell ++ ysp :: post ++ yG :: (Xz xs ycB k 0 ++ yG :: Zt)))
      (cfg qTESTA ((Qp ++ b.map tcell ++ [yspd]).reverse ++ [yB]) (post ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt))) := by
  cases b with
  | nil => simpa using concl_end_sc IsE_PF Qp hQp post hpost xs k 0 Zt
  | cons c b' =>
    have hp : ∀ x ∈ ysp :: post, IsS x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [IsS]
      · exact hpost x hx
    have w := word_ok (c :: b') (by simp) qPF IsE_PF Qp hQp (ysp :: post) hp xs ycB (Or.inr rfl) k 0 Zt hsat
    refine Run.trans (by simpa using w) ?_
    have hP := IsProc_append hQp (proc_map_tcell (c :: b'))
    have s := sweep_proc IsE_PF [] (Qp ++ (c :: b').map tcell)
      (ysp :: post ++ yG :: (Xz xs ycB k (0 + (c :: b').length) ++ yG :: Zt)) hP
    refine Run.trans (by simpa using s) ?_
    have := concl_end_sc IsE_PF (Qp ++ (c :: b').map tcell) hP post hpost xs k (0 + (c :: b').length) Zt
    simpa using this

/-- A conclusion that is satisfied and ends with the string. -/
theorem concl_done_G (b : List Bool) (Qp : List Cell) (hQp : ∀ x ∈ Qp, IsProc x)
    (xs : List Bool) (k : ℕ) (Zt : List Cell) (hsat : satFrom xs 0 b) :
    Run mU (cfg qPF (Qp.reverse ++ [yB]) (b.map scell ++ yG :: (Xz xs ycB k 0 ++ yG :: Zt)))
      (cfg qTESTA ((Qp ++ b.map tcell).reverse ++ [yB]) (yG :: (Xz xs ycA k 0 ++ yG :: Zt))) := by
  cases b with
  | nil => simpa using concl_end_G Qp hQp xs k 0 Zt
  | cons c b' =>
    have w := word_ok (c :: b') (by simp) qPF IsE_PF Qp hQp [] (by simp) xs ycB (Or.inr rfl) k 0 Zt hsat
    refine Run.trans (by simpa using w) ?_
    have hP := IsProc_append hQp (proc_map_tcell (c :: b'))
    have s := sweep_proc IsE_PF [] (Qp ++ (c :: b').map tcell)
      (yG :: (Xz xs ycB k (0 + (c :: b').length) ++ yG :: Zt)) hP
    refine Run.trans (by simpa using s) ?_
    have := concl_end_G (Qp ++ (c :: b').map tcell) hP xs k (0 + (c :: b').length) Zt
    simpa using this

end ConjectureMachines.UC
