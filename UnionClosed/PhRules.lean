/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhLoop

/-!
# Phase lemmas: all the rules against one value of `X`
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

/-- All rules of the word list hold for `xs`. -/
def holds (xs : List Bool) : List (List Bool) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (satFrom xs 0 a → satFrom xs 0 b) ∧ holds xs rest

def holdsT (xs : List Bool) (t : Str) : Prop := holds xs (words t)

theorem holdsT_nil (xs : List Bool) : holdsT xs [] := by
  simp [holdsT, words, splitWords, holds]

theorem words_sc (a : List Bool) (t : Str) : words (wordToks a ++ Tok.sc :: t) = a :: words t := by
  simp [words, split_wordToks]

theorem words_one (b : List Bool) : words (wordToks b) = [b] := by
  simp [words, split_wordToks']

theorem holdsT_one (xs : List Bool) (a : List Bool) : holdsT xs (wordToks a) := by
  simp [holdsT, words_one, holds]

theorem holdsT_two (xs : List Bool) (a b : List Bool) :
    holdsT xs (wordToks a ++ Tok.sc :: wordToks b) ↔ (satFrom xs 0 a → satFrom xs 0 b) := by
  simp [holdsT, words_sc, words_one, holds]

theorem holdsT_cont (xs : List Bool) (a b : List Bool) (t2 : Str) :
    holdsT xs (wordToks a ++ Tok.sc :: (wordToks b ++ Tok.sc :: t2)) ↔
      (satFrom xs 0 a → satFrom xs 0 b) ∧ holdsT xs t2 := by
  simp [holdsT, words_sc, holds]

theorem enc_sc (a : List Bool) (t : Str) : enc (wordToks a ++ Tok.sc :: t) = a.map scell ++ ysp :: enc t := by
  rw [enc_append, enc_wordToks]
  rfl

theorem tproc_sc (a : List Bool) (t : Str) :
    tproc (wordToks a ++ Tok.sc :: t) = a.map tcell ++ yspd :: tproc t := by
  rw [tproc_append, tproc_wordToks]
  rfl

theorem unm_tcells (a : List Bool) : (a.map tcell).map unm = a.map scell := by
  rw [List.map_map]; apply List.map_congr_left; intro x _; exact unm_tcell x

theorem unm_enc (u : Str) : (enc u).map unm = enc u := by
  conv_rhs => rw [← List.map_id (enc u)]
  apply List.map_congr_left
  intro x hx; exact unm_U (enc_IsU u x hx)

theorem wordToks_length (w : List Bool) : (wordToks w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [wordToks, ih]

/-- The test of the rules of `t` (after the processed `u`) from the first unprocessed cell, ending in `q`. -/
def RunRule (xs : List Bool) (k : ℕ) (Zt : List Cell) (u t : Str) (q : Fin 67) : Prop :=
  Run mU (cfg qTESTA ((tproc u).reverse ++ [yB]) (enc t ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt)))
    (cfg q (yG :: ((enc (u ++ t)).reverse ++ [yB])) (Xz xs ycA k 0 ++ yG :: Zt))

theorem rule_nil (xs : List Bool) (k : ℕ) (Zt : List Cell) (u : Str) : RunRule xs k Zt u [] qZX1 := by
  unfold RunRule
  have := exit_closed (tproc u) (tproc_IsProc u) (Xz xs ycA k 0 ++ yG :: Zt)
  rw [tproc_unm] at this
  simpa using this

theorem rule_loop (xs : List Bool) (k : ℕ) (Zt : List Cell) :
    ∀ (n : ℕ) (t : Str), t.length ≤ n → ∀ u : Str,
      (holdsT xs t → RunRule xs k Zt u t qZX1) ∧ (¬ holdsT xs t → RunRule xs k Zt u t qINCX) := by
  intro n
  induction n with
  | zero =>
    intro t ht u
    have : t = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨fun _ => rule_nil xs k Zt u, fun h => absurd (holdsT_nil xs) h⟩
  | succ n ih =>
    intro t ht u
    by_cases t0 : t = []
    · subst t0
      exact ⟨fun _ => rule_nil xs k Zt u, fun h => absurd (holdsT_nil xs) h⟩
    obtain ⟨tl, htl, htl2⟩ := str_decomp t
    obtain ⟨a, tl, rfl, htl2⟩ : ∃ a tl, t = wordToks a ++ tl ∧ (tl = [] ∨ ∃ t1, tl = Tok.sc :: t1) :=
      ⟨_, tl, htl, htl2⟩
    rcases htl2 with rfl | ⟨t1, rfl⟩
    · -- a single word
      simp only [List.append_nil] at t0 ⊢
      have ha : a ≠ [] := by rintro rfl; exact t0 rfl
      refine ⟨fun _ => ?_, fun h => absurd (holdsT_one xs a) h⟩
      unfold RunRule
      rw [enc_wordToks]
      have hP := IsProc_append (tproc_IsProc u) (proc_map_tcell a)
      have r3 := exit_closed (tproc u ++ a.map tcell) hP (Xz xs ycA k 0 ++ yG :: Zt)
      rw [List.map_append, tproc_unm, unm_tcells] at r3
      have efin : enc (u ++ wordToks a) = enc u ++ a.map scell := by rw [enc_append, enc_wordToks]
      rw [efin]
      by_cases hs : satFrom xs 0 a
      · have r1 := prem_done_G a ha (tproc u) (tproc_IsProc u) xs k Zt hs
        have r2 := concl_done_G [] (tproc u ++ a.map tcell) hP xs k Zt trivial
        exact Run.trans r1 (Run.trans (by simpa using r2) (by simpa using r3))
      · obtain ⟨P, hN, hPm, hne, r1⟩ := failA_skm1 (Or.inl rfl) a (tproc u) (tproc_IsProc u) [] (by simp) xs k Zt hs
        have r2 := skm1_G P hN hne (Xz xs ycA k 0 ++ yG :: Zt)
        rw [hPm] at r2
        exact Run.trans (by simpa using r1) (Run.trans r2 (by simpa using r3))
    · obtain ⟨tl2, hb, hb2⟩ := str_decomp t1
      obtain ⟨b, tl2, rfl, hb2⟩ : ∃ b tl2, t1 = wordToks b ++ tl2 ∧ (tl2 = [] ∨ ∃ t2, tl2 = Tok.sc :: t2) :=
        ⟨_, tl2, hb, hb2⟩
      rcases hb2 with rfl | ⟨t2, rfl⟩
      · -- two words, the string ends after the conclusion
        simp only [List.append_nil] at t0 ⊢
        unfold RunRule
        rw [enc_sc, enc_wordToks]
        have efin : enc (u ++ (wordToks a ++ Tok.sc :: wordToks b)) = enc u ++ (a.map scell ++ ysp :: b.map scell) := by
          rw [enc_append, enc_sc, enc_wordToks]
        rw [efin]
        have hbS : ∀ x ∈ b.map scell, IsS x := by
          intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; cases y <;> simp [scell, IsS]
        have hspd : unm yspd = ysp := by decide
        have hQ1 := IsProc_append (tproc_IsProc u) (proc_map_tcell a)
        have hQ' : ∀ x ∈ tproc u ++ a.map tcell ++ [yspd], IsProc x := IsProc_append hQ1 (by simp [IsProc_spd])
        have hQ'' := IsProc_append hQ' (proc_map_tcell b)
        have hH := holdsT_two xs a b
        by_cases hsa : satFrom xs 0 a
        · have r1 := prem_done_sc a (tproc u) (tproc_IsProc u) (b.map scell) hbS xs k Zt hsa
          by_cases hsb : satFrom xs 0 b
          · have r2 := concl_done_G b (tproc u ++ a.map tcell ++ [yspd]) hQ' xs k Zt hsb
            have r3 := exit_closed ((tproc u ++ a.map tcell ++ [yspd]) ++ b.map tcell) hQ'' (Xz xs ycA k 0 ++ yG :: Zt)
            have e3 : ((tproc u ++ a.map tcell ++ [yspd]) ++ b.map tcell).map unm = enc u ++ (a.map scell ++ ysp :: b.map scell) := by
              simp only [List.map_append, tproc_unm, unm_tcells, List.map_cons, List.map_nil, hspd, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.append_nil]
            rw [e3] at r3
            exact ⟨fun _ => Run.trans (by simpa using r1) (Run.trans r2 r3),
              fun h => absurd (hH.2 (fun _ => hsb)) h⟩
          · have r2 := failB_open b (tproc u ++ a.map tcell ++ [yspd]) hQ' [] (by simp) xs k Zt hsb
            have e3 : (tproc u ++ a.map tcell ++ [yspd]).map unm ++ b.map scell ++ ([] : List Cell).map unm =
                enc u ++ (a.map scell ++ ysp :: b.map scell) := by
              simp only [List.map_append, tproc_unm, unm_tcells, List.map_cons, List.map_nil, hspd, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.append_nil]
            rw [e3] at r2
            exact ⟨fun h => absurd (hH.1 h hsa) hsb,
              fun _ => Run.trans (by simpa using r1) (by simpa using r2)⟩
        · obtain ⟨P, hN, hPm, hne, r1⟩ := failA_skm1 (Or.inl rfl) a (tproc u) (tproc_IsProc u)
            (ysp :: b.map scell) (by
              intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · simp [IsS]
              · exact hbS x hx) xs k Zt hsa
          have r2 := skm1_sp P [] hN (b.map scell ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt))
          have r3 := ska2_G b ((P.map tm).reverse ++ [yB]) (Xz xs ycA k 0 ++ yG :: Zt)
          rw [hPm] at r3
          have hQ3 : ∀ x ∈ (tproc u ++ a.map tcell) ++ yspd :: b.map tcell, IsProc x :=
            IsProc_append hQ1 (fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx
              · exact IsProc_spd
              · exact proc_map_tcell b x hx)
          have r4 := exit_closed ((tproc u ++ a.map tcell) ++ yspd :: b.map tcell) hQ3 (Xz xs ycA k 0 ++ yG :: Zt)
          have e4 : ((tproc u ++ a.map tcell) ++ yspd :: b.map tcell).map unm = enc u ++ (a.map scell ++ ysp :: b.map scell) := by
            simp only [List.map_append, tproc_unm, unm_tcells, List.map_cons, List.map_nil, hspd, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.append_nil]
          rw [e4] at r4
          rw [hPm] at r2
          exact ⟨fun _ => Run.trans (by simpa using r1) (Run.trans (by simpa using r2)
              (Run.trans (by simpa using r3) (by simpa using r4))),
            fun h => absurd (hH.2 (fun h' => absurd h' hsa)) h⟩
      · -- the general case: two words, then more rules
        have ht2 : t2.length ≤ n := by
          have := ht
          simp only [List.length_append, List.length_cons, wordToks_length] at this
          omega
        have hH := holdsT_cont xs a b t2
        have hspd : unm yspd = ysp := by decide
        have hbS : ∀ x ∈ b.map scell, IsS x := by
          intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; cases y <;> simp [scell, IsS]
        have hQ1 := IsProc_append (tproc_IsProc u) (proc_map_tcell a)
        have hQ' : ∀ x ∈ tproc u ++ a.map tcell ++ [yspd], IsProc x := IsProc_append hQ1 (by simp [IsProc_spd])
        have hpost : ∀ x ∈ b.map scell ++ ysp :: enc t2, IsS x := by
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hbS x hx
          · rcases List.mem_cons.1 hx with rfl | hx
            · simp [IsS]
            · exact enc_IsS t2 x hx
        have hspost : ∀ x ∈ enc t2, IsS x := enc_IsS t2
        have hspost' : ∀ x ∈ ysp :: enc t2, IsS x := by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · simp [IsS]
          · exact enc_IsS t2 x hx
        have eE : enc (wordToks a ++ Tok.sc :: (wordToks b ++ Tok.sc :: t2)) =
            a.map scell ++ ysp :: (b.map scell ++ ysp :: enc t2) := by rw [enc_sc, enc_sc]
        have efin : enc (u ++ (wordToks a ++ Tok.sc :: (wordToks b ++ Tok.sc :: t2))) =
            enc u ++ (a.map scell ++ ysp :: (b.map scell ++ ysp :: enc t2)) := by rw [enc_append, eE]
        have eu' : (u ++ (wordToks a ++ Tok.sc :: (wordToks b ++ [Tok.sc]))) ++ t2 =
            u ++ (wordToks a ++ Tok.sc :: (wordToks b ++ Tok.sc :: t2)) := by simp
        have tu' : tproc (u ++ (wordToks a ++ Tok.sc :: (wordToks b ++ [Tok.sc]))) =
            tproc u ++ a.map tcell ++ yspd :: (b.map tcell ++ [yspd]) := by
          rw [tproc_append, tproc_sc, tproc_append, tproc_wordToks]
          simp [tproc, tT]
        obtain ⟨ihc, iho⟩ := ih t2 ht2 (u ++ (wordToks a ++ Tok.sc :: (wordToks b ++ [Tok.sc])))
        unfold RunRule at ihc iho ⊢
        rw [eu', tu', efin] at ihc iho
        rw [eE, efin]
        by_cases hsa : satFrom xs 0 a
        · have r1 := prem_done_sc a (tproc u) (tproc_IsProc u) (b.map scell ++ ysp :: enc t2) hpost xs k Zt hsa
          by_cases hsb : satFrom xs 0 b
          · have r2 := concl_done_sc b (tproc u ++ a.map tcell ++ [yspd]) hQ' (enc t2) hspost xs k Zt hsb
            have hE2 : tproc u ++ a.map tcell ++ yspd :: (b.map tcell ++ [yspd]) =
                tproc u ++ a.map tcell ++ [yspd] ++ b.map tcell ++ [yspd] := by simp
            rw [hE2] at ihc iho
            have r12 := Run.trans (by simpa using r1) (by simpa using r2)
            by_cases ht2h : holdsT xs t2
            · exact ⟨fun _ => Run.trans (by simpa using r12) (by simpa using ihc ht2h),
                fun h => absurd (hH.2 ⟨fun _ => hsb, ht2h⟩) h⟩
            · exact ⟨fun h => absurd (hH.1 h).2 ht2h,
                fun _ => Run.trans (by simpa using r12) (by simpa using iho ht2h)⟩
          · have r2 := failB_open b (tproc u ++ a.map tcell ++ [yspd]) hQ' (ysp :: enc t2) hspost' xs k Zt hsb
            have e3 : (tproc u ++ a.map tcell ++ [yspd]).map unm ++ b.map scell ++ (ysp :: enc t2).map unm =
                enc u ++ (a.map scell ++ ysp :: (b.map scell ++ ysp :: enc t2)) := by
              simp only [List.map_append, tproc_unm, unm_tcells, List.map_cons, List.map_nil, hspd, unm_enc,
                List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.append_nil]
              have : unm ysp = ysp := by decide
              rw [this]
            rw [e3] at r2
            exact ⟨fun h => absurd (hH.1 h).1 (fun h' => hsb (h' hsa)),
              fun _ => Run.trans (by simpa using r1) (by simpa using r2)⟩
        · obtain ⟨P, hN, hPm, hne, r1⟩ := failA_skm1 (Or.inl rfl) a (tproc u) (tproc_IsProc u)
            (ysp :: (b.map scell ++ ysp :: enc t2)) (by
              intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · simp [IsS]
              · exact hpost x hx) xs k Zt hsa
          have r2 := skm1_sp P [] hN ((b.map scell ++ ysp :: enc t2) ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt))
          rw [hPm] at r2
          have r3 := ska2_sp b (yspd :: ((tproc u ++ a.map tcell).reverse ++ [yB]))
            (enc t2 ++ yG :: (Xz xs ycA k 0 ++ yG :: Zt))
          have hl : yspd :: ((b.map tcell).reverse ++ yspd :: ((tproc u ++ a.map tcell).reverse ++ [yB])) =
              (tproc u ++ a.map tcell ++ yspd :: (b.map tcell ++ [yspd])).reverse ++ [yB] := by
            simp [List.reverse_append]
          rw [hl] at r3
          have r12 := Run.trans (by simpa using r1) (Run.trans (by simpa using r2) (by simpa using r3))
          by_cases ht2h : holdsT xs t2
          · exact ⟨fun _ => Run.trans (by simpa using r12) (by simpa using ihc ht2h),
              fun h => absurd (hH.2 ⟨fun h' => absurd h' hsa, ht2h⟩) h⟩
          · exact ⟨fun h => absurd (hH.1 h).2 ht2h,
              fun _ => Run.trans (by simpa using r12) (by simpa using iho ht2h)⟩


end ConjectureMachines.UC
