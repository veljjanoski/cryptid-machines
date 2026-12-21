/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhSem

/-!
# One string: the columns, and the pass / reject decision
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

noncomputable section

theorem pass_col_iff (s : Str) (W k : ℕ) (hk : k < W) :
    (2 + (ztoks s W k 0 (2 ^ W)).count yzn ≤ (ztoks s W k 0 (2 ^ W)).count yzp) ↔
      2 ≤ Zsum (strRules s) W k := by
  have := col_count s W k hk
  constructor <;> intro h <;> omega

/-- All columns from `k` on. -/
theorem cols_run (s : Str) (W : ℕ) : ∀ (d k : ℕ), k + (d + 1) = W →
    ((∀ k', k ≤ k' → k' < W → 2 ≤ Zsum (strRules s) W k') →
      ∃ L' R', Run mU (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W 0) ycA k 0 ++ [yG]))) (cfg qHALT L' R')) ∧
    ((∃ k', k ≤ k' ∧ k' < W ∧ ¬ 2 ≤ Zsum (strRules s) W k') →
      Run mU (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W 0) ycA k 0 ++ [yG])))
        (cfg qINC [yB] (enc s ++ [yG]))) := by
  intro d
  induction d with
  | zero =>
    intro k hkW
    have hk : k < W := by omega
    have ct := col_total s W k hk
    simp only at ct
    refine ⟨fun hall => ?_, fun ⟨k', h1, h2, h3⟩ => ?_⟩
    · rcases ct with ⟨_, _, h2⟩ | ⟨hc, _⟩
      · exact h2 (by omega)
      · exact absurd ((pass_col_iff s W k hk).2 (hall k le_rfl hk)) hc
    · have : k' = k := by omega
      subst this
      rcases ct with ⟨hc, _⟩ | ⟨_, r⟩
      · exact absurd ((pass_col_iff s W k' hk).1 hc) h3
      · exact r
  | succ d ih =>
    intro k hkW
    have hk : k < W := by omega
    have ct := col_total s W k hk
    simp only at ct
    obtain ⟨ih1, ih2⟩ := ih (k + 1) (by omega)
    refine ⟨fun hall => ?_, fun ⟨k', h1, h2, h3⟩ => ?_⟩
    · rcases ct with ⟨_, h1, _⟩ | ⟨hc, _⟩
      · obtain ⟨L', R', r⟩ := ih1 (fun k'' hk1 hk2 => hall k'' (by omega) hk2)
        exact ⟨L', R', Run.trans (h1 (by omega)) r⟩
      · exact absurd ((pass_col_iff s W k hk).2 (hall k le_rfl hk)) hc
    · rcases ct with ⟨hc, h1', _⟩ | ⟨_, r⟩
      · have hne : k ≠ k' := fun h => h3 (h ▸ (pass_col_iff s W k hk).1 hc)
        exact Run.trans (h1' (by omega)) (ih2 ⟨k', by omega, h2, h3⟩)
      · exact r

/-- The idle configuration of a string: the head on the first cell. -/
def idle (s : Str) : Cfg 67 17 := cfg qINC [yB] (enc s ++ [yG])

/-- The configuration just before a string is tested. -/
def CRE (s : Str) : Cfg 67 17 := cfg qCREATE0 [yB] (enc s ++ [yG])

/-- One string: it passes and the machine halts, or it is rejected and the machine is idle again. -/
theorem str_run (s : Str) (hs : s ≠ []) :
    (PassStr s → ∃ L' R', Run mU (CRE s) (cfg qHALT L' R')) ∧
    (¬ PassStr s → Run mU (CRE s) (idle s)) := by
  by_cases hW : strW s = 0
  · refine ⟨fun h => absurd h.1 (by omega), fun _ => create_string0 s hs hW⟩
  · have hW1 : 1 ≤ strW s := by omega
    have cr := create_string s hW1
    have hX : enc s ++ [yG, ycA] ++ List.replicate (strW s) yx0 ++ [yG] =
        enc s ++ yG :: (Xz (bitsN (strW s) 0) ycA 0 0 ++ [yG]) := by
      rw [Xz_zero_eq _ 0 (by omega)]
      simp
    rw [hX] at cr
    obtain ⟨c1, c2⟩ := cols_run s (strW s) (strW s - 1) 0 (by omega)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨L', R', r⟩ := c1 (fun k' _ hk' => h.2 k' hk')
      exact ⟨L', R', Run.trans cr r⟩
    · have : ∃ k', 0 ≤ k' ∧ k' < strW s ∧ ¬ 2 ≤ Zsum (strRules s) (strW s) k' := by
        by_contra hc
        push_neg at hc
        exact h ⟨hW1, fun k' hk' => hc k' (Nat.zero_le _) hk'⟩
      exact Run.trans cr (c2 this)

end

end ConjectureMachines.UC
