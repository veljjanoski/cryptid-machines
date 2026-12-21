/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhStep

/-!
# Phase lemmas: the end of a column (cancellation of the tokens)
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

@[simp] theorem yzd_ne_yzp : (yzd : Cell) ≠ yzp := by decide
@[simp] theorem yzd_ne_yzn : (yzd : Cell) ≠ yzn := by decide
@[simp] theorem yzp_ne_yzd : (yzp : Cell) ≠ yzd := by decide
@[simp] theorem yzp_ne_yzn : (yzp : Cell) ≠ yzn := by decide
@[simp] theorem yzn_ne_yzd : (yzn : Cell) ≠ yzd := by decide
@[simp] theorem yzn_ne_yzp : (yzn : Cell) ≠ yzp := by decide

/-- Cells without `zn`. -/
def IsZP (a : Cell) : Prop := a = yzp ∨ a = yzd

instance : DecidablePred IsZP := fun a => by unfold IsZP; infer_instance

/-- Cells without `zp`. -/
def IsZN (a : Cell) : Prop := a = yzn ∨ a = yzd

instance : DecidablePred IsZN := fun a => by unfold IsZN; infer_instance

/-- The scanning state, with the number of `zp` met so far (at most 2). -/
def Fs (j : ℕ) : Fin 67 := if j = 0 then qPE0 else if j = 1 then qF1_1 else qF1_2

theorem tr_Fs_zd (j : ℕ) : mU.transition (Fs j) yzd = some (yzd, .right, Fs j) := by
  unfold Fs; split_ifs <;> decide

theorem tr_Fs_zp (j : ℕ) : mU.transition (Fs j) yzp = some (yzp, .right, Fs (min (j + 1) 2)) := by
  unfold Fs
  by_cases h0 : j = 0
  · subst h0; decide
  · by_cases h1 : j = 1
    · subst h1; decide
    · have : min (j + 1) 2 = 2 := by omega
      rw [this]
      simp only [h0, h1, if_false]
      decide

theorem tr_Fs_zn (j : ℕ) : mU.transition (Fs j) yzn = some (yzd, .left, qRS1) := by
  unfold Fs; split_ifs <;> decide

theorem tr_Fs_B (j : ℕ) (hj : j ≤ 2) :
    mU.transition (Fs j) yB = some (yB, .left, if 2 ≤ j then qZER else qERZ2) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide

/-- Scan cells without `zn` in the counting state. -/
theorem pe_scan (j : ℕ) (hj : j ≤ 2) (Z1 : List Cell) (hZ1 : ∀ a ∈ Z1, IsZP a) (L R : List Cell) :
    Run mU (cfg (Fs j) L (Z1 ++ R)) (cfg (Fs (min (j + Z1.count yzp) 2)) (Z1.reverse ++ L) R) := by
  induction Z1 generalizing j L with
  | nil =>
    have : min (j + ([] : List Cell).count yzp) 2 = j := by simp; omega
    rw [this]
    exact Run.refl _
  | cons a Z1 ih =>
    have ha := hZ1 a List.mem_cons_self
    have ht : ∀ x ∈ Z1, IsZP x := fun x hx => hZ1 x (List.mem_cons_of_mem _ hx)
    rcases ha with rfl | rfl
    · refine Run.step (stepR' (tr_Fs_zp j) _ _) ?_
      have := ih (min (j + 1) 2) (by omega) ht (yzp :: L)
      have e : min (min (j + 1) 2 + Z1.count yzp) 2 = min (j + (yzp :: Z1).count yzp) 2 := by
        simp [List.count_cons]; omega
      rw [e] at this
      simpa using this
    · refine Run.step (stepR' (tr_Fs_zd j) _ _) ?_
      have := ih j hj ht (yzd :: L)
      have e : (yzd :: Z1).count yzp = Z1.count yzp := by simp
      rw [e]
      simpa using this

theorem tr_RS1_z : ∀ a, IsZ a → mU.transition qRS1 a = some (a, .left, qRS1) := by decide
theorem tr_RS2_z : ∀ a, IsZ a → mU.transition qRS2 a = some (a, .left, qRS2) := by decide
theorem tr_F2_zN : ∀ a, IsZN a → mU.transition qF2 a = some (a, .right, qF2) := by decide

theorem IsZP_IsZ {a : Cell} (h : IsZP a) : IsZ a := by rcases h with rfl | rfl <;> simp [IsZ]
theorem IsZN_IsZ {a : Cell} (h : IsZN a) : IsZ a := by rcases h with rfl | rfl <;> simp [IsZ]

/-- The first `zn` of a token list. -/
theorem first_zn : ∀ Zl : List Cell, (∀ a ∈ Zl, IsZ a) → yzn ∈ Zl →
    ∃ Z1 Z2 : List Cell, Zl = Z1 ++ yzn :: Z2 ∧ (∀ a ∈ Z1, IsZP a) ∧ ∀ a ∈ Z2, IsZ a := by
  intro Zl
  induction Zl with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro hZ hm
    have ha := hZ a List.mem_cons_self
    have ht : ∀ x ∈ t, IsZ x := fun x hx => hZ x (List.mem_cons_of_mem _ hx)
    by_cases h : a = yzn
    · subst h; exact ⟨[], t, rfl, by simp, ht⟩
    · have hm' : yzn ∈ t := by
        rcases List.mem_cons.1 hm with h' | h'
        · exact absurd h'.symm h
        · exact h'
      obtain ⟨Z1, Z2, e, h1, h2⟩ := ih ht hm'
      refine ⟨a :: Z1, Z2, by simp [e], ?_, h2⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases ha with h' | h' | h'
        · simp [IsZP, h']
        · exact absurd h' h
        · simp [IsZP, h']
      · exact h1 x hx

/-- The first `zp` of a token list. -/
theorem first_zp : ∀ Zl : List Cell, (∀ a ∈ Zl, IsZ a) → yzp ∈ Zl →
    ∃ Y1 Y2 : List Cell, Zl = Y1 ++ yzp :: Y2 ∧ (∀ a ∈ Y1, IsZN a) ∧ ∀ a ∈ Y2, IsZ a := by
  intro Zl
  induction Zl with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro hZ hm
    have ha := hZ a List.mem_cons_self
    have ht : ∀ x ∈ t, IsZ x := fun x hx => hZ x (List.mem_cons_of_mem _ hx)
    by_cases h : a = yzp
    · subst h; exact ⟨[], t, rfl, by simp, ht⟩
    · have hm' : yzp ∈ t := by
        rcases List.mem_cons.1 hm with h' | h'
        · exact absurd h'.symm h
        · exact h'
      obtain ⟨Y1, Y2, e, h1, h2⟩ := ih ht hm'
      refine ⟨a :: Y1, Y2, by simp [e], ?_, h2⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases ha with h' | h' | h'
        · exact absurd h' h
        · simp [IsZN, h']
        · simp [IsZN, h']
      · exact h1 x hx

/-- One round of cancellation: the first `zn` and the first `zp` become dead. -/
theorem pe_round (M0 : List Cell) (Z1 Z2 Y1 Y2 : List Cell) (hZ1 : ∀ a ∈ Z1, IsZP a)
    (hY1 : ∀ a ∈ Y1, IsZN a) (heq : Z1 ++ yzd :: Z2 = Y1 ++ yzp :: Y2) :
    Run mU (cfg qPE0 (yG :: M0) (Z1 ++ yzn :: Z2)) (cfg qPE0 (yG :: M0) (Y1 ++ yzd :: Y2)) := by
  have s1 := pe_scan 0 (by omega) Z1 hZ1 (yG :: M0) (yzn :: Z2)
  refine Run.trans s1 ?_
  obtain ⟨c, L', hcl⟩ : ∃ c L', Z1.reverse ++ yG :: M0 = c :: L' := by
    cases h : Z1.reverse with
    | nil => exact ⟨yG, _, rfl⟩
    | cons c L'' => exact ⟨c, _, rfl⟩
  rw [hcl]
  refine Run.step (stepL' (tr_Fs_zn _) c L' Z2) ?_
  have hZr : ∀ a ∈ Z1.reverse, IsZ a := fun a ha => IsZP_IsZ (hZ1 a (List.mem_reverse.1 ha))
  have r2 := scanL_R qRS1 qF2 IsZ tr_RS1_z (by decide) Z1.reverse hZr M0 c L' (yzd :: Z2) hcl.symm
  refine Run.trans r2 ?_
  rw [List.reverse_reverse]
  have e1 : Z1 ++ yzd :: Z2 = Y1 ++ yzp :: Y2 := heq
  rw [e1]
  have s3 := sweepR' (q := qF2) id IsZN tr_F2_zN Y1 hY1 (yG :: M0) (yzp :: Y2)
  simp only [List.map_id] at s3
  refine Run.trans s3 ?_
  obtain ⟨c', L'', hcl'⟩ : ∃ c' L'', Y1.reverse ++ yG :: M0 = c' :: L'' := by
    cases h : Y1.reverse with
    | nil => exact ⟨yG, _, rfl⟩
    | cons c L'' => exact ⟨c, _, rfl⟩
  rw [hcl']
  refine Run.step (stepL' (by decide : mU.transition qF2 yzp = some (yzd, .left, qRS2)) c' L'' Y2) ?_
  have hYr : ∀ a ∈ Y1.reverse, IsZ a := fun a ha => IsZN_IsZ (hY1 a (List.mem_reverse.1 ha))
  have r4 := scanL_R qRS2 qPE0 IsZ tr_RS2_z (by decide) Y1.reverse hYr M0 c' L'' (yzd :: Y2) hcl'.symm
  simpa using r4

/-- No `zp` is left for a `zn`: the column fails (state `ERZ2`, head on the last token). -/
theorem pe_noZP (M0 : List Cell) (Z1 Z2 : List Cell) (hZ1 : ∀ a ∈ Z1, IsZP a)
    (hW : ∀ a ∈ Z1 ++ yzd :: Z2, IsZN a) :
    ∃ c L : _, c :: L = (Z1 ++ yzd :: Z2).reverse ++ yG :: M0 ∧
      Run mU (cfg qPE0 (yG :: M0) (Z1 ++ yzn :: Z2)) (cfg qERZ2 L [c, yB]) := by
  have s1 := pe_scan 0 (by omega) Z1 hZ1 (yG :: M0) (yzn :: Z2)
  obtain ⟨c'', L'', hcl2⟩ : ∃ c L, (Z1 ++ yzd :: Z2).reverse ++ yG :: M0 = c :: L := by
    cases h : (Z1 ++ yzd :: Z2).reverse with
    | nil => exact ⟨yG, _, rfl⟩
    | cons c L => exact ⟨c, _, rfl⟩
  refine ⟨c'', L'', hcl2.symm, ?_⟩
  refine Run.trans s1 ?_
  obtain ⟨c, L', hcl⟩ : ∃ c L', Z1.reverse ++ yG :: M0 = c :: L' := by
    cases h : Z1.reverse with
    | nil => exact ⟨yG, _, rfl⟩
    | cons c L'' => exact ⟨c, _, rfl⟩
  rw [hcl]
  refine Run.step (stepL' (tr_Fs_zn _) c L' Z2) ?_
  have hZr : ∀ a ∈ Z1.reverse, IsZ a := fun a ha => IsZP_IsZ (hZ1 a (List.mem_reverse.1 ha))
  have r2 := scanL_R qRS1 qF2 IsZ tr_RS1_z (by decide) Z1.reverse hZr M0 c L' (yzd :: Z2) hcl.symm
  refine Run.trans r2 ?_
  rw [List.reverse_reverse]
  have s3 := sweepR' (q := qF2) id IsZN tr_F2_zN (Z1 ++ yzd :: Z2) hW (yG :: M0) []
  simp only [List.map_id, List.append_nil] at s3
  refine Run.trans s3 ?_
  rw [cfg_nil_R, hcl2]
  exact Run.step (stepL' (by decide : mU.transition qF2 yB = some (yB, .left, qERZ2)) c'' L'' []) (Run.refl _)

theorem count_zn_IsZP (Z1 : List Cell) (h : ∀ a ∈ Z1, IsZP a) : Z1.count yzn = 0 := by
  apply List.count_eq_zero.2
  intro hm
  rcases h yzn hm with h' | h' <;> exact absurd h' (by decide)

theorem count_zp_IsZN (Y1 : List Cell) (h : ∀ a ∈ Y1, IsZN a) : Y1.count yzp = 0 := by
  apply List.count_eq_zero.2
  intro hm
  rcases h yzp hm with h' | h' <;> exact absurd h' (by decide)

/-- The whole cancellation: success (`ZER`) when `#zp ≥ #zn + 2`, else failure (`ERZ2`). -/
theorem pe_main (M0 : List Cell) : ∀ (m : ℕ) (Zl : List Cell), (∀ a ∈ Zl, IsZ a) → Zl.count yzn = m →
    ∃ (Z' : List Cell) (c : Cell) (L : List Cell), (∀ a ∈ Z', IsZ a) ∧ c :: L = Z'.reverse ++ yG :: M0 ∧
      ((2 + Zl.count yzn ≤ Zl.count yzp ∧ Run mU (cfg qPE0 (yG :: M0) Zl) (cfg qZER L [c, yB])) ∨
       (¬ (2 + Zl.count yzn ≤ Zl.count yzp) ∧ Run mU (cfg qPE0 (yG :: M0) Zl) (cfg qERZ2 L [c, yB]))) := by
  intro m
  induction m with
  | zero =>
    intro Zl hZ hm
    have hP : ∀ a ∈ Zl, IsZP a := by
      intro a ha
      rcases hZ a ha with h | h | h
      · simp [IsZP, h]
      · exfalso
        have : yzn ∈ Zl := by rw [← h]; exact ha
        exact absurd (List.count_eq_zero.1 hm) (by simpa using this)
      · simp [IsZP, h]
    have s1 := pe_scan 0 (by omega) Zl hP (yG :: M0) []
    obtain ⟨c, L, hcl⟩ : ∃ c L, Zl.reverse ++ yG :: M0 = c :: L := by
      cases h : Zl.reverse with
      | nil => exact ⟨yG, _, rfl⟩
      | cons c L => exact ⟨c, _, rfl⟩
    refine ⟨Zl, c, L, hZ, hcl.symm, ?_⟩
    simp only [List.append_nil] at s1
    rw [cfg_nil_R, hcl] at s1
    have s2 := stepL' (tr_Fs_B (min (0 + Zl.count yzp) 2) (by omega)) c L []
    by_cases h2 : 2 ≤ Zl.count yzp
    · left
      refine ⟨by omega, Run.trans s1 (Run.step s2 ?_)⟩
      have : (2 ≤ min (0 + Zl.count yzp) 2) := by omega
      simp only [this, if_true]
      exact Run.refl _
    · right
      refine ⟨by omega, Run.trans s1 (Run.step s2 ?_)⟩
      have : ¬ (2 ≤ min (0 + Zl.count yzp) 2) := by omega
      simp only [this, if_false]
      exact Run.refl _
  | succ m ih =>
    intro Zl hZ hm
    have hmem : yzn ∈ Zl := List.count_pos_iff.1 (by omega)
    obtain ⟨Z1, Z2, rfl, h1, h2⟩ := first_zn Zl hZ hmem
    have hW : ∀ a ∈ Z1 ++ yzd :: Z2, IsZ a := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact IsZP_IsZ (h1 a ha)
      · rcases List.mem_cons.1 ha with rfl | ha
        · simp [IsZ]
        · exact h2 a ha
    have hz1 := count_zn_IsZP Z1 h1
    by_cases hp : yzp ∈ Z1 ++ yzd :: Z2
    · obtain ⟨Y1, Y2, e', h1', h2'⟩ := first_zp _ hW hp
      have rnd := pe_round M0 Z1 Z2 Y1 Y2 h1 h1' e'
      have hy1 := count_zp_IsZN Y1 h1'
      have c1 := congrArg (List.count yzp) e'
      have c2 := congrArg (List.count yzn) e'
      simp only [List.count_append, List.count_cons, beq_iff_eq] at c1 c2 hm
      simp at c1 c2 hm
      have hZ' : ∀ a ∈ Y1 ++ yzd :: Y2, IsZ a := by
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · exact IsZN_IsZ (h1' a ha)
        · rcases List.mem_cons.1 ha with rfl | ha
          · simp [IsZ]
          · exact h2' a ha
      have hcm : (Y1 ++ yzd :: Y2).count yzn = m := by
        simp [List.count_append, List.count_cons]; omega
      obtain ⟨Z', c, L, hZ'', hcl, hres⟩ := ih (Y1 ++ yzd :: Y2) hZ' hcm
      refine ⟨Z', c, L, hZ'', hcl, ?_⟩
      have hnp : (Y1 ++ yzd :: Y2).count yzp + 1 = (Z1 ++ yzn :: Z2).count yzp := by
        simp [List.count_append, List.count_cons]; omega
      have hnn : (Y1 ++ yzd :: Y2).count yzn + 1 = (Z1 ++ yzn :: Z2).count yzn := by
        simp [List.count_append, List.count_cons]; omega
      rcases hres with ⟨hc, r⟩ | ⟨hc, r⟩
      · left; exact ⟨by omega, Run.trans rnd r⟩
      · right; exact ⟨by omega, Run.trans rnd r⟩
    · have hno : ∀ a ∈ Z1 ++ yzd :: Z2, IsZN a := by
        intro a ha
        rcases hW a ha with h | h | h
        · exact absurd (h ▸ ha) hp
        · simp [IsZN, h]
        · simp [IsZN, h]
      obtain ⟨c, L, hcl, r⟩ := pe_noZP M0 Z1 Z2 h1 hno
      refine ⟨Z1 ++ yzd :: Z2, c, L, hW, hcl, Or.inr ⟨?_, r⟩⟩
      have hzp : (Z1 ++ yzn :: Z2).count yzp = 0 := by
        apply List.count_eq_zero.2
        intro hm'
        apply hp
        rcases List.mem_append.1 hm' with hm' | hm'
        · exact List.mem_append_left _ hm'
        · rcases List.mem_cons.1 hm' with h' | h'
          · exact absurd h'.symm (by decide)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h')
      omega

end ConjectureMachines.UC
