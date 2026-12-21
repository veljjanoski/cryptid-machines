/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhFin

/-!
# Phase lemmas: a successful column — erase `Z`, move the cursor one bit to the right
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

theorem bitsN_zero_eq (W : ℕ) : bitsN W 0 = List.replicate W false := by
  unfold bitsN
  apply List.ext_getElem <;> simp

theorem Xz_zero_eq (W k : ℕ) (hk : k ≤ W) :
    Xz (bitsN W 0) ycA k 0 = List.replicate k yx0 ++ ycA :: List.replicate (W - k) yx0 := by
  rw [Xz_eq_ins, bitsN_zero_eq, insAt]
  have h : ((List.replicate W false).map xcell) = List.replicate W yx0 := by
    rw [List.map_replicate]; rfl
  rw [h, List.take_replicate, List.drop_replicate]
  congr 2 <;> omega

theorem rep_snoc (m : ℕ) (a : Cell) (X : List Cell) :
    List.replicate m a ++ a :: X = a :: (List.replicate m a ++ X) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append, ih]; rfl

theorem tr_ZER_z : ∀ a, IsZ a → mU.transition qZER a = some (yB, .left, qZER) := by decide
theorem tr_ADV1_x0' : ∀ a, a = yx0 → mU.transition qADV1 a = some (a, .left, qADV1) := by
  intro a h; subst h; decide

theorem rep_x0_all (n : ℕ) : ∀ a ∈ List.replicate n yx0, a = yx0 := fun a h => (List.eq_of_mem_replicate h)

/-- A successful column: the `Z` zone is erased and the cursor moves past bit `k`. -/
theorem adv_run (s : Str) (W k : ℕ) (hk : k < W) (Z' : List Cell) (hZ : ∀ a ∈ Z', IsZ a)
    (c : Cell) (L : List Cell)
    (e : c :: L = Z'.reverse ++ yG :: ((Xz (bitsN W 0) ycA k 0).reverse ++ yG :: ((enc s).reverse ++ [yB]))) :
    (k + 1 < W → Run mU (cfg qZER L [c, yB])
        (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W 0) ycA (k + 1) 0 ++ [yG])))) ∧
    (k + 1 = W → ∃ L' R', Run mU (cfg qZER L [c, yB]) (cfg qHALT L' R')) := by
  obtain ⟨m', hm'⟩ : ∃ m', W - k = m' + 1 := ⟨W - k - 1, by omega⟩
  rw [Xz_zero_eq W k hk.le, hm'] at e
  have hM : (List.replicate k yx0 ++ ycA :: List.replicate (m' + 1) yx0).reverse ++ yG :: ((enc s).reverse ++ [yB])
      = yx0 :: (List.replicate m' yx0 ++ ycA :: (List.replicate k yx0 ++ yG :: ((enc s).reverse ++ [yB]))) := by
    simp [List.reverse_replicate, List.replicate_succ]
    exact rep_snoc m' yx0 (ycA :: _)
  rw [hM] at e
  have hZr : ∀ a ∈ Z'.reverse, IsZ a := fun a ha => hZ a (List.mem_reverse.1 ha)
  have r1 := erase_sweep qZER IsZ tr_ZER_z Z'.reverse hZr yG _ c L [yB] e
  set bl : List Cell := List.replicate Z'.reverse.length yB ++ [yB] with hbl
  set L2 : List Cell := List.replicate k yx0 ++ yG :: ((enc s).reverse ++ [yB]) with hL2
  have r3 := sweepL' (q := qADV1) id (fun a => a = yx0) tr_ADV1_x0' (List.replicate m' yx0) (rep_x0_all m') yx0 rfl
    ycA L2 (yG :: bl)
  simp only [List.map_id, List.reverse_replicate] at r3
  have pre : Run mU (cfg qZER L [c, yB])
      (cfg qADV5 (ycA :: yx0 :: L2) (List.replicate m' yx0 ++ yG :: bl)) := by
    refine Run.trans r1 (Run.step (d_ZER_G yx0 _ bl) (Run.trans r3 ?_))
    have e1 : List.replicate m' yx0 ++ yx0 :: yG :: bl = yx0 :: (List.replicate m' yx0 ++ yG :: bl) :=
      rep_snoc m' yx0 _
    simp only [id]
    rw [e1]
    refine Run.step (d_ADV1_cA _ _) (Run.step (d_ADV2_x0 ycA L2 _) (Run.step (d_ADV3a_cA L2 _)
      (Run.step (d_ADV4_cA _ _) (Run.refl _))))
  cases m' with
  | zero =>
    refine ⟨fun h => by omega, fun _ => ?_⟩
    exact ⟨_, _, Run.trans pre (Run.step (d_ADV5_G _ _) (Run.refl _))⟩
  | succ m'' =>
    refine ⟨fun _ => ?_, fun h => by omega⟩
    have e1 : List.replicate (m'' + 1) yx0 ++ yG :: bl = yx0 :: (List.replicate m'' yx0 ++ yG :: bl) := by
      rw [List.replicate_succ]; rfl
    rw [e1] at pre
    refine Run.trans pre (Run.step (d_ADV5_x0 ycA (yx0 :: L2) _) ?_)
    have hP : ∀ a ∈ ycA :: yx0 :: (List.replicate k yx0 ++ yG :: (enc s).reverse), a ≠ yB := by
      intro a ha
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.mem_reverse] at ha
      rcases ha with rfl | rfl | ⟨_, rfl⟩ | rfl | ha
      · decide
      · decide
      · decide
      · decide
      · exact IsS_ne (enc_IsS s a ha)
    have g := goBack tr_GOL4_nb tr_GOL4_b _ hP ycA (yx0 :: L2) (yx0 :: (List.replicate m'' yx0 ++ yG :: bl))
      (by simp [hL2])
    refine Run.trans g ?_
    have hW : W - (k + 1) = m'' + 1 := by omega
    rw [Xz_zero_eq W (k + 1) (by omega), hW]
    have e2 : (ycA :: yx0 :: (List.replicate k yx0 ++ yG :: (enc s).reverse)).reverse ++
        (yx0 :: (List.replicate m'' yx0 ++ yG :: bl)) =
        (enc s ++ yG :: (List.replicate (k + 1) yx0 ++ ycA :: List.replicate (m'' + 1) yx0 ++ [yG])) ++ bl := by
      simp [List.reverse_replicate, List.replicate_succ']
      exact (rep_snoc m'' yx0 (yG :: bl)).symm
    rw [e2, cfg_blanks' _ _ _ _ (by
      intro x hx; rw [hbl] at hx
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with ⟨_, h⟩ | h <;> exact h)]
    exact Run.refl _

end ConjectureMachines.UC
