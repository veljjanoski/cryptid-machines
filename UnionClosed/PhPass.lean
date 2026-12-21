/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhAdv

/-!
# One column: all values of `X`, then the cancellation
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

noncomputable section

/-- The tokens of the values `v0, …, v0 + n - 1`. -/
def ztoks (s : Str) (W k v0 n : ℕ) : List Cell := (List.range n).flatMap (fun i => ztok s W k (v0 + i))

theorem ztoks_zero (s : Str) (W k v0 : ℕ) : ztoks s W k v0 0 = [] := by simp [ztoks]

theorem ztoks_succ (s : Str) (W k v0 n : ℕ) :
    ztoks s W k v0 (n + 1) = ztok s W k v0 ++ ztoks s W k (v0 + 1) n := by
  unfold ztoks
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp [Nat.add_assoc, Nat.add_comm 1]

theorem ztoks_IsZ (s : Str) (W k v0 n : ℕ) : ∀ a ∈ ztoks s W k v0 n, IsZ a := by
  induction n generalizing v0 with
  | zero => simp [ztoks_zero]
  | succ n ih =>
    intro a ha
    rw [ztoks_succ] at ha
    rcases List.mem_append.1 ha with ha | ha
    · exact ztok_IsZ s W k v0 a ha
    · exact ih _ a ha

/-- All values of `X` from `v0` on. -/
theorem col_pass (s : Str) (W k : ℕ) (hk : k < W) : ∀ (n v0 : ℕ), v0 + (n + 1) = 2 ^ W →
    ∀ Zl : List Cell, (∀ a ∈ Zl, IsZ a) →
    Run mU (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W v0) ycA k 0 ++ yG :: Zl)))
      (cfg qPE0 (yG :: ((Xz (bitsN W 0) ycA k 0).reverse ++ yG :: ((enc s).reverse ++ [yB]))) (Zl ++ ztoks s W k v0 (n + 1))) := by
  intro n
  induction n with
  | zero =>
    intro v0 hv Zl hZ
    have r1 := col_rule s W k v0 hk Zl hZ
    have r2 := col_wrap s W k v0 (by omega) (Zl ++ ztok s W k v0)
    refine Run.trans r1 (Run.trans r2 ?_)
    rw [ztoks_succ, ztoks_zero, List.append_nil]
    exact Run.refl _
  | succ n ih =>
    intro v0 hv Zl hZ
    have r1 := col_rule s W k v0 hk Zl hZ
    have r2 := col_incr s W k v0 (by omega) (Zl ++ ztok s W k v0)
    have hZ' : ∀ a ∈ Zl ++ ztok s W k v0, IsZ a := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hZ a ha
      · exact ztok_IsZ s W k v0 a ha
    have r3 := ih (v0 + 1) (by omega) (Zl ++ ztok s W k v0) hZ'
    refine Run.trans r1 (Run.trans r2 (Run.trans r3 ?_))
    rw [ztoks_succ s W k v0 (n + 1), List.append_assoc]
    exact Run.refl _

theorem Xz_zero_XC (W k : ℕ) (hk : k < W) : ∀ a ∈ (Xz (bitsN W 0) ycA k 0).reverse, IsXC a := by
  intro a ha
  rw [Xz_zero_eq W k hk.le] at ha
  simp only [List.mem_reverse, List.mem_append, List.mem_replicate, List.mem_cons] at ha
  rcases ha with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> decide

theorem Xz_zero_ne (W k : ℕ) : (Xz (bitsN W 0) ycA k 0).reverse ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [Xz, insAt, bitsM, bitsN_length] at this

/-- A whole column, from the first value of `X`. -/
theorem col_total (s : Str) (W k : ℕ) (hk : k < W) :
    let ZZ := ztoks s W k 0 (2 ^ W)
    (2 + ZZ.count yzn ≤ ZZ.count yzp ∧
      (k + 1 < W → Run mU (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W 0) ycA k 0 ++ [yG])))
          (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W 0) ycA (k + 1) 0 ++ [yG])))) ∧
      (k + 1 = W → ∃ L' R', Run mU (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W 0) ycA k 0 ++ [yG])))
          (cfg qHALT L' R'))) ∨
    (¬ (2 + ZZ.count yzn ≤ ZZ.count yzp) ∧
      Run mU (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W 0) ycA k 0 ++ [yG])))
        (cfg qINC [yB] (enc s ++ [yG]))) := by
  intro ZZ
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ W = 0 + (n + 1) := ⟨2 ^ W - 1, by omega⟩
  have rp := col_pass s W k hk n 0 hn.symm [] (by simp)
  simp only [List.nil_append] at rp
  have hn' : n + 1 = 2 ^ W := by omega
  rw [hn'] at rp
  obtain ⟨Z', c, L, hZ', hcl, hres⟩ := pe_main ((Xz (bitsN W 0) ycA k 0).reverse ++ yG :: ((enc s).reverse ++ [yB]))
    _ ZZ (ztoks_IsZ s W k 0 _) rfl
  have rp' : Run mU (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W 0) ycA k 0 ++ [yG])))
      (cfg qPE0 (yG :: ((Xz (bitsN W 0) ycA k 0).reverse ++ yG :: ((enc s).reverse ++ [yB]))) ZZ) := by
    have := rp
    simpa using this
  have hcl' : c :: L = Z'.reverse ++ yG :: ((Xz (bitsN W 0) ycA k 0).reverse ++ yG :: ((enc s).reverse ++ [yB])) := hcl
  rcases hres with ⟨hc, r⟩ | ⟨hc, r⟩
  · left
    refine ⟨hc, fun hk1 => ?_, fun hk1 => ?_⟩
    · exact Run.trans rp' (Run.trans r ((adv_run s W k hk Z' hZ' c L hcl').1 hk1))
    · obtain ⟨L', R', h⟩ := (adv_run s W k hk Z' hZ' c L hcl').2 hk1
      exact ⟨L', R', Run.trans rp' (Run.trans r h)⟩
  · right
    refine ⟨hc, Run.trans rp' (Run.trans r ?_)⟩
    exact reject_run s Z' hZ' _ (Xz_zero_XC W k hk) (Xz_zero_ne W k) c L hcl'

end

end ConjectureMachines.UC
