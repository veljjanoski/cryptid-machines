/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhNum

/-!
# One value of `X`: the rules, the `Z` update and the increment
-/
namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

open Classical in
/-- The token that one value of `X` adds to `Z`: nothing if it is not closed. -/
noncomputable def ztok (s : Str) (W k v : ℕ) : List Cell :=
  if holdsT (bitsN W v) s then [tokOf (v.testBit k)] else []

theorem ztok_IsZ (s : Str) (W k v : ℕ) : ∀ a ∈ ztok s W k v, IsZ a := by
  intro a ha
  unfold ztok at ha
  split at ha
  · rw [List.mem_singleton] at ha; subst ha
    unfold tokOf; split <;> simp [IsZ]
  · simp at ha

theorem Xz_eq_ins (xs : List Bool) (cur : Cell) (k : ℕ) : Xz xs cur k 0 = insAt k cur (xs.map xcell) := by
  rw [Xz_eq, bitsM_zero]; rfl

theorem Xz_IsXA (xs : List Bool) (k : ℕ) : ∀ a ∈ Xz xs ycA k 0, IsXA a := by
  intro a ha
  rw [Xz_eq_ins] at ha
  unfold insAt at ha
  rcases List.mem_append.1 ha with ha | ha
  · have := map_xcell_XB xs a (List.mem_of_mem_take ha)
    rcases this with h | h <;> simp [h, IsXA]
  · rcases List.mem_cons.1 ha with rfl | ha
    · simp [IsXA]
    · have := map_xcell_XB xs a (List.mem_of_mem_drop ha)
      rcases this with h | h <;> simp [h, IsXA]

theorem incC_Xz (xs : List Bool) (k : ℕ) :
    incC (Xz xs ycA k 0) = (Xz (incBits xs).1 ycA k 0, (incBits xs).2) := by
  rw [Xz_eq_ins, Xz_eq_ins, incC_insAt]

/-- All rules of one value of `X`, and the `Z` update. -/
theorem col_rule (s : Str) (W k v : ℕ) (hk : k < W) (Zl : List Cell) (hZ : ∀ a ∈ Zl, IsZ a) :
    Run mU (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W v) ycA k 0 ++ yG :: Zl)))
      (cfg qINCX (yG :: ((enc s).reverse ++ [yB]))
        (Xz (bitsN W v) ycA k 0 ++ yG :: (Zl ++ ztok s W k v))) := by
  obtain ⟨c, o⟩ := rule_loop (bitsN W v) k Zl s.length s le_rfl []
  unfold RunRule at c o
  simp only [tproc, List.map_nil, List.reverse_nil, List.nil_append, List.append_nil] at c o
  by_cases h : holdsT (bitsN W v) s
  · have r1 := c h
    have hk' : k < (bitsN W v).length := by rw [bitsN_length]; exact hk
    have r2 := zupd (bitsN W v) k hk' Zl hZ ((enc s).reverse ++ [yB])
    have e1 : (bitsN W v)[k] = v.testBit k := by
      rw [← bitsN_getD W v k hk]
      simp [List.getD_eq_getElem?_getD, hk']
    rw [e1] at r2
    have : ztok s W k v = [tokOf (v.testBit k)] := by simp [ztok, h]
    rw [this]
    exact Run.trans r1 r2
  · have : ztok s W k v = [] := by simp [ztok, h]
    rw [this, List.append_nil]
    exact o h

/-- The increment of `X`, not wrapping. -/
theorem col_incr (s : Str) (W k v : ℕ) (hv : v + 1 < 2 ^ W) (Zl : List Cell) :
    Run mU (cfg qINCX (yG :: ((enc s).reverse ++ [yB])) (Xz (bitsN W v) ycA k 0 ++ yG :: Zl))
      (cfg qTESTA [yB] (enc s ++ yG :: (Xz (bitsN W (v + 1)) ycA k 0 ++ yG :: Zl))) := by
  have hi := ((incBits_bitsN W v (by omega)).1 hv)
  have hC := incC_Xz (bitsN W v) k
  rw [hi] at hC
  have hP : ∀ a ∈ yG :: (enc s).reverse, a ≠ yB := by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · decide
    · exact IsS_ne (enc_IsS s a (List.mem_reverse.1 ha))
  have := incx_ok (Xz (bitsN W v) ycA k 0) (Xz_IsXA _ k) (by rw [hC]) (yG :: (enc s).reverse) hP
    (yG :: Zl)
  rw [hC] at this
  simpa using this

/-- The increment of `X` that wraps around: the column is finished. -/
theorem col_wrap (s : Str) (W k v : ℕ) (hv : v + 1 = 2 ^ W) (Zl : List Cell) :
    Run mU (cfg qINCX (yG :: ((enc s).reverse ++ [yB])) (Xz (bitsN W v) ycA k 0 ++ yG :: Zl))
      (cfg qPE0 (yG :: ((Xz (bitsN W 0) ycA k 0).reverse ++ yG :: ((enc s).reverse ++ [yB]))) Zl) := by
  have hi := ((incBits_bitsN W v (by omega)).2 hv)
  have hC := incC_Xz (bitsN W v) k
  rw [hi] at hC
  have := incx_ovf (Xz (bitsN W v) ycA k 0) (Xz_IsXA _ k) (by rw [hC]) (yG :: ((enc s).reverse ++ [yB])) Zl
  rw [hC] at this
  simpa using this

end ConjectureMachines.UC
