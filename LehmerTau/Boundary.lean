/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.PassP

/-!
# The boundary term

After pass P the tape is read in a second way: every hole becomes a separator and every separator a hole.
Pile 1 is then the right part of a digit of radix 1, the four blocks of `n - 1` ones are left parts (radix `n`),
`t t | q | 1` is a digit of radix 3, the frame of `n` stands where `F1` was, the right part of `X` is a left part
(radix `y + 4`), and the carry leaves the chain at a second copy of the wall pattern made of the wall's last cell,
the separator and the left part of `E'`. One run adds `6 (y + 4) n^4 d` cells to the new pile; the list of the
frame gives `6 (y + 4) n^4 σ(n)`.
-/
namespace ConjectureMachines.LehmerTau

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- Left of the last cell of the left part of `E'`. -/
def wlB : ListBlank (Fin 2) := rep 1 1 (rep 0 1 (rep 1 2 (rep 0 1 (rep 1 1 B0))))

/-- The two top digits of the boundary reading. -/
def topSB (y : ℕ) : List (ℕ × ℕ) := [(y + 3, 0), (1, 22)]

/-- Left of the separator of the frame of `n` in the boundary reading. -/
def topLB (y : ℕ) : ListBlank (Fin 2) := chainL ((topSB y).map fd) (rep 1 1 wlB)

theorem topLB_eq (y : ℕ) : topLB y = rep 1 1 (rep 0 1 (rep 1 (y + 3) (rep 0 1 (rep 1 23 (rep 0 1 (rep 1 1
    (rep 0 1 (rep 1 2 (rep 0 1 (rep 1 2 (rep 0 1 (rep 1 1 B0)))))))))))) := by
  simp only [topLB, topSB, List.map, chainL, fd, wlB]
  lb

theorem topSB_ok (y : ℕ) : ∀ s ∈ topSB y, okS s := by
  intro s hs
  simp only [topSB, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by simp))

/-- The digits right of the frames in the boundary reading and in pass N, lowest first: pile 1 (`p + 1` cells),
four blocks of `n1 = n - 1` ones, and `t t | q | 1`. -/
def lowN (n1 p : ℕ) : List (ℕ × ℕ) := [(0, p), (n1, 0), (n1, 2), (n1, 0), (n1, 5), (2, 0)]

theorem lowN_ok (n1 p : ℕ) : ∀ s ∈ lowN n1 p, okS s := by
  intro s hs
  simp only [lowN, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases Nat.lt_or_ge p 2 with h | h
    · rcases Nat.eq_zero_or_pos p with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨by show p = 1; omega, rfl⟩)
    · exact Or.inr (Or.inl h)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inl rfl

theorem prodS_lowN (n1 p : ℕ) : prodS (lowN n1 p) = 3 * (n1 + 1) ^ 4 := by
  simp only [lowN, prodS]
  ring

/-- Equality of two half tapes of the boundary reading. -/
macro "tbB" : tactic =>
  `(tactic| ((try simp only [chainL, fd, topLB_eq, topL_eq, fullR, blockR, bot, topSB, List.map, List.cons_append,
      List.nil_append, wlB, lowN]); lb))

/-- The work of one exit of the frame of `n` at the boundary. -/
theorem workB (y n1 p : ℕ) (a s t : ℕ) (hN : a + s + 1 = n1 + 1) (hd : (a + 1) ∣ (n1 + 1)) (ht : 1 ≤ t) :
    Run m128 (exitK a s (topLB y) (tl (lowN n1 p) t))
      ⟨qgl, mkL (rep 1 a ((topLB y).cons 0))
        (rep 1 (s + 2) ((tl (lowN n1 p) (t + 6 * (y + 4) * (n1 + 1) ^ 4 * (a + 1))).cons 0))⟩ := by
  refine Run.trans (exit_z0 a s _ _) ?_
  have hok : ∀ u ∈ lowN n1 p ++ ((a, s) :: topSB y), okS u := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact lowN_ok n1 p u h
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact frame_ok hN hd
      · exact topSB_ok y u h
  have hc := cycle (lowN n1 p) ((a, s) :: topSB y) hok t ht wlB
  have hp : prodS (lowN n1 p ++ ((a, s) :: topSB y)) = 6 * (y + 4) * (n1 + 1) ^ 4 * (a + 1) := by
    rw [prodS_append, prodS_lowN]
    simp only [prodS, topSB]
    ring
  rw [hp] at hc
  refine Run.trans (Run.trans (Run.eq (cfg_pp ?_ ?_)) hc) ?_
  · simp only [List.map, chainL, topLB]
  · exact tl_cons _ t
  have hg := end_glB y a (rep 1 (s + 1) ((tl (lowN n1 p) (t + 6 * (y + 4) * (n1 + 1) ^ 4 * (a + 1))).cons 0))
  refine Run.trans (Run.trans (Run.eq (cfg_lp 1 rfl ?_)) hg) (Run.eq (cfg_ll ?_ ?_))
  · rw [tl_cons, fullR_append]
    simp only [fullR, blockR, topSB, wlB]
    lb
  · rw [topLB_eq]
    lb
  · lb

/-- **The boundary term.** From `z0` on the two zeros left of the new pile to the end of the list of the frame of
`n = n1 + 1`: `gl` reads the separator left of the full frame; the new pile holds `1 + 6 (y + 4) n^4 σ(n)`. -/
theorem boundary (y n1 p r : ℕ) (hr : divSum (n1 + 1) n1 = n1 + 1 + r) :
    Run m128 ⟨qz0, Tape.mk' (chainL ((lowN n1 p ++ ((n1, 0) :: topSB y)).map fd) (rep 1 1 wlB)) (bot 1)⟩
      ⟨qgl, mkL ((topLB y).cons 0)
        (rep 1 (n1 + 2) (fullR (lowN n1 p) (bot (1 + 6 * (y + 4) * (n1 + 1) ^ 4 * (n1 + 1 + r)))))⟩ := by
  have hok : ∀ u ∈ [] ++ (lowN n1 p ++ ((n1, 0) :: topSB y)), okS u := by
    intro u hu
    rw [List.nil_append] at hu
    rcases List.mem_append.mp hu with h | h
    · exact lowN_ok n1 p u h
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact Or.inl rfl
      · exact topSB_ok y u h
  have hc := cycle [] (lowN n1 p ++ ((n1, 0) :: topSB y)) hok 1 le_rfl wlB
  have hp : prodS ([] ++ (lowN n1 p ++ ((n1, 0) :: topSB y))) = 6 * (y + 4) * (n1 + 1) ^ 4 * (n1 + 1) := by
    rw [List.nil_append, prodS_append, prodS_lowN]
    simp only [prodS, topSB]
    ring
  rw [hp, List.nil_append] at hc
  refine Run.trans hc ?_
  have hg := end_glB y n1 (rep 1 1 ((tl (lowN n1 p) (1 + 6 * (y + 4) * (n1 + 1) ^ 4 * (n1 + 1))).cons 0))
  refine Run.trans (Run.trans (Run.eq (cfg_lp 1 rfl ?_)) hg) ?_
  · rw [tl_cons, fullR_append]
    simp only [fullR, blockR, topSB, wlB]
    lb
  have hl := frame_loop qgl tgl_1 (n1 + 1) (6 * (y + 4) * (n1 + 1) ^ 4) (topLB y) (tl (lowN n1 p))
    (fun a s t hN hd ht => workB y n1 p a s t hN hd ht)
    n1 0 (1 + 6 * (y + 4) * (n1 + 1) ^ 4 * (n1 + 1)) r rfl (dvd_refl _) (by omega) hr
  refine Run.trans (Run.trans (Run.eq (cfg_ll ?_ ?_)) hl) (Run.eq (cfg_ll rfl ?_))
  · rw [topLB_eq]
    lb
  · lb
  · rw [tl_cons]
    congr 3
    ring

end ConjectureMachines.LehmerTau
