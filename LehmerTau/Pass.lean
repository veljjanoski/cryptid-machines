/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.Frame
import LehmerTau.GenPass

/-!
# The two frames of a pass

Left of the frames stand the wall and the two top digits `E'` (radix 3) and `X` (radix 24). `F2` is the frame of
`j`, `F1` the frame of `m`; right of them the digits `low` of the pass and the pile. For every divisor of `m`
(outer list, `F1`) the machine goes through all divisors of `j` (inner list, `F2`), one run of the engine each.

`pass_m`: from the carry-out of the first run (both frames at their fake exit) to the end of the outer list.
-/
namespace ConjectureMachines.LehmerTau

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- Left of the wall's last cell. -/
def wl : ListBlank (Fin 2) := rep 1 1 (rep 0 1 (rep 1 1 B0))

/-- The two top digits: `X` (`1^23 H 1^(y+3)`) and `E'` (`11 H 1`). -/
def topS (y : ℕ) : List (ℕ × ℕ) := [(23, y + 2), (2, 0)]

/-- Left of the cell `a`, nearest first: `X`, `E'`, the wall. -/
def topL (y : ℕ) : ListBlank (Fin 2) := chainL ((topS y).map fd) (rep 1 1 wl)

theorem topL_eq (y : ℕ) : topL y = rep 1 (y + 3) (rep 0 1 (rep 1 23 (rep 0 1 (rep 1 1 (rep 0 1 (rep 1 2
    (rep 0 1 (rep 1 2 (rep 0 1 (rep 1 1 B0)))))))))) := by
  simp only [topL, topS, List.map, chainL, fd, wl]
  lb

theorem topS_ok (y : ℕ) : ∀ s ∈ topS y, okS s := by
  intro s hs
  simp only [topS, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl
  · exact Or.inr (Or.inl (by simp))
  · exact Or.inl rfl

/-- A divisor exit of a frame is a digit the engine can handle. -/
theorem frame_ok {a s N : ℕ} (hN : a + s + 1 = N) (hd : (a + 1) ∣ N) : okS (a, s) := by
  rcases Nat.lt_or_ge s 2 with h | h
  · rcases Nat.eq_zero_or_pos s with h0 | h0
    · exact Or.inl h0
    · have hs : s = 1 := by omega
      refine Or.inr (Or.inr ⟨hs, ?_⟩)
      subst hs
      have h2 : (a + 1) ∣ 1 := by
        have : N = (a + 1) + 1 := by omega
        rw [this] at hd
        exact (Nat.dvd_add_right (dvd_refl _)).mp hd
      have := Nat.le_of_dvd (by omega) h2
      show a = 0
      omega
  · exact Or.inr (Or.inl h)

theorem fullR_head (ss : List (ℕ × ℕ)) : ∀ R : ListBlank (Fin 2), R.head = 0 → (fullR ss R).head = 0 := by
  induction ss with
  | nil => exact fun R h => h
  | cons s ss ih =>
    intro R _
    exact ih (blockR s R) (by simp [blockR, rep_succ])

/-- The digits `low` and the pile without their first cell (a `0`). -/
def tl (low : List (ℕ × ℕ)) (t : ℕ) : ListBlank (Fin 2) := (fullR low (bot t)).tail

theorem tl_cons (low : List (ℕ × ℕ)) (t : ℕ) : (tl low t).cons 0 = fullR low (bot t) := by
  have h : (fullR low (bot t)).head = 0 := fullR_head low (bot t) (by simp [bot, rep_succ])
  rw [tl, ← h]
  exact ListBlank.cons_head_tail _

/-- `K` on the hole of a frame starts a run: `z0` crosses the right part of the frame. -/
theorem exit_z0 (a s : ℕ) (Lc R : ListBlank (Fin 2)) :
    Run m128 (exitK a s Lc R) ⟨qz0, Tape.mk' (chainL [fd (a, s)] Lc) (R.cons 0)⟩ := by
  unfold exitK
  refine Run.step (sK_0 _ _) ?_
  refine swR tz0_1 (s + 1) _ _ rfl ?_
  exact Run.eq (cfg_pp (by simp only [chainL, fd]; lb) rfl)

section
variable (y : ℕ) (low : List (ℕ × ℕ)) (hlow : ∀ s ∈ low, okS s)
include hlow

/-- Right of the closing `0` of `F2`: `F1` with its hole on cell `a1`, then `low` and the pile. -/
def R2 (a1 s1 : ℕ) (t : ℕ) : ListBlank (Fin 2) := rep 1 a1 (rep 0 1 (rep 1 (s1 + 1) (fullR low (bot t))))

omit hlow in
theorem R2_cons (a1 s1 t : ℕ) : (R2 low a1 s1 t).cons 0 = fullR (low ++ [(a1, s1)]) (bot t) := by
  simp only [R2, fullR_append, fullR, blockR]
  lb

/-- The work of one exit of `F2`: one run of the engine, the carry-out, the walk back to `F2`. -/
theorem work2 (a1 s1 : ℕ) (h1 : okS (a1, s1)) (j : ℕ) (a s t : ℕ) (hj : a + s + 1 = j) (hd : (a + 1) ∣ j)
    (ht : 1 ≤ t) :
    Run m128 (exitK a s (topL y) (R2 low a1 s1 t))
      ⟨qgl, mkL (rep 1 a ((topL y).cons 0))
        (rep 1 (s + 2) ((R2 low a1 s1 (t + prodS low * (a1 + 1) * 72 * (a + 1))).cons 0))⟩ := by
  refine Run.trans (exit_z0 a s _ _) ?_
  have hok : ∀ u ∈ (low ++ [(a1, s1)]) ++ ((a, s) :: topS y), okS u := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hlow u h
      · rw [List.mem_singleton.mp h]; exact h1
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact frame_ok hj hd
      · exact topS_ok y u h
  have hc := cycle (low ++ [(a1, s1)]) ((a, s) :: topS y) hok t ht wl
  have hp : prodS ((low ++ [(a1, s1)]) ++ ((a, s) :: topS y)) = prodS low * (a1 + 1) * 72 * (a + 1) := by
    simp only [prodS_append, prodS, topS]
    ring
  rw [hp] at hc
  refine Run.trans (Run.trans (Run.eq (cfg_pp ?_ ?_)) hc) ?_
  · simp only [List.map, chainL, topL]
  · exact R2_cons low a1 s1 t
  · have hg := end_gl y a (rep 1 (s + 1) ((R2 low a1 s1 (t + prodS low * (a1 + 1) * 72 * (a + 1))).cons 0))
    refine Run.trans (Run.trans (Run.eq (cfg_lp 1 rfl ?_)) hg) (Run.eq (cfg_ll ?_ ?_))
    · rw [R2_cons]
      simp only [fullR_append, fullR, blockR, topS, List.cons_append, List.nil_append, wl]
      lb
    · rw [topL_eq]
      lb
    · lb

/-- The cell `a`, `F2` at its fake exit (the frame of `j + 1`), seen from the closing `0` of `F2`. -/
def Lc1 (j : ℕ) : ListBlank (Fin 2) := chainL [fd (j, 0)] (topL y)

/-- The inner list. From the carry-out of the run of the fake exit of `F2` (the frame of `j + 1`) to the end of
the list of `F2`; then `F2` gets its fake hole back and `gl1` stands left of the filled hole of `F1`. -/
theorem inner (a1 s1 : ℕ) (h1 : okS (a1, s1)) (j r t : ℕ) (hr : divSum (j + 1) j = j + 1 + r) (ht : 1 ≤ t) :
    Run m128 ⟨qc, mkL (rep 1 1 wl) (fullR ((low ++ [(a1, s1)]) ++ ((j, 0) :: topS y)) (bot t))⟩
      ⟨qgl1, mkL (rep 1 a1 ((Lc1 y j).cons 0))
        (rep 1 (s1 + 2) (fullR low (bot (t + prodS low * (a1 + 1) * 72 * r))))⟩ := by
  have hg := end_gl y j (rep 1 1 ((R2 low a1 s1 t).cons 0))
  refine Run.trans (Run.trans (Run.eq (cfg_lp 1 rfl ?_)) hg) ?_
  · rw [R2_cons]
    simp only [fullR_append, fullR, blockR, topS, List.cons_append, List.nil_append, wl]
    lb
  have hl := frame_loop qgl tgl_1 (j + 1) (prodS low * (a1 + 1) * 72) (topL y) (R2 low a1 s1)
    (fun a s t hN hd ht => work2 y low hlow a1 s1 h1 (j + 1) a s t hN hd ht)
    j 0 t r rfl (dvd_refl _) ht hr
  refine Run.trans (Run.trans (Run.eq (cfg_ll ?_ ?_)) hl) ?_
  · rw [topL_eq]
    lb
  · lb
  have hs := gl_gl1 y j a1 (rep 1 (s1 + 1) (fullR low (bot (t + prodS low * (a1 + 1) * 72 * r))))
  refine Run.trans (Run.trans (Run.eq (cfg_lp 0 rfl ?_)) hs) (Run.eq (cfg_ll ?_ ?_))
  · simp only [R2]
    lb
  · simp only [Lc1, chainL, fd]
    rw [topL_eq]
    lb
  · lb

/-- The work of one exit of `F1`: a run with `F2` at its fake exit, then the inner list. -/
theorem work1 (j r m : ℕ) (hr : divSum (j + 1) j = j + 1 + r) (a s t : ℕ) (hm : a + s + 1 = m)
    (hd : (a + 1) ∣ m) (ht : 1 ≤ t) :
    Run m128 (exitK a s (Lc1 y j) (tl low t))
      ⟨qgl1, mkL (rep 1 a ((Lc1 y j).cons 0))
        (rep 1 (s + 2) ((tl low (t + prodS low * 72 * (j + 1 + r) * (a + 1))).cons 0))⟩ := by
  refine Run.trans (exit_z0 a s _ _) ?_
  have h1 : okS (a, s) := frame_ok hm hd
  have hok : ∀ u ∈ low ++ ((a, s) :: (j, 0) :: topS y), okS u := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact hlow u h
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact h1
      · rcases List.mem_cons.mp h with h | h
        · rw [h]; exact Or.inl rfl
        · exact topS_ok y u h
  have hc := cycle low ((a, s) :: (j, 0) :: topS y) hok t ht wl
  have hp : prodS (low ++ ((a, s) :: (j, 0) :: topS y)) = prodS low * (a + 1) * 72 * (j + 1) := by
    simp only [prodS_append, prodS, topS]
    ring
  rw [hp] at hc
  refine Run.trans (Run.trans (Run.eq (cfg_pp ?_ ?_)) hc) ?_
  · simp only [List.map, chainL, topL, Lc1]
  · exact tl_cons low t
  have hi := inner y low hlow a s h1 j r (t + prodS low * (a + 1) * 72 * (j + 1)) hr (by omega)
  refine Run.trans (Run.trans (Run.eq (cfg_ll rfl ?_)) hi) (Run.eq (cfg_ll rfl ?_))
  · congr 1
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [tl_cons]
    congr 3
    ring

/-- **The lists of one `m`.** From the carry-out of the run with both frames at their fake exits (`F1` the frame
of `m + 1`, `F2` the frame of `j + 1`) to the end of the list of `F1`: `gl1` reads the `0` left of the full
`F1`. With that first run the pile has grown by `prodS low * 72 * σ(m + 1) * σ(j + 1)`. -/
theorem pass_m (j r m r1 t : ℕ) (hr : divSum (j + 1) j = j + 1 + r) (hr1 : divSum (m + 1) m = m + 1 + r1)
    (ht : 1 ≤ t) :
    Run m128 ⟨qc, mkL (rep 1 1 wl) (fullR ((low ++ [(m, 0)]) ++ ((j, 0) :: topS y)) (bot t))⟩
      ⟨qgl1, mkL ((Lc1 y j).cons 0)
        (rep 1 (m + 2) (fullR low (bot (t + prodS low * (m + 1) * 72 * r + prodS low * 72 * (j + 1 + r) * r1))))⟩ := by
  refine Run.trans (inner y low hlow m 0 (Or.inl rfl) j r t hr ht) ?_
  have hl := frame_loop qgl1 tgl1_1 (m + 1) (prodS low * 72 * (j + 1 + r)) (Lc1 y j) (tl low)
    (fun a s t hN hd ht => work1 y low hlow j r (m + 1) hr a s t hN hd ht)
    m 0 (t + prodS low * (m + 1) * 72 * r) r1 rfl (dvd_refl _) (by omega) hr1
  refine Run.trans (Run.trans (Run.eq (cfg_ll rfl ?_)) hl) (Run.eq (cfg_ll rfl ?_))
  · rw [tl_cons]
  · rw [tl_cons]

end

end ConjectureMachines.LehmerTau
