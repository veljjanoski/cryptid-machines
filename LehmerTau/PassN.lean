/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.Boundary

/-!
# The frame reset and pass N

After the boundary list the frames are set up again (`F2` the frame of `n - 1`, `F1` the frame of `1`), the
right part of `X` has two more cells and the wall stands two cells further left. Pass N has the same lists as
pass P; the digits right of `F1` are those of the boundary reading (product `3 n^4`), and the step of `m` moves
the frames only. A run adds `216 n^4 d e` cells to pile 2.
-/
namespace ConjectureMachines.LehmerTau

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- Equality of two half tapes after unfolding the digit lists (all readings). -/
macro "tbN" : tactic =>
  `(tactic| ((try simp only [Lc1, chainL, fd, topL_eq, topLB_eq, fullR, blockR, bot, topS, topSB, List.map,
      List.cons_append, List.nil_append, wl, wlB, lowN, lowP]); lb))

/-- The start of pass N for `n = j + 2 = n1 + 1`: like the start of the round, with the digits of pass N. -/
def startN (y j n1 p t : ℕ) : Cfg ND 2 :=
  ⟨qz0, Tape.mk' (rep 1 1 B0)
    (rep 0 1 (rep 1 2 (fullR ((lowN n1 p ++ [(0, 0)]) ++ ((j, 0) :: topS y)) (bot t))))⟩

/-- **The frame reset** after the boundary list. -/
theorem reset (y j n1 p t : ℕ) (hj : 2 ≤ j) (hn : j + 1 = n1) :
    Run m128 ⟨qgl, mkL ((topLB y).cons 0) (rep 1 (n1 + 2) (fullR (lowN n1 p) (bot t)))⟩
      (startN (y + 2) j n1 p t) := by
  subst hn
  obtain ⟨c, rfl⟩ : ∃ c, j = c + 2 := ⟨j - 2, by omega⟩
  unfold startN
  refine Run.trans (Run.trans (Run.eq (cfg_lp 0 (by tbN) ?_)) (resetB y c (tl (lowN (c + 2 + 1) p) t)))
    (Run.eq (cfg_pp rfl ?_))
  · rw [← tl_cons]
    lb
  · rw [fullR_append, fullR_append, ← tl_cons]
    simp only [fullR, blockR, topS]
    lb

/-- The step of `m` in pass N, up to the start of the next run: `z0` on the two zeros left of pile 2. -/
theorem mstepN (y m j n1 p t : ℕ) (hn : m + j + 2 = n1) (ht : 1 ≤ t) :
    Run m128 ⟨qgl1, mkL ((Lc1 y (j + 1)).cons 0) (rep 1 (m + 2) (fullR (lowN n1 (p + 1)) (bot t)))⟩
      ⟨qz0, Tape.mk' (chainL (((lowN n1 (p + 1) ++ [(m + 1, 0)]) ++ ((j, 0) :: topS y)).map fd) (rep 1 1 wl))
        (bot t)⟩ := by
  subst hn
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  refine Run.trans (Run.trans (Run.eq (cfg_lp 0 (by tbN) (by tbN))) (mstepN_g y m j p t)) ?_
  exact opR tz0_1 _ _ rfl (Run.eq (cfg_pp (by tbN) (by tbN)))

/-- The terms of pass N still to come: `∑ σ(m) σ(j)` over the later `m`. -/
def sumN : ℕ → ℕ → ℕ
  | _, 0 => 0
  | m, j + 1 => divSum (m + 2) (m + 1) * divSum (j + 1) j + sumN (m + 1) j

theorem okN (y m j n1 p : ℕ) : ∀ u ∈ [] ++ ((lowN n1 p ++ [(m, 0)]) ++ ((j, 0) :: topS y)), okS u := by
  intro u hu
  rw [List.nil_append] at hu
  rcases List.mem_append.mp hu with h | h
  · rcases List.mem_append.mp h with h | h
    · exact lowN_ok n1 p u h
    · rw [List.mem_singleton.mp h]; exact Or.inl rfl
  · rcases List.mem_cons.mp h with h | h
    · rw [h]; exact Or.inl rfl
    · exact topS_ok y u h

theorem prodN (y m j n1 p : ℕ) :
    prodS ([] ++ ((lowN n1 p ++ [(m, 0)]) ++ ((j, 0) :: topS y))) = 216 * (n1 + 1) ^ 4 * ((m + 1) * (j + 1)) := by
  rw [List.nil_append, prodS_append, prodS_append, prodS_lowN]
  simp only [prodS, topS]
  ring

/-- **Pass N from the end of the lists of one `m` to the end of the lists of the last `m`.** -/
theorem Nloop (y n1 p : ℕ) : ∀ j m t, m + j + 1 = n1 → 1 ≤ t →
    Run m128 ⟨qgl1, mkL ((Lc1 y j).cons 0) (rep 1 (m + 2) (fullR (lowN n1 (p + 1)) (bot t)))⟩
      ⟨qgl1, mkL ((Lc1 y 0).cons 0)
        (rep 1 (m + j + 2) (fullR (lowN n1 (p + 1)) (bot (t + 216 * (n1 + 1) ^ 4 * sumN m j))))⟩ := by
  intro j
  induction j with
  | zero =>
    intro m t _ _
    exact Run.eq (by simp [sumN])
  | succ j ih =>
    intro m t hn ht
    refine Run.trans (mstepN y m j n1 p t (by omega) ht) ?_
    have hc := cycle [] ((lowN n1 (p + 1) ++ [(m + 1, 0)]) ++ ((j, 0) :: topS y)) (okN y (m + 1) j n1 (p + 1)) t ht wl
    rw [prodN, List.nil_append] at hc
    refine Run.trans hc ?_
    obtain ⟨r, hr⟩ : ∃ r, divSum (j + 1) j = j + 1 + r :=
      ⟨divSum (j + 1) j - (j + 1), by have := divSum_ge (j + 1) j (dvd_refl _); omega⟩
    obtain ⟨r1, hr1⟩ : ∃ r1, divSum (m + 1 + 1) (m + 1) = m + 1 + 1 + r1 :=
      ⟨divSum (m + 1 + 1) (m + 1) - (m + 1 + 1), by have := divSum_ge (m + 1 + 1) (m + 1) (dvd_refl _); omega⟩
    have hp := pass_m y (lowN n1 (p + 1)) (lowN_ok n1 (p + 1)) j r (m + 1) r1
      (t + 216 * (n1 + 1) ^ 4 * ((m + 1 + 1) * (j + 1))) hr hr1 (by omega)
    refine Run.trans hp ?_
    have hi := ih (m + 1) (t + 216 * (n1 + 1) ^ 4 * ((m + 1 + 1) * (j + 1))
      + prodS (lowN n1 (p + 1)) * (m + 1 + 1) * 72 * r
      + prodS (lowN n1 (p + 1)) * 72 * (j + 1 + r) * r1) (by omega) (by omega)
    refine Run.trans hi (Run.eq ?_)
    have e1 : m + 1 + j = m + (j + 1) := by omega
    have e2 : t + 216 * (n1 + 1) ^ 4 * ((m + 1 + 1) * (j + 1))
        + prodS (lowN n1 (p + 1)) * (m + 1 + 1) * 72 * r
        + prodS (lowN n1 (p + 1)) * 72 * (j + 1 + r) * r1 + 216 * (n1 + 1) ^ 4 * sumN (m + 1) j
        = t + 216 * (n1 + 1) ^ 4 * sumN m (j + 1) := by
      rw [prodS_lowN]
      simp only [sumN]
      rw [show divSum (m + 2) (m + 1) = m + 1 + 1 + r1 from hr1, hr]
      ring
    rw [e2, e1]

/-- All terms of pass N: `∑ σ(m) σ(n - m)` for `n = j + 2`. -/
def totN (j : ℕ) : ℕ := divSum (j + 1) j + sumN 0 j

/-- **Pass N**, from its start to the end of the lists of the last `m`. -/
theorem passN (y j n1 p t : ℕ) (hn : j + 1 = n1) (ht : 1 ≤ t) :
    Run m128 (startN y j n1 (p + 1) t)
      ⟨qgl1, mkL ((Lc1 y 0).cons 0)
        (rep 1 (j + 2) (fullR (lowN n1 (p + 1)) (bot (t + 216 * (n1 + 1) ^ 4 * totN j))))⟩ := by
  unfold startN
  refine Run.trans (Run.trans (Run.eq (cfg_pp rfl ?_))
    (start3 (tl ((lowN n1 (p + 1) ++ [(0, 0)]) ++ ((j, 0) :: topS y)) t))) ?_
  · rw [← tl_cons]
    lb
  have hok : ∀ u ∈ ((lowN n1 (p + 1) ++ [(0, 0)]) ++ ((j, 0) :: topS y)) ++ [], okS u := by
    have h := okN y 0 j n1 (p + 1)
    rw [List.nil_append] at h
    rw [List.append_nil]
    exact h
  have hpn := prodN y 0 j n1 (p + 1)
  rw [List.nil_append] at hpn
  have hc := cycle ((lowN n1 (p + 1) ++ [(0, 0)]) ++ ((j, 0) :: topS y)) [] hok t ht wl
  rw [List.append_nil, hpn] at hc
  refine Run.trans (Run.trans (Run.eq (cfg_pp ?_ ?_)) hc) ?_
  · simp only [List.map, chainL, wl]
    lb
  · rw [← tl_cons]
    lb
  obtain ⟨r, hr⟩ : ∃ r, divSum (j + 1) j = j + 1 + r :=
    ⟨divSum (j + 1) j - (j + 1), by have := divSum_ge (j + 1) j (dvd_refl _); omega⟩
  have hp := pass_m y (lowN n1 (p + 1)) (lowN_ok n1 (p + 1)) j r 0 0
    (t + 216 * (n1 + 1) ^ 4 * ((0 + 1) * (j + 1))) hr (by rw [divSum_zero]) (by omega)
  refine Run.trans hp ?_
  have hi := Nloop y n1 p j 0 (t + 216 * (n1 + 1) ^ 4 * ((0 + 1) * (j + 1))
    + prodS (lowN n1 (p + 1)) * (0 + 1) * 72 * r
    + prodS (lowN n1 (p + 1)) * 72 * (j + 1 + r) * 0) (by omega) (by omega)
  refine Run.trans hi (Run.eq ?_)
  have e2 : t + 216 * (n1 + 1) ^ 4 * ((0 + 1) * (j + 1))
      + prodS (lowN n1 (p + 1)) * (0 + 1) * 72 * r
      + prodS (lowN n1 (p + 1)) * 72 * (j + 1 + r) * 0 + 216 * (n1 + 1) ^ 4 * sumN 0 j
      = t + 216 * (n1 + 1) ^ 4 * totN j := by
    rw [prodS_lowN]
    simp only [totN]
    rw [hr]
    ring
  rw [e2, Nat.zero_add]

end ConjectureMachines.LehmerTau
