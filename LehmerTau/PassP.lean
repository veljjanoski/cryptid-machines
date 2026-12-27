/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.Pass

/-!
# Pass P

Right of `F1` in pass P stand `N1` (radix 5), `N2` (radix 7) and the two pairs `Q1`, `Q2`, each two digits of
radix `j` and `m`. A run adds `2520 d e (m j)^2` cells; over the lists of one `m` this is
`2520 (m j)^2 σ(m) σ(j)`. The step of `m` moves the frames and flips the pairs.

Indices: `m` stands for the number `m + 1`, `j` for `j + 1`; `n = m + j + 2` stays fixed.
-/
namespace ConjectureMachines.LehmerTau

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The digits right of `F1` in pass P, lowest first: `Q2`, `Q1` (pairs), `N2`, `N1`. -/
def lowP (m j : ℕ) : List (ℕ × ℕ) := [(m, 0), (j, 0), (m, 0), (j, 0), (6, m + j), (4, m + j)]

theorem lowP_ok (m j : ℕ) (h : 2 ≤ m + j) : ∀ s ∈ lowP m j, okS s := by
  intro s hs
  simp only [lowP, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h)

/-- Equality of two half tapes after unfolding the digit lists. -/
macro "tb" : tactic =>
  `(tactic| ((try simp only [Lc1, chainL, fd, topL_eq, fullR, blockR, bot, topS, List.map, List.cons_append,
      List.nil_append, wl, lowP]); lb))

/-- The step of `m` in pass P, up to the start of the next run: `z0` on the separator left of the pairs. -/
theorem mstepP (y m j t : ℕ) (h : 1 ≤ m + j) (ht : 1 ≤ t) :
    Run m128 ⟨qgl1, mkL ((Lc1 y (j + 1)).cons 0) (rep 1 (m + 2) (fullR (lowP m (j + 1)) (bot t)))⟩
      ⟨qz0, Tape.mk' (chainL (([(6, m + 1 + j), (4, m + 1 + j), (m + 1, 0), (j, 0)] ++ topS y).map fd)
          (rep 1 1 wl))
        (fullR [(m + 1, 0), (j, 0), (m + 1, 0), (j, 0)] (bot t))⟩ := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
    refine Run.trans (Run.trans (Run.eq (cfg_lp 0 (by tb) (by tb))) (mstepP_c y b t)) ?_
    exact opR tz0_1 _ _ rfl (Run.eq (cfg_pp (by tb) (by tb)))
  · obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine Run.trans (Run.trans (Run.eq (cfg_lp 0 (by tb) (by tb))) (mstepP_b y a t)) ?_
      exact opR tz0_1 _ _ rfl (Run.eq (cfg_pp (by tb) (by tb)))
    · obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
      refine Run.trans (Run.trans (Run.eq (cfg_lp 0 (by tb) (by tb))) (mstepP_a y a b t)) ?_
      exact opR tz0_1 _ _ rfl (Run.eq (cfg_pp (by tb) (by tb)))

/-- The terms of pass P still to come: `∑ (m j)^2 σ(m) σ(j)` over the later `m`. -/
def sumP : ℕ → ℕ → ℕ
  | _, 0 => 0
  | m, j + 1 => (m + 2) ^ 2 * (j + 1) ^ 2 * (divSum (m + 2) (m + 1) * divSum (j + 1) j) + sumP (m + 1) j

/-- **Pass P from the end of the lists of one `m` to the end of the lists of the last `m`.** -/
theorem Ploop (y : ℕ) : ∀ j m t, 2 ≤ m + j → 1 ≤ t →
    Run m128 ⟨qgl1, mkL ((Lc1 y j).cons 0) (rep 1 (m + 2) (fullR (lowP m j) (bot t)))⟩
      ⟨qgl1, mkL ((Lc1 y 0).cons 0)
        (rep 1 (m + j + 2) (fullR (lowP (m + j) 0) (bot (t + 2520 * sumP m j))))⟩ := by
  intro j
  induction j with
  | zero =>
    intro m t _ _
    exact Run.eq (by simp [sumP])
  | succ j ih =>
    intro m t h ht
    refine Run.trans (mstepP y m j t (by omega) ht) ?_
    have hokQ : ∀ u ∈ [(m + 1, 0), (j, 0), (m + 1, 0), (j, 0)] ++
        ([(6, m + 1 + j), (4, m + 1 + j), (m + 1, 0), (j, 0)] ++ topS y), okS u := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h1
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl <;> exact Or.inl rfl
      · rcases List.mem_append.mp h1 with h2 | h2
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h2
          rcases h2 with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (by show 2 ≤ m + 1 + j; omega))
          · exact Or.inr (Or.inl (by show 2 ≤ m + 1 + j; omega))
          · exact Or.inl rfl
          · exact Or.inl rfl
        · exact topS_ok y u h2
    refine Run.trans (cycle _ _ hokQ t ht wl) ?_
    obtain ⟨r, hr⟩ : ∃ r, divSum (j + 1) j = j + 1 + r :=
      ⟨divSum (j + 1) j - (j + 1), by have := divSum_ge (j + 1) j (dvd_refl _); omega⟩
    obtain ⟨r1, hr1⟩ : ∃ r1, divSum (m + 1 + 1) (m + 1) = m + 1 + 1 + r1 :=
      ⟨divSum (m + 1 + 1) (m + 1) - (m + 1 + 1), by have := divSum_ge (m + 1 + 1) (m + 1) (dvd_refl _); omega⟩
    have hp := pass_m y (lowP (m + 1) j) (lowP_ok (m + 1) j (by omega)) j r (m + 1) r1 _ hr hr1
      (show 1 ≤ t + prodS ([(m + 1, 0), (j, 0), (m + 1, 0), (j, 0)] ++
        ([(6, m + 1 + j), (4, m + 1 + j), (m + 1, 0), (j, 0)] ++ topS y)) by omega)
    refine Run.trans hp ?_
    have hi := ih (m + 1) _ (by omega) (show 1 ≤ t + prodS ([(m + 1, 0), (j, 0), (m + 1, 0), (j, 0)] ++
        ([(6, m + 1 + j), (4, m + 1 + j), (m + 1, 0), (j, 0)] ++ topS y))
        + prodS (lowP (m + 1) j) * (m + 1 + 1) * 72 * r
        + prodS (lowP (m + 1) j) * 72 * (j + 1 + r) * r1 by omega)
    refine Run.trans hi (Run.eq ?_)
    have e1 : m + 1 + j = m + (j + 1) := by omega
    have e2 : t + prodS ([(m + 1, 0), (j, 0), (m + 1, 0), (j, 0)] ++
        ([(6, m + 1 + j), (4, m + 1 + j), (m + 1, 0), (j, 0)] ++ topS y))
        + prodS (lowP (m + 1) j) * (m + 1 + 1) * 72 * r
        + prodS (lowP (m + 1) j) * 72 * (j + 1 + r) * r1 + 2520 * sumP (m + 1) j
        = t + 2520 * sumP m (j + 1) := by
      simp only [sumP, prodS_append, prodS, topS, lowP]
      rw [show divSum (m + 2) (m + 1) = m + 1 + 1 + r1 from hr1, hr]
      ring
    rw [e2, e1]

/-- The start of a round for `n = j + 2`: `z0` on the wall's `0`; `F2` the frame of `n - 1`, `F1` the frame of
`1`, the pairs `(n - 1, 1)`, the pile one cell. `X = 1^23 H 1^(y + 3)`. -/
def startCfg (y j : ℕ) : Cfg ND 2 :=
  ⟨qz0, Tape.mk' (rep 1 1 B0)
    (rep 0 1 (rep 1 2 (fullR ((lowP 0 j ++ [(0, 0)]) ++ ((j, 0) :: topS y)) (bot 1))))⟩

/-- The start of a pass takes at least one step. -/
theorem start3_1 (R0 : ListBlank (Fin 2)) :
    Run1 m128 ⟨qz0, Tape.mk' (rep 1 1 B0) (rep 0 1 (rep 1 2 (rep 0 1 R0)))⟩
      ⟨qz0, Tape.mk' (rep 1 2 (rep 0 1 (rep 1 1 B0))) (rep 0 1 R0)⟩ := by
  refine Run1.of_step (c₁ := ⟨qz1, Tape.mk' (rep 0 1 (rep 1 1 B0)) (rep 1 2 (rep 0 1 R0))⟩) ?_ ?_
  · show step m128 ⟨qz0, Tape.mk' (rep 1 1 B0) ((rep 1 2 (rep 0 1 R0)).cons 0)⟩ = _
    rw [mk'_cons]
    exact stepR tz0_0 _ _
  · refine opR tz1_1 (rep 0 1 (rep 1 1 B0)) (rep 1 1 (rep 0 1 R0)) (cfg_pp (by lb) (by lb)) ?_
    refine swR tz0_1 1 (rep 1 1 (rep 0 1 (rep 1 1 B0))) (rep 0 1 R0) (cfg_pp (by lb) (by lb)) ?_
    exact Run.eq (cfg_pp (by lb) (by lb))

/-- All terms of pass P: `∑ (m (n - m))^2 σ(m) σ(n - m)` for `n = j + 2`. -/
def totP (j : ℕ) : ℕ := (j + 1) ^ 2 * divSum (j + 1) j + sumP 0 j

/-- **Pass P**, from the start of the round to the end of the lists of the last `m`. -/
theorem passP (y j : ℕ) (hj : 2 ≤ j) :
    Run1 m128 (startCfg y j)
      ⟨qgl1, mkL ((Lc1 y 0).cons 0) (rep 1 (j + 2) (fullR (lowP j 0) (bot (1 + 2520 * totP j))))⟩ := by
  have hlow := lowP_ok 0 j (by omega)
  have hok : ∀ u ∈ ((lowP 0 j ++ [(0, 0)]) ++ ((j, 0) :: topS y)) ++ [], okS u := by
    intro u hu
    rw [List.append_nil] at hu
    rcases List.mem_append.mp hu with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hlow u h
      · rw [List.mem_singleton.mp h]; exact Or.inl rfl
    · rcases List.mem_cons.mp h with h | h
      · rw [h]; exact Or.inl rfl
      · exact topS_ok y u h
  unfold startCfg
  refine Run1.trans_run (Run.trans_run1 (Run.eq (cfg_pp rfl ?_))
    (start3_1 (tl ((lowP 0 j ++ [(0, 0)]) ++ ((j, 0) :: topS y)) 1))) ?_
  · rw [← tl_cons]
    lb
  have hc := cycle ((lowP 0 j ++ [(0, 0)]) ++ ((j, 0) :: topS y)) [] hok 1 le_rfl wl
  refine Run.trans (Run.trans (Run.eq (cfg_pp ?_ ?_)) hc) ?_
  · simp only [List.map, chainL, wl]
    lb
  · rw [← tl_cons]
    lb
  rw [List.append_nil]
  obtain ⟨r, hr⟩ : ∃ r, divSum (j + 1) j = j + 1 + r :=
    ⟨divSum (j + 1) j - (j + 1), by have := divSum_ge (j + 1) j (dvd_refl _); omega⟩
  have hp := pass_m y (lowP 0 j) hlow j r 0 0 _ hr (by rw [divSum_zero])
    (show 1 ≤ 1 + prodS ((lowP 0 j ++ [(0, 0)]) ++ ((j, 0) :: topS y)) by omega)
  refine Run.trans hp ?_
  have hi := Ploop y j 0 _ (by omega)
    (show 1 ≤ 1 + prodS ((lowP 0 j ++ [(0, 0)]) ++ ((j, 0) :: topS y))
      + prodS (lowP 0 j) * (0 + 1) * 72 * r + prodS (lowP 0 j) * 72 * (j + 1 + r) * 0 by omega)
  refine Run.trans hi (Run.eq ?_)
  have e2 : 1 + prodS ((lowP 0 j ++ [(0, 0)]) ++ ((j, 0) :: topS y))
      + prodS (lowP 0 j) * (0 + 1) * 72 * r + prodS (lowP 0 j) * 72 * (j + 1 + r) * 0 + 2520 * sumP 0 j
      = 1 + 2520 * totP j := by
    simp only [totP, prodS_append, prodS, topS, lowP]
    rw [hr]
    ring
  rw [e2, Nat.zero_add]

theorem totP_pos (j : ℕ) : 1 ≤ totP j := by
  have h := divSum_ge (j + 1) j (dvd_refl _)
  have h2 : 1 ≤ (j + 1) ^ 2 * divSum (j + 1) j := Nat.mul_pos (by positivity) (by omega)
  unfold totP
  omega

/-- **The end of pass P.** The pairs take their end form, `q` is cleared, pile 1 is closed: `z0` stands on its
last cell, and the new pile (one cell) lies two zeros further right. `n = j + 2`, pile 1 has `p + 2` cells. -/
theorem endP (y j p : ℕ) (hj : 1 ≤ j) :
    Run m128 ⟨qgl1, mkL ((Lc1 y 0).cons 0) (rep 1 (j + 2) (fullR (lowP j 0) (bot (p + 2))))⟩
      ⟨qz0, Tape.mk' (rep 1 (p + 1) (rep 0 2 (rep 1 1 (rep 0 1 (rep 1 (j + 1) (rep 0 1 (rep 1 3 (rep 0 1
          (rep 1 (j + 1) (rep 0 1 (rep 1 1 (rep 0 1 (rep 1 (j + 1) (rep 0 1 (rep 1 6 (rep 0 1 (rep 1 (j + 1)
          (rep 0 1 (rep 1 1 (rep 0 1 (rep 1 2 (rep 0 1 (rep 1 1 (rep 0 1 (rep 1 (j + 1) (rep 0 1 (rep 1 1
          (rep 0 1 (topL y)))))))))))))))))))))))))))))
        (rep 1 1 (rep 0 2 (rep 1 1 B0)))⟩ := by
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  exact Run.trans (Run.trans (Run.eq (cfg_lp 0 (by tb) (by tb))) (pendP y b p)) (Run.eq (cfg_pp (by tb) rfl))

end ConjectureMachines.LehmerTau
