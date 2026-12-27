/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.PassB
import FeitThompson.Roll

/-!
# The pair test

From the entry of the pair test with `x = k + 3` and `y = k + r + 5` the machine makes `D = gsum y x` by
the first Horner run and `N = gsum x y` by the second: the block `Z` has `D - 1` cells and there are
`N + 2` zeros between it and the last block. The free roll of `Z` then halts exactly if `D ∣ N`;
otherwise it ends in `q1`.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The register and the three pattern cells, seen from the right. -/
def patL (k r : ℕ) (X : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  (((regL k r X).cons 1).cons 1).cons 1

/-- From the entry of the pair test to the start of the free roll. -/
theorem pair_roll (k r : ℕ) (X : ListBlank (Fin 2)) :
    ∃ z, gsum (k + r + 5) (k + 3) = z + 2 ∧
      Run m97 (pairCfg k r X)
        (frcfg z (gsum (k + 3) (k + r + 5) + 2) ((patL k r X).cons 0) (rep 1 (k + 1) B0)) := by
  have hD : 2 ≤ gsum (k + r + 5) (k + 3) := by
    rw [gsum_succ_mul]
    have := Nat.mul_pos (show 0 < k + r + 5 by omega) (gsum_pos (k + r + 5) (show 1 ≤ k + 2 by omega))
    omega
  obtain ⟨z, hz⟩ : ∃ z, gsum (k + r + 5) (k + 3) = z + 2 := ⟨gsum (k + r + 5) (k + 3) - 2, by omega⟩
  refine ⟨z, hz, ?_⟩
  refine Run.trans (passA k r X) ?_
  have h1a := h1 (2 + r + k) (k + 1) (((regL k r X).cons 1).cons 0)
  rw [show 2 + r + k + 3 = k + r + 5 by omega, show k + 1 + 2 = k + 3 by omega, hz,
    show z + 2 + 2 = z + 4 by omega] at h1a
  refine Run.trans h1a ?_
  refine Run.trans (passB k r z (2 + r + k) X) ?_
  have h1b := h1 (0 + k) (2 + r + k + 1) (rep 1 (z + 1) ((patL k r X).cons 0))
  rw [show 0 + k + 3 = k + 3 by omega, show 2 + r + k + 1 + 2 = k + r + 5 by omega] at h1b
  refine Run.trans h1b ?_
  refine Run.trans (fr_entry z (patL k r X) _) (Run.eq ?_)
  unfold frcfg
  rw [show 0 + k + 1 = k + 1 by omega]

/-- If `D ∣ N` the machine reaches its halting cell. -/
theorem pair_hit (k r : ℕ) (X : ListBlank (Fin 2))
    (h : gsum (k + r + 5) (k + 3) ∣ gsum (k + 3) (k + r + 5)) :
    ∃ c, Run m97 (pairCfg k r X) c ∧ c.state = qP ∧ c.tape.head = 1 := by
  obtain ⟨z, hz, hrun⟩ := pair_roll k r X
  obtain ⟨q, hq⟩ := h
  rw [hz] at hq
  obtain ⟨c, hc, hn⟩ := fr_hit z (rep 0 (q * (z + 2)) ((patL k r X).cons 0)) (rep 1 k B0)
  refine ⟨c, Run.trans hrun (Run.trans ?_ hc), hn⟩
  have h2 := fr_laps z 0 (rep 1 (k + 1) B0) q ((patL k r X).cons 0)
  have e : 0 + 2 + q * (z + 2) = gsum (k + 3) (k + r + 5) + 2 := by rw [hq]; ring
  rw [e] at h2
  exact h2

/-- If `D ∤ N` the free roll ends in `q1`, one cell into the last block: behind the head that cell, a
zero, the right part of `Z` (`s + 1` cells), a zero, the left part of `Z` (`i` cells), `m + 1` zeros (at least three) and
the pattern cells. -/
theorem pair_miss (k r : ℕ) (X : ListBlank (Fin 2))
    (h : ¬ gsum (k + r + 5) (k + 3) ∣ gsum (k + 3) (k + r + 5)) :
    ∃ i s m, 2 ≤ m ∧ Run m97 (pairCfg k r X)
      ⟨qq1, Tape.mk' (((rep 1 (s + 1) ((rep 1 i (rep 0 (m + 1) (patL k r X))).cons 0)).cons 0).cons 1)
        (rep 1 k B0)⟩ := by
  obtain ⟨z, hz, hrun⟩ := pair_roll k r X
  have hlt0 : gsum (k + r + 5) (k + 3) < gsum (k + 3) (k + r + 5) :=
    gsum_lt_rep (by omega) (by omega)
  rw [hz] at h hlt0
  generalize gsum (k + 3) (k + r + 5) = N at h hrun hlt0
  have hmod : N % (z + 2) ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
  have hlt : N % (z + 2) < z + 2 := Nat.mod_lt _ (by omega)
  obtain ⟨s, hs⟩ : ∃ s, N % (z + 2) = s + 1 := ⟨N % (z + 2) - 1, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, z = i + s := ⟨z - s, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, N = (z + 2) * q + (s + 1) :=
    ⟨N / (z + 2), by rw [← hs]; exact (Nat.div_add_mod N (z + 2)).symm⟩
  subst hi
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have h0 : q = 0 := by omega
    subst h0
    omega
  have hm : 2 ≤ s + 1 + q * (i + s + 2) := by
    have := Nat.mul_le_mul_right (i + s + 2) hq1
    omega
  refine ⟨i, s, s + 1 + q * (i + s + 2), hm, ?_⟩
  refine Run.trans hrun ?_
  have h2 := fr_laps (i + s) (s + 1) (rep 1 (k + 1) B0) q ((patL k r X).cons 0)
  have e : s + 1 + 2 + q * (i + s + 2) = N + 2 := by rw [hq]; ring
  rw [e] at h2
  refine Run.trans h2 ?_
  refine Run.trans (fr_miss i s _ (rep 1 k B0)) (Run.eq ?_)
  rw [← rep_add, ← rep_succ' 0 (s + 1 + q * (i + s + 2))]

end ConjectureMachines.FeitThompson
