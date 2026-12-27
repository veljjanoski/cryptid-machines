/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.Go
import FeitThompson.NT

/-!
# The Horner loop

Tape `X 0 [E: e ones] 0 [R: r ones] 0…0 [B: b + 1 ones]`, blank right of `B`. The block `B` is a roller:
one lap moves it `b + 2` cells to the right and costs one cell of the counter `R`. When `R` is used up the
last cell of `E` is taken and `R` is filled again with all the zeros up to `B` but one. When `E` is empty too
the loop ends in state `d`, and the number of zeros in front of `B` is `gsum (b + 3) (e + 2) + 2`.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-! ## Sweeps -/

theorem g_zeros (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qg, Tape.mk' L (rep 0 k R)⟩ = some ⟨qg, Tape.mk' (rep 0 k L) R⟩ := sweepR sg_0 k L R

theorem b_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qb, Tape.mk' L (rep 1 k R)⟩ = some ⟨qb, Tape.mk' (rep 1 k L) R⟩ := sweepR sb_1 k L R

theorem c_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qc, Tape.mk' L (rep 1 k R)⟩ = some ⟨qc, Tape.mk' (rep 1 k L) R⟩ := sweepR sc_1 k L R

theorem r1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qr1, mkL (rep 1 k L) R⟩ = some ⟨qr1, mkL L (rep 1 k R)⟩ := sweepL sr1_1 k L R

theorem r3_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qr3, mkL (rep 1 k L) R⟩ = some ⟨qr3, mkL L (rep 1 k R)⟩ := sweepL sr3_1 k L R

theorem k1_zeros (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qk1, mkL (rep 0 k L) R⟩ = some ⟨qk1, mkL L (rep 0 k R)⟩ := sweepL sk1_0 k L R

theorem f2_zeros (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qf2, Tape.mk' L (rep 0 k R)⟩ = some ⟨qf2, Tape.mk' (rep 1 k L) R⟩ := sweepR sf2_0 k L R

/-! ## One lap of the roller -/

/-- One cell of the roller goes from its left part to its right part. -/
theorem roll_cell (i j : ℕ) (L : ListBlank (Fin 2)) :
    Run m97 ⟨qg, Tape.mk' L (rep 1 (i + 1 + 1) ((rep 1 j B0).cons 0))⟩
      ⟨qg, Tape.mk' (L.cons 0) (rep 1 (i + 1) ((rep 1 (j + 1) B0).cons 0))⟩ := by
  rw [rep_succ 1 (i + 1), mk'_cons]
  refine Run.step (sg_1 _ _) ?_
  refine Run.sweep (b_ones (i + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sb_0 _ _) ?_
  refine Run.sweep (c_ones j _ _) ?_
  rw [mk'_B0]
  refine Run.step (sc_0 _ _) ?_
  refine Run.sweep (r1_ones j _ _) ?_
  rw [mkL_cons]
  refine Run.step (sr1_0 _ _) ?_
  rw [rep_succ 1 i, mkL_cons]
  refine Run.step (sr2_1 _ _) ?_
  refine Run.sweep (r3_ones i _ _) ?_
  rw [mkL_cons]
  refine Run.step (sr3_0 _ _) (Run.eq ?_)
  rw [rep_succ' 1 i, rep_succ' 1 j]

/-- The whole roller (`i + 1` cells) goes over to the right, cell by cell. -/
theorem roll_part (i : ℕ) : ∀ (j : ℕ) (L : ListBlank (Fin 2)),
    Run m97 ⟨qg, Tape.mk' L (rep 1 (i + 1) ((rep 1 j B0).cons 0))⟩
      ⟨qr2, ⟨0, rep 0 i L, (rep 1 (j + i + 1) B0).cons 0⟩⟩ := by
  induction i with
  | zero =>
    intro j L
    rw [rep_succ 1 0, rep_zero, mk'_cons]
    refine Run.step (sg_1 _ _) ?_
    rw [mk'_cons]
    refine Run.step (sb_0 _ _) ?_
    refine Run.sweep (c_ones j _ _) ?_
    rw [mk'_B0]
    refine Run.step (sc_0 _ _) ?_
    refine Run.sweep (r1_ones j _ _) ?_
    rw [mkL_cons]
    refine Run.step (sr1_0 _ _) ?_
    rw [mkL_cons]
    have e : rep 1 (j + 0 + 1) B0 = rep 1 j (B0.cons 1) := rep_succ' 1 j B0
    rw [e]
    exact Run.refl _
  | succ i ih =>
    intro j L
    refine Run.trans (roll_cell i j L) ?_
    refine Run.trans (ih (j + 1) (L.cons 0)) (Run.eq ?_)
    rw [rep_succ' 0 i L, show j + (i + 1) + 1 = j + 1 + i + 1 by omega]

/-! ## Laps, refills and the exit -/

/-- `g` on the first cell of the roller (`b + 1` ones, blank tape after it); left of it `m` zeros, the
counter (`r` ones), a zero, and `X`. -/
def gcfg (b m r : ℕ) (X : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qg, Tape.mk' (rep 0 m (rep 1 r (X.cons 0))) (rep 1 (b + 1) B0)⟩

theorem zeros_join (m b : ℕ) (Y : ListBlank (Fin 2)) :
    rep 0 m (rep 0 b ((Y.cons 0).cons 0)) = rep 0 (m + b + 2) Y := by
  rw [show m + b + 2 = m + (b + 1 + 1) by omega, rep_add, rep_succ' 0 (b + 1), rep_succ' 0 b]

/-- A lap up to the moment the counter has lost a cell: `k2` looks at the next cell of the counter. -/
theorem lap_k2 (b m r : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 (gcfg b m (r + 1) X)
      ⟨qk2, mkL (rep 1 r (X.cons 0)) (rep 0 (m + b + 3) (rep 1 (b + 1) B0))⟩ := by
  unfold gcfg
  have h := roll_part b 0 (rep 0 m (rep 1 (r + 1) (X.cons 0)))
  rw [rep_zero, B0_cons_zero] at h
  refine Run.trans h ?_
  refine Run.step (sr2_0 _ _) ?_
  refine Run.sweep (k1_zeros b _ _) ?_
  refine Run.sweep (k1_zeros m _ _) ?_
  rw [rep_succ 1 r, mkL_cons]
  refine Run.step (sk1_1 _ _) (Run.eq ?_)
  have e : rep 1 (0 + b + 1) B0 = rep 1 (b + 1) B0 := by rw [Nat.zero_add]
  rw [e, zeros_join]
  rfl

/-- A lap that leaves the counter non-empty. -/
theorem lap (b m r : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 (gcfg b m (r + 1 + 1) X) (gcfg b (m + b + 3) (r + 1) X) := by
  refine Run.trans (lap_k2 b m (r + 1) X) ?_
  rw [rep_succ 1 r, mkL_cons]
  refine Run.step (sk2_1 _ _) ?_
  refine Run.sweep (g_zeros (m + b + 3) _ _) (Run.eq ?_)
  rfl

theorem laps (b : ℕ) (X : ListBlank (Fin 2)) (k : ℕ) : ∀ m r,
    Run m97 (gcfg b m (r + 1 + k) X) (gcfg b (m + k * (b + 3)) (r + 1) X) := by
  induction k with
  | zero => intro m r; exact Run.eq (by simp)
  | succ k ih =>
    intro m r
    have h := lap b m (r + k) X
    rw [show r + k + 1 + 1 = r + 1 + (k + 1) by omega] at h
    refine Run.trans h ?_
    have h2 := ih (m + b + 3) r
    rw [show r + 1 + k = r + k + 1 by omega] at h2
    refine Run.trans h2 (Run.eq ?_)
    rw [show m + b + 3 + k * (b + 3) = m + (k + 1) * (b + 3) by ring]

/-- The last lap of a phase: the counter is used up, a cell of `E` is taken and the counter is filled. -/
theorem refill (b m e : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 (gcfg b m 1 (rep 1 (e + 1) X)) (gcfg b 1 (m + b + 3) (rep 1 e X)) := by
  refine Run.trans (lap_k2 b m 0 _) ?_
  rw [rep_zero, mkL_cons]
  refine Run.step (sk2_0 _ _) ?_
  rw [rep_succ 1 e, mkL_cons]
  refine Run.step (st_1 _ _) ?_
  have e1 : (rep 0 (m + b + 3) (rep 1 (b + 1) B0)).cons 0 = rep 0 (m + b + 3 + 1) (rep 1 (b + 1) B0) := rfl
  rw [e1]
  refine Run.sweep (f2_zeros (m + b + 3 + 1) _ _) ?_
  rw [rep_succ 1 b, mk'_cons]
  refine Run.step (sf2_1 _ _) ?_
  rw [rep_succ 1 (m + b + 3), mkL_cons]
  refine Run.step (sf3_1 _ _) (Run.eq ?_)
  rfl

/-- A whole phase. -/
theorem phase (b r e : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 (gcfg b 1 (r + 1) (rep 1 (e + 1) X)) (gcfg b 1 ((b + 3) * (r + 1) + 1) (rep 1 e X)) := by
  have h := laps b (rep 1 (e + 1) X) r 1 0
  rw [show 0 + 1 + r = r + 1 by omega] at h
  refine Run.trans h ?_
  refine Run.trans (refill b _ e X) (Run.eq ?_)
  rw [show 1 + r * (b + 3) + b + 3 = (b + 3) * (r + 1) + 1 by ring]

theorem phases (b : ℕ) (X : ListBlank (Fin 2)) (e : ℕ) : ∀ i,
    Run m97 (gcfg b 1 (gsum (b + 3) (i + 1)) (rep 1 e X)) (gcfg b 1 (gsum (b + 3) (i + 1 + e)) X) := by
  induction e with
  | zero => intro i; exact Run.refl _
  | succ e ih =>
    intro i
    obtain ⟨r, hr⟩ : ∃ r, gsum (b + 3) (i + 1) = r + 1 :=
      ⟨gsum (b + 3) (i + 1) - 1, by have := gsum_pos (b + 3) (show 1 ≤ i + 1 by omega); omega⟩
    rw [hr]
    refine Run.trans (phase b r e X) ?_
    rw [← hr, ← gsum_succ_mul]
    refine Run.trans (ih (i + 1)) (Run.eq ?_)
    rw [show i + 1 + 1 + e = i + 1 + (e + 1) by omega]

/-- **The Horner loop.** From `g` on the first cell of the roller, with the seed (one cell) and `E` (`e`
ones) on its left, to `d`: the roller stands `gsum (b + 3) (e + 2) + 2` zeros to the right of `d`. -/
theorem h1 (b e : ℕ) (X : ListBlank (Fin 2)) :
    Run m97 (gcfg b 1 1 (rep 1 e (X.cons 0)))
      ⟨qd, mkL X (rep 0 (gsum (b + 3) (e + 2) + 2) (rep 1 (b + 1) B0))⟩ := by
  have h := phases b (X.cons 0) e 0
  rw [show gsum (b + 3) (0 + 1) = 1 by simp [gsum]] at h
  refine Run.trans h ?_
  obtain ⟨r, hr⟩ : ∃ r, gsum (b + 3) (0 + 1 + e) = r + 1 :=
    ⟨gsum (b + 3) (0 + 1 + e) - 1, by have := gsum_pos (b + 3) (show 1 ≤ 0 + 1 + e by omega); omega⟩
  rw [hr]
  have h2 := laps b (X.cons 0) r 1 0
  rw [show 0 + 1 + r = r + 1 by omega] at h2
  refine Run.trans h2 ?_
  refine Run.trans (lap_k2 b _ 0 _) ?_
  rw [rep_zero, mkL_cons]
  refine Run.step (sk2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (st_0 _ _) (Run.eq ?_)
  have e2 : gsum (b + 3) (e + 2) = (b + 3) * (r + 1) + 1 := by
    rw [← hr, show e + 2 = 0 + 1 + e + 1 by omega, gsum_succ_mul]
  rw [e2, show (b + 3) * (r + 1) + 1 + 2 = (1 + r * (b + 3) + b + 3) + 1 + 1 by ring]
  rfl

end ConjectureMachines.FeitThompson
