/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.Order

/-!
# The loop around the core

What the machine does between the tests: after the test of a composite number the block grows by one cell
(in the `x` phase `Rt` loses its last cell; when that was its only cell, the block takes two cells and the
`y` phase goes on with `y + 1`), after the test of a prime `y` the block is split, after the
test of a prime `x` the pair test starts, and after a pair test without a hit the cleanup erases the work
cells and comes back to the test. This file proves the six facts of `Loop`.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-! ## Sweeps and blank cells -/

theorem S_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qS, mkL (rep 1 k L) R⟩ = some ⟨qS, mkL L (rep 1 k R)⟩ := sweepL sS_1 k L R

theorem W3_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qW3, Tape.mk' L (rep 1 k R)⟩ = some ⟨qW3, Tape.mk' (rep 1 k L) R⟩ := sweepR sW3_1 k L R

theorem sp2_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qsp2, Tape.mk' L (rep 1 k R)⟩ = some ⟨qsp2, Tape.mk' (rep 1 k L) R⟩ := sweepR ssp2_1 k L R

theorem q1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qq1, Tape.mk' L (rep 1 k R)⟩ = some ⟨qq1, Tape.mk' (rep 1 k L) R⟩ := sweepR sq1_1 k L R

theorem q4_zeros (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m97 k ⟨qq4, mkL (rep 0 k L) R⟩ = some ⟨qq4, mkL L (rep 0 k R)⟩ := sweepL sq4_0 k L R

theorem rep_zero_B0 (n : ℕ) : rep 0 n B0 = B0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, B0_cons_zero]

theorem B0_cons2 : (B0.cons 0).cons 0 = B0 := by rw [B0_cons_zero, B0_cons_zero]

/-! ## After the test of a composite number -/

/-- `U` on the cell two left of the block, which has `b + 3` ones; the cell between holds `0`. -/
def ucfg (b : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qU, mkL Lc ((rep 1 (b + 3) (R.cons 0)).cons 0)⟩

/-- From the exit of the test of a composite number: the hole is filled and `U` looks at the cell two
left of the block. -/
theorem k_comp (j s : ℕ) (Lc R : ListBlank (Fin 2)) : Run1 m97 (kcomp j s Lc R) (ucfg (j + s) Lc R) := by
  unfold kcomp
  refine Run1.of_step (sK_0 _ _) ?_
  rw [rep_succ 1 j, mkL_cons]
  refine Run.step (sQ_1 _ _) ?_
  refine Run.sweep (S_ones j _ _) ?_
  rw [mkL_cons]
  refine Run.step (sS_0 _ _) ?_
  have e : rep 1 j (((rep 1 (s + 1) (R.cons 0)).cons 1).cons 1) =
      (rep 1 (j + s + 2) (R.cons 0)).cons 1 := by
    have h1 : ((rep 1 (s + 1) (R.cons 0)).cons 1).cons 1 = rep 1 (s + 3) (R.cons 0) := rfl
    have h2 : j + s + 2 + 1 = j + (s + 3) := by omega
    rw [h1, ← rep_add, ← rep_succ, h2]
  rw [e, mk'_cons]
  refine Run.step (ssp5_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (ssp6_1 _ _) (Run.eq ?_)
  rfl

/-- The cell two left of the block holds `0`: the block has grown by one cell. -/
theorem u_zero (b : ℕ) (X R : ListBlank (Fin 2)) : Run m97 (ucfg b (X.cons 0) R) (tcfg (b + 1) X R) := by
  unfold ucfg
  rw [mkL_cons]
  refine Run.step (sU_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sW_0 _ _) ?_
  have e : rep 1 (b + 3) (R.cons 0) = (rep 1 (b + 2) (R.cons 0)).cons 1 := rfl
  rw [e, mk'_cons]
  refine Run.step (ssp6_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sU_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sV_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sV3_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sV4_0 _ _) ?_
  refine Run.sweep (W3_ones (b + 2) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sW3_0 _ _) (Run.eq ?_)
  rw [← rep_succ' 1 (b + 2), rep_succ 1 (b + 2), mkL_cons]
  rfl

/-- `Rt` has at least two cells: its last cell is erased and the block has grown by one cell. -/
theorem u_one_more (b : ℕ) (Z R : ListBlank (Fin 2)) :
    Run m97 (ucfg b ((Z.cons 1).cons 1) R) (tcfg (b + 1) (Z.cons 1) R) := by
  refine Run.trans ?_ (u_zero b (Z.cons 1) R)
  unfold ucfg
  rw [mkL_cons]
  refine Run.step (sU_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sV_1 _ _) (Run.eq ?_)
  rw [mk'_cons, mkL_cons]

/-- `Rt` has one cell: it is erased and the block takes the two cells on its left. -/
theorem u_one_last (b : ℕ) (Z R : ListBlank (Fin 2)) :
    Run m97 (ucfg b ((Z.cons 0).cons 1) R) (tcfg (b + 2) Z R) := by
  unfold ucfg
  rw [mkL_cons]
  refine Run.step (sU_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sV_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sV3_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sV4_0 _ _) ?_
  refine Run.sweep (W3_ones (b + 3) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sW3_0 _ _) (Run.eq ?_)
  rw [← rep_succ' 1 (b + 3), rep_succ 1 (b + 3), mkL_cons]
  rfl

/-! ## After the test of a prime -/

/-- `Q2` on the cell two left of the block, which has `b + 3` ones; the cell between holds `0`. -/
def q2cfg (b : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qQ2, mkL Lc ((rep 1 (b + 3) (R.cons 0)).cons 0)⟩

theorem k_prime (b : ℕ) (Lc R : ListBlank (Fin 2)) : Run1 m97 (kprime b Lc R) (q2cfg b Lc R) := by
  unfold kprime
  refine Run1.of_step (sK_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sQ_0 _ _) (Run.eq ?_)
  rfl

/-- In the `x` phase: the last cell of `Rt` is erased and the pair test starts on the first cell of the
block. -/
theorem q2_pair (b : ℕ) (Y R : ListBlank (Fin 2)) :
    Run m97 (q2cfg b (Y.cons 1) R) ⟨qx2, Tape.mk' ((Y.cons 0).cons 0) (rep 1 (b + 3) (R.cons 0))⟩ := by
  unfold q2cfg
  rw [mkL_cons]
  refine Run.step (sQ2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sPT1_0 _ _) ?_
  exact Run.refl _

/-- In the `y` phase: the block of `t + 4` ones takes two more cells and is split into `Rt` (`t + 1`
cells), two zeros and `L` (three cells). -/
theorem q2_split (t : ℕ) (R' : ListBlank (Fin 2)) :
    Run m97 (q2cfg (t + 2) B0 (R'.cons 1)) (tcfg 1 (rep 1 (t + 1) B0) (R'.cons 1)) := by
  refine Run.trans ?_ (u_one_more 0 (rep 1 t B0) (R'.cons 1))
  unfold q2cfg
  rw [mkL_B0]
  refine Run.step (sQ2_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (ssp1_0 _ _) ?_
  refine Run.sweep (sp2_ones (t + 2 + 3) _ _) ?_
  rw [mk'_cons]
  refine Run.step (ssp2_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sq6_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sq7_0 _ _) ?_
  have e : rep 1 (t + 2 + 3) ((B0.cons 0).cons 1) = ((((rep 1 (t + 2) B0).cons 1).cons 1).cons 1).cons 1 := by
    rw [← rep_succ' 1 (t + 2 + 3), B0_cons_zero]
    rfl
  rw [e, mkL_cons]
  refine Run.step (sq8_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (ssp4_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (ssp5_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (ssp6_1 _ _) (Run.eq ?_)
  rfl

/-! ## The cleanup -/

/-- `q2` erases a block of ones from its last cell; everything on the right is blank. -/
theorem erase (n : ℕ) : ∀ L : ListBlank (Fin 2),
    Run m97 ⟨qq2, mkL (rep 1 (n + 1) (L.cons 0)) B0⟩ ⟨qq2, mkL L B0⟩ := by
  induction n with
  | zero =>
    intro L
    rw [rep_succ 1 0, mkL_cons]
    refine Run.step (sq2_1 _ _) ?_
    rw [rep_zero, mkL_cons, B0_cons_zero]
    refine Run.step (sq1_0 _ _) (Run.eq ?_)
    rw [B0_cons_zero]
  | succ n ih =>
    intro L
    rw [rep_succ 1 (n + 1), mkL_cons]
    refine Run.step (sq2_1 _ _) ?_
    rw [B0_cons_zero, rep_succ 1 n, mkL_cons]
    refine Run.step (sq1_1 _ _) ?_
    rw [mk'_B0]
    refine Run.step (sq1_0 _ _) ?_
    rw [B0_cons_zero, ← rep_succ 1 n]
    exact ih L

/-- The end of the cleanup: over the zeros to the three pattern cells; the middle one is erased, the cell
right of the block is set, and `D` stands on the cell before the last one of the block, which has one
cell more. -/
theorem clean_tail (n k r : ℕ) :
    Run m97 ⟨qq2, mkL (rep 0 (n + 1 + 1) (patL k r B0)) B0⟩
      (tcfgE (k + 2) (rep 1 (r + 1) B0) (BW [0, 0] B0)) := by
  rw [rep_succ 0 (n + 1), mkL_cons]
  refine Run.step (sq2_0 _ _) ?_
  rw [B0_cons_zero, rep_succ 0 n, mkL_cons]
  refine Run.step (sq3_0 _ _) ?_
  rw [B0_cons_zero]
  refine Run.sweep (q4_zeros n _ _) ?_
  rw [rep_zero_B0]
  unfold patL regL
  rw [mkL_cons]
  refine Run.step (sq4_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sq5_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sq6_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sq7_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sq8_0 _ _) (Run.eq ?_)
  have e2 : BW [0, 0] B0 = ((B0.cons 1).cons 0).cons 1 := by
    show (((B0.cons 0).cons 1).cons 0).cons 1 = _
    rw [B0_cons_zero]
  have e3 : ∀ W : ListBlank (Fin 2), rep 1 (k + 3) W = (rep 1 (k + 2) W).cons 1 := fun _ => rfl
  unfold tcfgE
  rw [e3, mkL_cons, B0_cons2, e2]

/-- The cleanup after a pair test without a hit. -/
theorem clean_run (k r i s m : ℕ) (hm : 2 ≤ m) :
    Run m97 (missCfg k r i s m) (tcfgE (k + 2) (rep 1 (r + 1) B0) (BW [0, 0] B0)) := by
  unfold missCfg
  refine Run.sweep (q1_ones k _ _) ?_
  rw [mk'_B0]
  refine Run.step (sq1_0 _ _) ?_
  rw [B0_cons_zero, ← rep_succ' 1 k]
  refine Run.trans (erase k _) ?_
  refine Run.trans (erase s _) ?_
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  cases i with
  | zero =>
    rw [rep_zero]
    exact clean_tail (n + 1) k r
  | succ i =>
    rw [rep_succ 0 (n + 2)]
    refine Run.trans (erase i _) ?_
    exact clean_tail n k r

/-! ## The six facts -/

theorem ycfg_eq (b : ℕ) : ycfg b = tcfg b B0 (BW [0, 0] B0) := by
  unfold ycfg tcfg tailR
  rw [B0_cons2]

theorem loop : Loop where
  ystep := by
    intro b hc
    obtain ⟨j, s, hjs, hrun⟩ := t_comp b hc B0 (BW [0, 0] B0) _ (Or.inl rfl)
    rw [ycfg_eq, ycfg_eq]
    subst hjs
    refine Run.trans_run1 hrun (Run1.trans_run (k_comp j s B0 _) ?_)
    have h := u_zero (j + s) B0 (BW [0, 0] B0)
    rw [B0_cons_zero] at h
    exact h
  ysplit := by
    intro t hp
    refine ⟨tcfg 1 (rep 1 (t + 1) B0) (BW [0, 0] B0), Or.inl rfl, ?_⟩
    rw [ycfg_eq]
    have h1 := t_prime (t + 2) hp B0 (BW [0, 0] B0) _ (Or.inl rfl)
    refine Run.trans_run1 h1 (Run1.trans_run (k_prime (t + 2) B0 _) ?_)
    exact q2_split t (((B0.cons 0).cons 1).cons 0)
  xcomp := by
    intro b t c hc hnp
    obtain ⟨j, s, hjs, hrun⟩ := t_comp b hnp (rep 1 (t + 1 + 1) B0) (BW [0, 0] B0) c hc
    subst hjs
    refine ⟨tcfg (j + s + 1) (rep 1 (t + 1) B0) (BW [0, 0] B0), Or.inl rfl, ?_⟩
    refine Run.trans_run1 hrun (Run1.trans_run (k_comp j s _ _) ?_)
    exact u_one_more (j + s) (rep 1 t B0) _
  xlast := by
    intro b c hc hnp
    obtain ⟨j, s, hjs, hrun⟩ := t_comp b hnp (rep 1 (0 + 1) B0) (BW [0, 0] B0) c hc
    subst hjs
    rw [ycfg_eq]
    refine Run.trans_run1 hrun (Run1.trans_run (k_comp j s _ _) ?_)
    have h := u_one_last (j + s) B0 (BW [0, 0] B0)
    rw [B0_cons_zero] at h
    exact h
  xprime := by
    intro k r c hc hp
    have h1 := t_prime (k + 1) hp (rep 1 (r + 1 + 1) B0) (BW [0, 0] B0) c hc
    refine Run.trans_run1 h1 (Run1.trans_run (k_prime (k + 1) _ _) ?_)
    have h := q2_pair (k + 1) (rep 1 (r + 1) B0) (BW [0, 0] B0)
    unfold pairCfg
    rw [B0_cons2]
    exact h
  clean := by
    intro k r i s m hm
    exact ⟨_, Or.inr ⟨by omega, rfl⟩, clean_run k r i s m hm⟩

end ConjectureMachines.FeitThompson
