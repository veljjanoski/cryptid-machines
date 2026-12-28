/-
Copyright (c) 2026 Daniel Veljjanoski. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Daniel Veljjanoski
-/
import BrocardPrimes.Table
import BrocardPrimes.NT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The 27-state machine: what it does with one number

Tape between two tests, the head in state `D` on the last `1` of the block:

    0 0 [1^m] 0 g1 g2 y0 y1 y2 ...

The block is the number `m`; left of it the tape is blank. Right of it: the separator `0`, two flag
cells `g1 g2` and the zone. At this moment `g1 = 0`, and `g2 = 1` exactly if `m - 1` is a prime. The
zone holds the count: `k` ones from `y0` on, if `k` primes have been seen since the last square of a
prime; from `y4` on there may be older ones (`b` of them, the junk), which the count joins when it gets
there. So the zone is `1^k 0^(4-k) 1^b` for `k < 4` and `1^(k+b)` for `k ≥ 4`, and `y0 .. y3` are all
`1` exactly if `k ≥ 4`.

The test (the core, `Core12/Core.lean`) ends with `K` reading a `0`, the hole, on cell `j`, where
`j + 1` is the largest proper divisor of the number.

* `K : 0 → 1 L V` fills the hole. `V` looks one cell left.
  * a `1` (`j ≥ 1`): `V` clears it (the anchor), `Y` runs right to the separator, `FL` (`FL2`) counts
    the exit in the flags: the first one sets `g1`, a later one sets `g2`. `T Z` run back to the anchor,
    and `K : 1 → 1 R D` starts the round of the divisor `j`: the core goes on and finds the next lower
    divisor.
  * a `0` (`j = 0`, the divisor `1`): the last exit. `AP` runs right to the separator, `P1` and `Q`
    read and clear the flags.
* `g1 = 0`, a prime: `E` (reading `0`: this cell is the machine's, not the core's) sets `g2`, `W` runs
  right over the ones of the zone and writes a `1` on the first `0`, `R` runs back, `D` goes home.
* `g1 = 1`, `g2 = 0`, the square of a prime: `S1 S2 S3 S4` walk `y0 .. y3` and clear them; a `0` there
  halts the machine.
* `g1 = 1`, `g2 = 1`, any other number: `Q : 1 → 0 L D`, home.

`g2 = 1` at the last exit of a composite number means: more than one divisor between `1` and the
number, or the number before was a prime. The second case never meets the square of a prime from `9`
on, because the number before such a square is not a prime.
-/

namespace ConjectureMachines.BrocardPrimes

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-! ### Scans -/

theorem Y_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m27 k ⟨qY, Tape.mk' L (rep 1 k R)⟩ = some ⟨qY, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sY_1 k L R

theorem AP_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m27 k ⟨qAP, Tape.mk' L (rep 1 k R)⟩ = some ⟨qAP, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sAP_1 k L R

theorem W_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m27 k ⟨qW, Tape.mk' L (rep 1 k R)⟩ = some ⟨qW, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sW_1 k L R

theorem Z_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m27 k ⟨qZ, mkL (rep 1 k L) R⟩ = some ⟨qZ, mkL L (rep 1 k R)⟩ :=
  sweepL sZ_1 k L R

theorem R_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m27 k ⟨qR, mkL (rep 1 k L) R⟩ = some ⟨qR, mkL L (rep 1 k R)⟩ :=
  sweepL sR_1 k L R

theorem D_zeros (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps m27 k ⟨qD, mkL (rep 0 k L) R⟩ = some ⟨qD, mkL L (rep 0 k R)⟩ :=
  sweepL sD_0 k L R

/-- `FL2` writes a `1` and steps left, whatever it reads. -/
theorem sFL2 (a : Fin 2) (L R : ListBlank (Fin 2)) :
    step m27 ⟨qFL2, ⟨a, L, R⟩⟩ = some ⟨qT, mkL L (R.cons 1)⟩ := by
  fin_cases a
  · exact sFL2_0 L R
  · exact sFL2_1 L R

/-! ### The exits of the divisor search -/

/-- The last exit (`K` on the blank left of the block, `s + 1` ones on its right): `K` fills the cell,
`V` reads the blank left of it, `AP` runs right over the `s + 2` ones and steps over the separator.
`P1` is on the first flag cell. -/
theorem final_exit (s : ℕ) (R : ListBlank (Fin 2)) :
    Run1 m27 (core.exitCfg 0 s B0 R) ⟨qP1, Tape.mk' ((rep 1 (s + 2) B0).cons 0) R⟩ := by
  unfold Core.exitCfg
  rw [rep_zero 1 (B0.cons 0), B0_cons_zero]
  refine Run1.of_step (sK_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (sV_0 _ _) ?_
  rw [B0_cons_zero, ← rep_succ 1 (s + 1) (R.cons 0)]
  refine Run.sweep (AP_ones (s + 1 + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sAP_0 _ _) ?_
  exact Run.eq rfl

/-- An earlier exit (`K` on a hole inside the block, `j + 1` ones on its left, `s + 1` on its right):
`K` fills the hole, `V` clears the cell left of it, `Y` runs right over `s + 2` ones and steps over the
separator. `FL` is on the first flag cell. -/
theorem mid_to_flags (j s : ℕ) (R : ListBlank (Fin 2)) :
    Run1 m27 (core.exitCfg (j + 1) s B0 R)
      ⟨qFL, Tape.mk' ((rep 1 (s + 2) ((rep 1 j B0).cons 0)).cons 0) R⟩ := by
  unfold Core.exitCfg
  rw [B0_cons_zero]
  refine Run1.of_step (sK_0 _ _) ?_
  rw [rep_succ 1 j B0, mkL_cons]
  refine Run.step (sV_1 _ _) ?_
  rw [← rep_succ 1 (s + 1) (R.cons 0)]
  refine Run.sweep (Y_ones (s + 1 + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sY_0 _ _) ?_
  exact Run.eq rfl

/-- `T` on the separator, `s + 2` ones, the anchor and `j` ones on its left: `Z` runs back to the
anchor, `K` steps over the next cell, and `D` is at the round start of the divisor `j`. -/
theorem back (j s : ℕ) (R : ListBlank (Fin 2)) :
    Run m27 ⟨qT, ⟨0, rep 1 (s + 2) ((rep 1 j B0).cons 0), R⟩⟩ (core.roundCfg j 0 s B0 R) := by
  refine Run.step (sT_0 _ _) ?_
  refine Run.sweep (Z_ones (s + 2) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ_0 _ _) ?_
  rw [rep_succ 1 (s + 1) (R.cons 0), mk'_cons]
  refine Run.step (sK_1 _ _) ?_
  rw [rep_succ 1 s (R.cons 0), mk'_cons]
  unfold Core.roundCfg Core.ctr
  rw [B0_cons_zero]
  exact Run.eq rfl

/-- The first earlier exit: the flags go from `0 g2` to `1 g2`. -/
theorem flag_first (j s : ℕ) (g2 : Fin 2) (X : ListBlank (Fin 2)) :
    Run m27 ⟨qFL, Tape.mk' ((rep 1 (s + 2) ((rep 1 j B0).cons 0)).cons 0) ((X.cons g2).cons 0)⟩
      (core.roundCfg j 0 s B0 ((X.cons g2).cons 1)) := by
  rw [mk'_cons]
  refine Run.step (sFL_0 _ _) ?_
  rw [mkL_cons]
  exact back j s _

/-- A later earlier exit: the flags go from `1 g2` to `1 1`. -/
theorem flag_more (j s : ℕ) (g2 : Fin 2) (X : ListBlank (Fin 2)) :
    Run m27 ⟨qFL, Tape.mk' ((rep 1 (s + 2) ((rep 1 j B0).cons 0)).cons 0) ((X.cons g2).cons 1)⟩
      (core.roundCfg j 0 s B0 ((X.cons 1).cons 1)) := by
  rw [mk'_cons]
  refine Run.step (sFL_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sFL2 g2 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sT_1 _ _) ?_
  rw [mkL_cons]
  exact back j s _

theorem mid_first (j s : ℕ) (g2 : Fin 2) (X : ListBlank (Fin 2)) :
    Run1 m27 (core.exitCfg (j + 1) s B0 ((X.cons g2).cons 0))
      (core.roundCfg j 0 s B0 ((X.cons g2).cons 1)) :=
  Run1.trans_run (mid_to_flags j s _) (flag_first j s g2 X)

theorem mid_more (j s : ℕ) (g2 : Fin 2) (X : ListBlank (Fin 2)) :
    Run1 m27 (core.exitCfg (j + 1) s B0 ((X.cons g2).cons 1))
      (core.roundCfg j 0 s B0 ((X.cons 1).cons 1)) :=
  Run1.trans_run (mid_to_flags j s _) (flag_more j s g2 X)

/-- With the flags at `1 1`, all the remaining exits: from a round start of the divisor `e + 1` on a
block of `e + t + 2` ones to `P1` on the first flag cell, the block solid (`e + t + 3` ones) and the
flags still `1 1`. -/
theorem exits_sat (X : ListBlank (Fin 2)) : ∀ e a b t : ℕ, a + b = e →
    Run m27 (core.roundCfg a b t B0 ((X.cons 1).cons 1))
      ⟨qP1, Tape.mk' ((rep 1 (e + t + 3) B0).cons 0) ((X.cons 1).cons 1)⟩ := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro a b t hab
    obtain ⟨j, hj, -, -, hrun⟩ := core.rounds e a b t B0 ((X.cons 1).cons 1) hab
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have h := final_exit (e + t + 1 - 0) ((X.cons 1).cons 1)
      have hs : e + t + 1 - 0 + 2 = e + t + 3 := by omega
      rw [hs] at h
      exact Run.trans hrun h.run
    · obtain ⟨j1, rfl⟩ : ∃ j1, j = j1 + 1 := ⟨j - 1, by omega⟩
      have h1 := mid_more j1 (e + t + 1 - (j1 + 1)) 1 X
      have h2 := ih j1 (by omega) j1 0 (e + t + 1 - (j1 + 1)) (by omega)
      have hs : j1 + (e + t + 1 - (j1 + 1)) + 3 = e + t + 3 := by omega
      rw [hs] at h2
      exact Run.trans hrun (Run.trans h1.run h2)

/-! ### The zone and the test entry -/

/-- The zone for the count `k` with `b` cells of junk: `1^k 0^(4-k) 1^b`, then blank. For `k ≥ 4` this
is `1^(k+b)`. -/
def zone (k b : ℕ) : ListBlank (Fin 2) := rep 1 k (rep 0 (4 - k) (rep 1 b B0))

/-- The second flag when the test of `m` begins: `1` if `m - 1` is a prime. -/
def gp (m : ℕ) : Fin 2 := if (m - 1).Prime then 1 else 0

theorem gp_succ_of_prime {m : ℕ} (hp : m.Prime) : gp (m + 1) = 1 := by
  unfold gp
  rw [Nat.add_sub_cancel]
  simp only [hp, ↓reduceIte]

theorem gp_succ_of_not_prime {m : ℕ} (hp : ¬ m.Prime) : gp (m + 1) = 0 := by
  unfold gp
  rw [Nat.add_sub_cancel]
  simp only [hp, ↓reduceIte]

/-- `D` on the last `1` of the block of `m` ones, blank on its left; on its right the separator, the
first flag `0`, the second flag `g2` and the zone `Z`. -/
def entryG (m : ℕ) (g2 : Fin 2) (Z : ListBlank (Fin 2)) : Cfg 27 2 :=
  ⟨qD, ⟨1, rep 1 (m - 1) B0, ((Z.cons g2).cons 0).cons 0⟩⟩

/-- The test of `m` begins, with the count `k` and `b` cells of junk. -/
def entry (m k b : ℕ) : Cfg 27 2 := entryG m (gp m) (zone k b)

theorem entryG_round (b : ℕ) (g2 : Fin 2) (Z : ListBlank (Fin 2)) :
    entryG (b + 2) g2 Z = core.roundCfg 0 b 0 B0 ((Z.cons g2).cons 0) := by
  rw [core.roundCfg_entry, B0_cons_zero, B0_cons_zero]
  rfl

/-- The first `0` of the zone, where the next prime is written. -/
theorem zone_fill (k b : ℕ) : ∃ (c : ℕ) (J : ListBlank (Fin 2)),
    zone k b = rep 1 c (J.cons 0) ∧ zone (k + 1) b = rep 1 (c + 1) J := by
  by_cases hk : k < 4
  · refine ⟨k, rep 0 (3 - k) (rep 1 b B0), ?_, ?_⟩
    · unfold zone
      have e : 4 - k = (3 - k) + 1 := by omega
      rw [e]
      rfl
    · unfold zone
      have e : 4 - (k + 1) = 3 - k := by omega
      rw [e]
  · refine ⟨k + b, B0, ?_, ?_⟩
    · unfold zone
      have e : 4 - k = 0 := by omega
      rw [e, B0_cons_zero, rep_add 1 k b B0]
      rfl
    · unfold zone
      have e : 4 - (k + 1) = 0 := by omega
      have e2 : k + b + 1 = k + 1 + b := by omega
      rw [e, e2, rep_add 1 (k + 1) b B0]
      rfl

/-! ### After the last exit -/

/-- A prime (flags `0 0`): `g2` is set and the count goes up by one. The block has `n + 1` ones, so the
next number is `n + 1`. -/
theorem prime_act (n k b : ℕ) :
    Run m27 ⟨qP1, Tape.mk' ((rep 1 (n + 1) B0).cons 0) (((zone k b).cons 0).cons 0)⟩
      (entryG (n + 1) 1 (zone (k + 1) b)) := by
  obtain ⟨c, J, hz, hz'⟩ := zone_fill k b
  rw [hz, hz', mk'_cons]
  refine Run.step (sP1_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sE_0 _ _) ?_
  refine Run.sweep (W_ones c _ _) ?_
  rw [mk'_cons]
  refine Run.step (sW_0 _ _) ?_
  rw [← rep_succ' 1 c (((rep 1 (n + 1) B0).cons 0).cons 0)]
  refine Run.sweep (R_ones (c + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sR_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sD_0 _ _) ?_
  rw [rep_succ 1 n B0, mkL_cons, ← rep_succ' 1 (c + 1) J]
  exact Run.eq rfl

/-- Any other number (flags `1 1`): the flags are cleared, nothing else changes. -/
theorem other_act (n : ℕ) (Z : ListBlank (Fin 2)) :
    Run m27 ⟨qP1, Tape.mk' ((rep 1 (n + 1) B0).cons 0) ((Z.cons 1).cons 1)⟩ (entryG (n + 1) 0 Z) := by
  rw [mk'_cons]
  refine Run.step (sP1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sQ_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sD_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sD_0 _ _) ?_
  rw [rep_succ 1 n B0, mkL_cons]
  exact Run.eq rfl

/-- The square of a prime (flags `1 0`): `S1` is on the first cell of the zone. -/
theorem square_to_S1 (n : ℕ) (Zn : ListBlank (Fin 2)) :
    Run m27 ⟨qP1, Tape.mk' ((rep 1 (n + 1) B0).cons 0) ((Zn.cons 0).cons 1)⟩
      ⟨qS1, Tape.mk' ((((rep 1 (n + 1) B0).cons 0).cons 0).cons 0) Zn⟩ := by
  rw [mk'_cons]
  refine Run.step (sP1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sQ_0 _ _) ?_
  exact Run.refl _

/-- The square of a prime with the count `k + 4`: the four cells are cleared, the count is `0`, and
what was counted beyond four stays as junk. -/
theorem square_pass (n k b : ℕ) :
    Run m27 ⟨qP1, Tape.mk' ((rep 1 (n + 1) B0).cons 0) (((zone (k + 4) b).cons 0).cons 1)⟩
      (entryG (n + 1) 0 (zone 0 (k + b))) := by
  refine Run.trans (square_to_S1 n _) ?_
  have ez : zone (k + 4) b = ((((rep 1 k (rep 1 b B0)).cons 1).cons 1).cons 1).cons 1 := by
    unfold zone
    have e : 4 - (k + 4) = 0 := by omega
    rw [e]
    rfl
  have ez0 : zone 0 (k + b) = rep 0 4 (rep 1 k (rep 1 b B0)) := by
    unfold zone
    rw [rep_add 1 k b B0]
    rfl
  rw [ez, ez0, mk'_cons]
  refine Run.step (sS1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sS2_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sS3_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sS4_1 _ _) ?_
  have e : ((((((rep 1 (n + 1) B0).cons 0).cons 0).cons 0).cons 0).cons 0).cons 0 =
      rep 0 6 (rep 1 (n + 1) B0) := rfl
  rw [e]
  refine Run.sweep (D_zeros 6 _ _) ?_
  rw [rep_succ 1 n B0, mkL_cons]
  exact Run.eq rfl

/-- The square of a prime with a count below four: the machine halts. -/
theorem square_halt (n k b : ℕ) (hk : k < 4) :
    ∃ c, Run m27 ⟨qP1, Tape.mk' ((rep 1 (n + 1) B0).cons 0) (((zone k b).cons 0).cons 1)⟩ c ∧
      step m27 c = none := by
  have h0 := square_to_S1 n (zone k b)
  interval_cases k
  · have ez : zone 0 b = ((((rep 1 b B0).cons 0).cons 0).cons 0).cons 0 := rfl
    rw [ez] at h0
    refine ⟨⟨qS1, ⟨0, (((rep 1 (n + 1) B0).cons 0).cons 0).cons 0,
      (((rep 1 b B0).cons 0).cons 0).cons 0⟩⟩, Run.trans h0 ?_, sS1_0 _ _⟩
    rw [mk'_cons]
    exact Run.refl _
  · have ez : zone 1 b = ((((rep 1 b B0).cons 0).cons 0).cons 0).cons 1 := rfl
    rw [ez] at h0
    refine ⟨⟨qS2, ⟨0, ((((rep 1 (n + 1) B0).cons 0).cons 0).cons 0).cons 0,
      ((rep 1 b B0).cons 0).cons 0⟩⟩, Run.trans h0 ?_, sS2_0 _ _⟩
    rw [mk'_cons]
    refine Run.step (sS1_1 _ _) ?_
    rw [mk'_cons]
    exact Run.refl _
  · have ez : zone 2 b = ((((rep 1 b B0).cons 0).cons 0).cons 1).cons 1 := rfl
    rw [ez] at h0
    refine ⟨⟨qS3, ⟨0, (((((rep 1 (n + 1) B0).cons 0).cons 0).cons 0).cons 0).cons 0,
      (rep 1 b B0).cons 0⟩⟩, Run.trans h0 ?_, sS3_0 _ _⟩
    rw [mk'_cons]
    refine Run.step (sS1_1 _ _) ?_
    rw [mk'_cons]
    refine Run.step (sS2_1 _ _) ?_
    rw [mk'_cons]
    exact Run.refl _
  · have ez : zone 3 b = ((((rep 1 b B0).cons 0).cons 1).cons 1).cons 1 := rfl
    rw [ez] at h0
    refine ⟨⟨qS4, ⟨0, ((((((rep 1 (n + 1) B0).cons 0).cons 0).cons 0).cons 0).cons 0).cons 0,
      rep 1 b B0⟩⟩, Run.trans h0 ?_, sS4_0 _ _⟩
    rw [mk'_cons]
    refine Run.step (sS1_1 _ _) ?_
    rw [mk'_cons]
    refine Run.step (sS2_1 _ _) ?_
    rw [mk'_cons]
    refine Run.step (sS3_1 _ _) ?_
    rw [mk'_cons]
    exact Run.refl _

/-! ### One number -/

/-- A prime, from `4` on: the count goes up by one. -/
theorem num_prime (b k j : ℕ) (hp : (b + 2).Prime) (h4 : 2 ≤ b) :
    Run1 m27 (entry (b + 2) k j) (entry (b + 3) (k + 1) j) := by
  have hnp : ¬ (b + 2 - 1).Prime := not_prime_pred hp (by omega)
  have hg : gp (b + 2) = 0 := gp_succ_of_not_prime (m := b + 1) hnp
  have hg3 : gp (b + 3) = 1 := gp_succ_of_prime (m := b + 2) hp
  unfold entry
  rw [hg, hg3, entryG_round]
  have h1 := core.test_prime b hp B0 (((zone k j).cons 0).cons 0)
  have h2 := final_exit (b + 1) (((zone k j).cons 0).cons 0)
  have h3 := prime_act (b + 2) k j
  exact Run.trans_run1 h1 (Run1.trans_run h2 h3)

/-- From the test entry of a composite number to its second exit: the first exit is not the last one,
the first flag is set, and the second exit is on cell `j'`, where `j' = 0` exactly if the number is the
square of a prime. -/
theorem second_exit (b : ℕ) (g2 : Fin 2) (Zn : ListBlank (Fin 2)) (hnp : ¬ (b + 2).Prime) :
    ∃ j' s', j' + s' = b + 1 ∧ (j' = 0 ↔ ∃ p : ℕ, p.Prime ∧ b + 2 = p * p) ∧
      Run1 m27 (core.roundCfg 0 b 0 B0 ((Zn.cons g2).cons 0))
        (core.exitCfg j' s' B0 ((Zn.cons g2).cons 1)) := by
  obtain ⟨j, hj, hjd, hmax, hrun⟩ := core.test b B0 ((Zn.cons g2).cons 0)
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hnp (prime_of_first_zero (b + 2) (by omega) (fun i hi hi2 => hmax i hi (by omega)))
  obtain ⟨j1, rfl⟩ : ∃ j1, j = j1 + 1 := ⟨j - 1, by omega⟩
  have h1 := mid_first j1 (b + 1 - (j1 + 1)) g2 Zn
  obtain ⟨j', hj', hjd', hmax', hrun'⟩ :=
    core.rounds j1 j1 0 (b + 1 - (j1 + 1)) B0 ((Zn.cons g2).cons 1) (by omega)
  have hN : j1 + (b + 1 - (j1 + 1)) + 2 = b + 2 := by omega
  rw [hN] at hjd' hmax'
  refine ⟨j', j1 + (b + 1 - (j1 + 1)) + 1 - j', by omega, ?_,
    Run.trans_run1 hrun (Run1.trans_run h1 hrun')⟩
  exact second_zero_iff (b + 2) (j1 + 1) j' (by omega) (by omega) hjd
    (fun i h1 h2 => hmax i h1 (by omega)) (by omega) hjd' (fun i h1 h2 => hmax' i h1 (by omega))

/-- A number that is neither a prime nor the square of a prime: the count stays. -/
theorem num_other (b k j : ℕ) (hnp : ¬ (b + 2).Prime)
    (hns : ¬ ∃ p : ℕ, p.Prime ∧ b + 2 = p * p) :
    Run1 m27 (entry (b + 2) k j) (entry (b + 3) k j) := by
  have hg3 : gp (b + 3) = 0 := gp_succ_of_not_prime (m := b + 2) hnp
  unfold entry
  rw [hg3, entryG_round]
  obtain ⟨j', s', hsum, hiff, hrun⟩ := second_exit b (gp (b + 2)) (zone k j) hnp
  have hj0 : j' ≠ 0 := fun h => hns (hiff.1 h)
  obtain ⟨j2, rfl⟩ : ∃ j2, j' = j2 + 1 := ⟨j' - 1, by omega⟩
  have h2 := mid_more j2 s' (gp (b + 2)) (zone k j)
  have h3 := exits_sat (zone k j) j2 j2 0 s' (by omega)
  have hs : j2 + s' + 3 = b + 2 + 1 := by omega
  rw [hs] at h3
  have h4 := other_act (b + 2) (zone k j)
  exact Run1.trans_run hrun (Run.trans h2.run (Run.trans h3 h4))

/-- The square of a prime, the second flag clear at its entry: after its last exit `P1` is on the first
flag cell and the flags are `1 0`. -/
theorem num_square (b : ℕ) (Zn : ListBlank (Fin 2)) (hs : ∃ p : ℕ, p.Prime ∧ b + 2 = p * p) :
    Run1 m27 (core.roundCfg 0 b 0 B0 ((Zn.cons 0).cons 0))
      ⟨qP1, Tape.mk' ((rep 1 (b + 2 + 1) B0).cons 0) ((Zn.cons 0).cons 1)⟩ := by
  have hnp : ¬ (b + 2).Prime := by
    obtain ⟨p, -, hp⟩ := hs
    rw [hp]
    exact not_prime_mul_self p
  obtain ⟨j', s', hsum, hiff, hrun⟩ := second_exit b 0 Zn hnp
  have hj0 : j' = 0 := hiff.2 hs
  subst hj0
  have h2 := final_exit s' ((Zn.cons 0).cons 1)
  have he : s' + 2 = b + 2 + 1 := by omega
  rw [he] at h2
  exact Run1.trans_run hrun h2.run

/-- The second flag at the entry of the square of a prime, from `9` on, and of the number after it. -/
theorem gp_square (b : ℕ) (h7 : 7 ≤ b) (hs : ∃ p : ℕ, p.Prime ∧ b + 2 = p * p) :
    gp (b + 2) = 0 ∧ gp (b + 3) = 0 := by
  have h1 : ¬ (b + 2 - 1).Prime := not_prime_pred_sq (by omega) hs
  have hnp : ¬ (b + 2).Prime := by
    obtain ⟨p, -, hp⟩ := hs
    rw [hp]
    exact not_prime_mul_self p
  exact ⟨gp_succ_of_not_prime (m := b + 1) h1, gp_succ_of_not_prime (m := b + 2) hnp⟩

/-- The square of a prime, from `9` on, with at least four primes counted: the count is reset. -/
theorem num_square_pass (b k j : ℕ) (h7 : 7 ≤ b) (hs : ∃ p : ℕ, p.Prime ∧ b + 2 = p * p) :
    Run1 m27 (entry (b + 2) (k + 4) j) (entry (b + 3) 0 (k + j)) := by
  obtain ⟨hg, hg3⟩ := gp_square b h7 hs
  unfold entry
  rw [hg, hg3, entryG_round]
  exact Run1.trans_run (num_square b _ hs) (square_pass (b + 2) k j)

/-- The square of a prime, from `9` on, with fewer than four primes counted: the machine halts. -/
theorem num_square_halt (b k j : ℕ) (hk : k < 4) (h7 : 7 ≤ b)
    (hs : ∃ p : ℕ, p.Prime ∧ b + 2 = p * p) :
    ∃ c, Run m27 (entry (b + 2) k j) c ∧ step m27 c = none := by
  obtain ⟨hg, -⟩ := gp_square b h7 hs
  unfold entry
  rw [hg, entryG_round]
  obtain ⟨c, h1, h2⟩ := square_halt (b + 2) k j hk
  exact ⟨c, Run.trans (num_square b _ hs).run h1, h2⟩

end ConjectureMachines.BrocardPrimes
