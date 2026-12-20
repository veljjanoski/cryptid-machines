/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
Portions are adapted from `Legendre/Legendre20.lean` of this repository (same author), itself adapted
from google-deepmind/cryptids (`Cryptids/Legendre21.lean`, Apache 2.0, Copyright (c) 2026 Google LLC):
the outer logic (the walker, the events), the interval walk and the shape of the main theorem. The
proofs of this file for the n^2 + 1 machine are new. The adapted portions stay under Apache 2.0.
-/
import Core12.Core
import Mathlib.Data.Set.Finite.Lattice

/-!
# Landau4

A 20-state *beeping* Turing machine for Landau's fourth problem (are there infinitely many primes
`n ^ 2 + 1`?). The start state is `D`; the beep instruction is the cell `(WBP, 0)`. The machine never
halts, and it beeps infinitely often if and only if there are infinitely many primes `n ^ 2 + 1`
(`landau4_never_halts` and `beeps_finite_iff_not_landau`).

Layout: the block under test (`t` ones, the head on its last `1`), the separator `0`, the flag cell
`f`, the walker area `AT h r` (`h` ones, a hole, `r` ones). Interval `n` is the numbers
`n ^ 2 + 1, ..., (n + 1) ^ 2`; it starts at `ev (n ^ 2 + 1) 0 (2 n) 0`. The first test of an interval
(flag clear) donates whatever its verdict: the flag is set, the walker area gets a cell, the same
number is tested again. A prime verdict with the flag clear is the one place the machine beeps. Then
every test moves the hole one cell left; at the left end with the flag set the next interval starts.
The primality test is `Core12/Core.lean`, shared with `Legendre20`.

To count beeps without counting steps, `landau4z` is `landau4` with the beep cell removed: its runs
are exactly the runs of `landau4` that do not beep (`lift_nSteps`).
-/

namespace ConjectureMachines.Landau4

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The 20-state machine, start state `D` (`0`). The beep is the cell `(WBP, 0)`. -/
def landau4 : Machine 20 2 := Machine.ofRows [
  [some (0, .left, 11), some (0, .left, 11)],  -- 0 = D
  [some (1, .left, 9), some (1, .left, 1)],  -- 1 = A
  [some (0, .right, 3), some (1, .left, 8)],  -- 2 = M
  [some (1, .right, 3), some (0, .right, 4)],  -- 3 = G
  [some (1, .right, 5), some (1, .right, 4)],  -- 4 = H
  [some (0, .left, 1), some (0, .left, 6)],  -- 5 = I
  [some (1, .left, 7), some (1, .left, 6)],  -- 6 = L
  [some (1, .right, 2), some (0, .left, 7)],  -- 7 = F
  [some (0, .right, 2), some (0, .left, 8)],  -- 8 = B
  [some (1, .left, 12), some (1, .right, 0)],  -- 9 = K
  [some (0, .left, 8), some (0, .left, 10)],  -- 10 = N
  [some (1, .right, 9), some (1, .left, 10)],  -- 11 = E
  [some (0, .right, 13), some (1, .right, 14)],  -- 12 = V
  [some (0, .right, 16), some (1, .right, 13)],  -- 13 = AP
  [some (0, .right, 15), some (1, .right, 14)],  -- 14 = A1
  [some (1, .left, 17), some (1, .right, 15)],  -- 15 = WB
  [some (1, .left, 17), some (1, .right, 15)],  -- 16 = WBP
  [some (1, .left, 19), some (0, .left, 18)],  -- 17 = WC
  [some (0, .left, 0), some (1, .left, 18)],  -- 18 = Z1
  [none, some (0, .right, 15)]  -- 19 = X
]

/-- The same machine with the beep cell `(WBP, 0)` removed (it halts there). Runs of this machine are
the runs of `landau4` that never beep. -/
def landau4z : Machine 20 2 := Machine.ofRows [
  [some (0, .left, 11), some (0, .left, 11)],  -- 0 = D
  [some (1, .left, 9), some (1, .left, 1)],  -- 1 = A
  [some (0, .right, 3), some (1, .left, 8)],  -- 2 = M
  [some (1, .right, 3), some (0, .right, 4)],  -- 3 = G
  [some (1, .right, 5), some (1, .right, 4)],  -- 4 = H
  [some (0, .left, 1), some (0, .left, 6)],  -- 5 = I
  [some (1, .left, 7), some (1, .left, 6)],  -- 6 = L
  [some (1, .right, 2), some (0, .left, 7)],  -- 7 = F
  [some (0, .right, 2), some (0, .left, 8)],  -- 8 = B
  [some (1, .left, 12), some (1, .right, 0)],  -- 9 = K
  [some (0, .left, 8), some (0, .left, 10)],  -- 10 = N
  [some (1, .right, 9), some (1, .left, 10)],  -- 11 = E
  [some (0, .right, 13), some (1, .right, 14)],  -- 12 = V
  [some (0, .right, 16), some (1, .right, 13)],  -- 13 = AP
  [some (0, .right, 15), some (1, .right, 14)],  -- 14 = A1
  [some (1, .left, 17), some (1, .right, 15)],  -- 15 = WB
  [none, some (1, .right, 15)],  -- 16 = WBP
  [some (1, .left, 19), some (0, .left, 18)],  -- 17 = WC
  [some (0, .left, 0), some (1, .left, 18)],  -- 18 = Z1
  [none, some (0, .right, 15)]  -- 19 = X
]

/-! ## State names -/


abbrev qD : Fin 20 := 0
abbrev qA : Fin 20 := 1
abbrev qM : Fin 20 := 2
abbrev qG : Fin 20 := 3
abbrev qH : Fin 20 := 4
abbrev qI : Fin 20 := 5
abbrev qL : Fin 20 := 6
abbrev qF : Fin 20 := 7
abbrev qB : Fin 20 := 8
abbrev qK : Fin 20 := 9
abbrev qN : Fin 20 := 10
abbrev qE : Fin 20 := 11
abbrev qV : Fin 20 := 12
abbrev qAP : Fin 20 := 13
abbrev qA1 : Fin 20 := 14
abbrev qWB : Fin 20 := 15
abbrev qWBP : Fin 20 := 16
abbrev qWC : Fin 20 := 17
abbrev qZ1 : Fin 20 := 18
abbrev qX : Fin 20 := 19


/-! ## Transition table of `landau4z`, one lemma per cell -/


theorem sD_0 (L R) : step landau4z ⟨qD, ⟨0, L, R⟩⟩ = some ⟨qE, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sD_1 (L R) : step landau4z ⟨qD, ⟨1, L, R⟩⟩ = some ⟨qE, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sA_0 (L R) : step landau4z ⟨qA, ⟨0, L, R⟩⟩ = some ⟨qK, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sA_1 (L R) : step landau4z ⟨qA, ⟨1, L, R⟩⟩ = some ⟨qA, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sM_0 (L R) : step landau4z ⟨qM, ⟨0, L, R⟩⟩ = some ⟨qG, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R

theorem sM_1 (L R) : step landau4z ⟨qM, ⟨1, L, R⟩⟩ = some ⟨qB, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sG_0 (L R) : step landau4z ⟨qG, ⟨0, L, R⟩⟩ = some ⟨qG, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sG_1 (L R) : step landau4z ⟨qG, ⟨1, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R

theorem sH_0 (L R) : step landau4z ⟨qH, ⟨0, L, R⟩⟩ = some ⟨qI, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sH_1 (L R) : step landau4z ⟨qH, ⟨1, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sI_0 (L R) : step landau4z ⟨qI, ⟨0, L, R⟩⟩ = some ⟨qA, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sI_1 (L R) : step landau4z ⟨qI, ⟨1, L, R⟩⟩ = some ⟨qL, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sL_0 (L R) : step landau4z ⟨qL, ⟨0, L, R⟩⟩ = some ⟨qF, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sL_1 (L R) : step landau4z ⟨qL, ⟨1, L, R⟩⟩ = some ⟨qL, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sF_0 (L R) : step landau4z ⟨qF, ⟨0, L, R⟩⟩ = some ⟨qM, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sF_1 (L R) : step landau4z ⟨qF, ⟨1, L, R⟩⟩ = some ⟨qF, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sB_0 (L R) : step landau4z ⟨qB, ⟨0, L, R⟩⟩ = some ⟨qM, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R

theorem sB_1 (L R) : step landau4z ⟨qB, ⟨1, L, R⟩⟩ = some ⟨qB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sK_0 (L R) : step landau4z ⟨qK, ⟨0, L, R⟩⟩ = some ⟨qV, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sK_1 (L R) : step landau4z ⟨qK, ⟨1, L, R⟩⟩ = some ⟨qD, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sN_0 (L R) : step landau4z ⟨qN, ⟨0, L, R⟩⟩ = some ⟨qB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sN_1 (L R) : step landau4z ⟨qN, ⟨1, L, R⟩⟩ = some ⟨qN, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sE_0 (L R) : step landau4z ⟨qE, ⟨0, L, R⟩⟩ = some ⟨qK, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sE_1 (L R) : step landau4z ⟨qE, ⟨1, L, R⟩⟩ = some ⟨qN, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sV_0 (L R) : step landau4z ⟨qV, ⟨0, L, R⟩⟩ = some ⟨qAP, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R

theorem sV_1 (L R) : step landau4z ⟨qV, ⟨1, L, R⟩⟩ = some ⟨qA1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sAP_0 (L R) : step landau4z ⟨qAP, ⟨0, L, R⟩⟩ = some ⟨qWBP, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R

theorem sAP_1 (L R) : step landau4z ⟨qAP, ⟨1, L, R⟩⟩ = some ⟨qAP, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sA1_0 (L R) : step landau4z ⟨qA1, ⟨0, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R

theorem sA1_1 (L R) : step landau4z ⟨qA1, ⟨1, L, R⟩⟩ = some ⟨qA1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sWB_0 (L R) : step landau4z ⟨qWB, ⟨0, L, R⟩⟩ = some ⟨qWC, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sWB_1 (L R) : step landau4z ⟨qWB, ⟨1, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sWBP_1 (L R) : step landau4z ⟨qWBP, ⟨1, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R

theorem sWC_0 (L R) : step landau4z ⟨qWC, ⟨0, L, R⟩⟩ = some ⟨qX, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sWC_1 (L R) : step landau4z ⟨qWC, ⟨1, L, R⟩⟩ = some ⟨qZ1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sZ1_0 (L R) : step landau4z ⟨qZ1, ⟨0, L, R⟩⟩ = some ⟨qD, mkL L (R.cons 0)⟩ :=
  stepL rfl L R

theorem sZ1_1 (L R) : step landau4z ⟨qZ1, ⟨1, L, R⟩⟩ = some ⟨qZ1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

theorem sX_0 (L R : ListBlank (Fin 2)) : step landau4z ⟨qX, ⟨0, L, R⟩⟩ = none :=
  stepN rfl L R

theorem sX_1 (L R) : step landau4z ⟨qX, ⟨1, L, R⟩⟩ = some ⟨qWB, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R

/-- The beep cell in the full machine. -/
theorem sWBP_0_full (L R : ListBlank (Fin 2)) :
    step landau4 ⟨qWBP, ⟨0, L, R⟩⟩ = some ⟨qWC, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

/-- The only cell where the two machines differ. -/
theorem tr_z_eq (q : Fin 20) (a : Fin 2) (h : ¬ (q = qWBP ∧ a = 0)) :
    landau4z.transition q a = landau4.transition q a := by
  revert q a; decide +kernel

theorem tr_z_beep : landau4z.transition qWBP 0 = none := rfl

/-! ## The core's cells -/

/-- The 12-state primality core sits in `landau4z`. -/
def core : Core landau4z :=
  { qM := qM, qG := qG, qH := qH, qI := qI, qL := qL, qF := qF, qB := qB, qA := qA, qK := qK, qN := qN, qD := qD, qE := qE,
    cM0 := rfl, cM1 := rfl, cG0 := rfl, cG1 := rfl, cH0 := rfl, cH1 := rfl, cI0 := rfl, cI1 := rfl, cL0 := rfl, cL1 := rfl, cF0 := rfl, cF1 := rfl, cB0 := rfl, cB1 := rfl, cA0 := rfl, cA1 := rfl, cK1 := rfl, cN0 := rfl, cN1 := rfl, cD1 := rfl, cE1 := rfl }

/-! ## Beeps and the machine without the beep cell -/

/-- The configuration is about to execute the beep instruction `(WBP, 0)`. -/
def isBeep (c : Cfg 20 2) : Prop := c.state = qWBP ∧ c.tape.head = 0

/-- Step number `j` of the run from `a` is the beep. -/
def BeepFrom (a : Cfg 20 2) (j : ℕ) : Prop :=
  ∃ c, nSteps landau4 j a = some c ∧ isBeep c

theorem step_z_eq {a a1 : Cfg 20 2} (h : step landau4z a = some a1) :
    step landau4 a = some a1 ∧ ¬ isBeep a := by
  obtain ⟨q, T⟩ := a
  by_cases hb : q = qWBP ∧ T.head = 0
  · exfalso
    obtain ⟨hq, hh⟩ := hb
    subst hq
    simp only [step, hh, tr_z_beep, Option.map_none] at h
    cases h
  · have e := tr_z_eq q T.head hb
    refine ⟨?_, hb⟩
    simpa only [step, e] using h

/-- A run of `landau4z` is a run of `landau4` with no beep before its last configuration. -/
theorem lift_nSteps (k : ℕ) : ∀ (a b : Cfg 20 2), nSteps landau4z k a = some b →
    nSteps landau4 k a = some b ∧ ∀ j, j < k → ¬ BeepFrom a j := by
  induction k with
  | zero =>
    intro a b h
    rw [nSteps_zero] at h
    refine ⟨by rw [nSteps_zero]; exact h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro a b h
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨a1, hs, hr⟩ := h
    obtain ⟨hs', hnb⟩ := step_z_eq hs
    obtain ⟨ih1, ih2⟩ := ih a1 b hr
    refine ⟨?_, ?_⟩
    · simp only [nSteps_succ, hs', Option.bind_some]; exact ih1
    · intro j hj ⟨c, hc, hbc⟩
      cases j with
      | zero =>
        simp only [nSteps_zero, Option.some.injEq] at hc
        subst hc
        exact hnb hbc
      | succ j =>
        simp only [nSteps_succ, hs', Option.bind_some] at hc
        exact ih2 j (by omega) ⟨c, hc, hbc⟩

theorem BeepFrom_shift {a b : Cfg 20 2} {T : ℕ} (h : nSteps landau4 T a = some b) (j : ℕ) :
    BeepFrom a (T + j) ↔ BeepFrom b j := by
  unfold BeepFrom
  rw [nSteps_add, h, Option.bind_some]

theorem lift_run {a b : Cfg 20 2} (h : Run landau4z a b) :
    ∃ k, nSteps landau4 k a = some b ∧ ∀ j, j < k → ¬ BeepFrom a j := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, lift_nSteps k a b hk⟩

theorem lift_run1 {a b : Cfg 20 2} (h : Run1 landau4z a b) :
    ∃ k, 1 ≤ k ∧ nSteps landau4 k a = some b ∧ ∀ j, j < k → ¬ BeepFrom a j := by
  obtain ⟨k, hk1, hk⟩ := h
  exact ⟨k, hk1, lift_nSteps k a b hk⟩

theorem Run.toRun1 {M : Machine 20 2} {a b : Cfg 20 2} (h : Run M a b) (hne : a.state ≠ b.state) :
    Run1 M a b := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero =>
    simp only [nSteps_zero, Option.some.injEq] at hk
    subst hk
    exact absurd rfl hne
  | succ k => exact ⟨k + 1, by omega, hk⟩

theorem Run1_congr_step {M : Machine 20 2} {a a' b : Cfg 20 2} (h : step M a = step M a')
    (hr : Run1 M a' b) : Run1 M a b := by
  obtain ⟨k, hk1, hk⟩ := hr
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨j + 1, hk1, ?_⟩
  rw [nSteps_succ] at hk ⊢
  rw [h]; exact hk

/-! ## Outer logic

Right of the block under test: the separator `0`, the flag cell `f` and the walker area `AT h r`.
Left of the block the tape is blank.

The test (the core) ends with `K` reading a `0`. `K : 0 → 1 L V` fills that cell, which makes the block
one cell longer: the next number. `V` looks one cell further left: a blank means the hole was left of
the block (prime), a `1` means it was inside (composite).

* prime: `AP` runs right over the block and steps over the separator; `WBP` is on the flag cell.
* composite: `A1` runs right over the block and steps over the separator; `WB` is on the flag cell.
* flag clear: `WB` / `WBP` read the `0`: the flag is set, `WC` writes a `1` on the separator, `X` erases
  the block's last cell: the separator has moved one cell left, the walker area has one cell more,
  and the same number is tested again. With `WBP` this step is the beep.
* flag set: `WB` / `WBP` run right over the flag and the walker's ones to the hole and fill it, `WC`
  opens a hole one cell further left, `Z1` runs back to the separator, `D` is on the block's last
  `1`: the next number.
-/

/-! ### Scans of the outer states -/

theorem AP_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps landau4z k ⟨qAP, Tape.mk' L (rep 1 k R)⟩ = some ⟨qAP, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sAP_1 k L R

theorem A1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps landau4z k ⟨qA1, Tape.mk' L (rep 1 k R)⟩ = some ⟨qA1, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sA1_1 k L R

theorem WB_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps landau4z k ⟨qWB, Tape.mk' L (rep 1 k R)⟩ = some ⟨qWB, Tape.mk' (rep 1 k L) R⟩ :=
  sweepR sWB_1 k L R

theorem Z1_ones (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps landau4z k ⟨qZ1, mkL (rep 1 k L) R⟩ = some ⟨qZ1, mkL L (rep 1 k R)⟩ :=
  sweepL sZ1_1 k L R

/-! ### After the test: from the exit of the core to the flag cell -/

/-- After a prime (`K` on the blank left of the block of `b + 2` ones): `K` fills that cell, `V` reads
the blank left of it, `AP` runs right over the `b + 3` ones and steps over the separator. `WBP` is
on the flag cell. -/
theorem prime_exit (b : ℕ) (R : ListBlank (Fin 2)) :
    Run1 landau4z (core.exitCfg 0 (b + 1) B0 R) ⟨qWBP, Tape.mk' ((rep 1 (b + 3) B0).cons 0) R⟩ := by
  unfold Core.exitCfg
  rw [rep_zero 1 (B0.cons 0), B0_cons_zero]
  refine Run1.of_step (sK_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (sV_0 _ _) ?_
  rw [B0_cons_zero, ← rep_succ 1 (b + 1 + 1) (R.cons 0)]
  refine Run.sweep (AP_ones (b + 1 + 1 + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sAP_0 _ _) ?_
  exact Run.eq rfl

/-- After a composite (`K` on a hole inside the block, `j + 1` ones on its left, `s + 1` on its
right): `K` fills the hole, `V` reads a `1`, `A1` runs right and steps over the separator. `WB` is
on the flag cell; the block has `j + s + 3` ones. -/
theorem comp_exit (j s : ℕ) (R : ListBlank (Fin 2)) :
    Run1 landau4z (core.exitCfg (j + 1) s B0 R) ⟨qWB, Tape.mk' ((rep 1 (j + s + 3) B0).cons 0) R⟩ := by
  unfold Core.exitCfg
  rw [B0_cons_zero]
  refine Run1.of_step (sK_0 _ _) ?_
  rw [rep_succ 1 j B0, mkL_cons]
  refine Run.step (sV_1 _ _) ?_
  rw [← rep_succ 1 j B0, ← rep_succ 1 (s + 1) (R.cons 0)]
  refine Run.sweep (A1_ones (s + 1 + 1) _ _) ?_
  rw [← rep_add 1 (s + 1 + 1) (j + 1) B0, mk'_cons]
  refine Run.step (sA1_0 _ _) ?_
  have e : s + 1 + 1 + (j + 1) = j + s + 3 := by omega
  rw [e]
  exact Run.eq rfl

/-! ### The walker -/

/-- `WB` runs right over `k + 1` ones and fills the hole behind them, `WC` opens a hole on the last
of the ones, `Z1` runs back over the other `k` and stops on the cell left of them. -/
theorem walkW (k : ℕ) (Lf Rr : ListBlank (Fin 2)) :
    Run landau4z ⟨qWB, Tape.mk' Lf (rep 1 (k + 1) (Rr.cons 0))⟩
      ⟨qZ1, mkL Lf (rep 1 k ((Rr.cons 1).cons 0))⟩ := by
  refine Run.sweep (WB_ones (k + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  rw [rep_succ 1 k Lf, mkL_cons]
  refine Run.step (sWC_1 _ _) ?_
  refine Run.sweep (Z1_ones k _ _) ?_
  exact Run.eq rfl

/-- The walker area: `h` ones, a hole, `r` ones, then blank. -/
def AT (h r : ℕ) : ListBlank (Fin 2) := rep 1 h ((rep 1 r B0).cons 0)

theorem AT_zero (h : ℕ) : AT h 0 = rep 1 h B0 :=
  congrArg (fun l : ListBlank (Fin 2) => rep 1 h l) B0_cons_zero

/-- `WB` on the set flag, the separator and a block of `m + 1` ones on its left: the hole moves one
cell left and `D` is back on the block's last `1`. With `h = 0` the hole moves into the flag cell:
the flag is clear and the walker area solid. -/
theorem flag1_pass (m h r : ℕ) :
    Run landau4z ⟨qWB, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT h r).cons 1)⟩
      ⟨qD, ⟨1, rep 1 m B0, (rep 1 h ((rep 1 (r + 1) B0).cons 0)).cons 0⟩⟩ := by
  unfold AT
  rw [← rep_succ 1 h ((rep 1 r B0).cons 0)]
  refine Run.trans (walkW h _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-- The same with `WBP` on the set flag: `WBP : 1 → 1 R WB` is the cell of `WB`. -/
theorem flag1_passP (m h r : ℕ) :
    Run landau4z ⟨qWBP, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT h r).cons 1)⟩
      ⟨qD, ⟨1, rep 1 m B0, (rep 1 h ((rep 1 (r + 1) B0).cons 0)).cons 0⟩⟩ := by
  have h1 : Run1 landau4z ⟨qWB, Tape.mk' ((rep 1 (m + 1) B0).cons 0) ((AT h r).cons 1)⟩
      ⟨qD, ⟨1, rep 1 m B0, (rep 1 h ((rep 1 (r + 1) B0).cons 0)).cons 0⟩⟩ :=
    Run.toRun1 (flag1_pass m h r) (show qWB ≠ qD by decide)
  refine (Run1_congr_step ?_ h1).run
  rw [mk'_cons]
  exact (sWBP_1 _ _).trans (sWB_1 _ _).symm

/-- `WB` / `WBP` on the clear flag, after the first step (`WC` on the separator with the flag set to
`1`): `X` erases the block's last cell, the separator has moved one cell left, the hole moves one cell
left and `D` is on the last `1` of the block, which has `m + 1` ones again. -/
theorem prime_f0_tail (m h r : ℕ) :
    Run landau4z ⟨qWC, mkL ((rep 1 (m + 1 + 1) B0).cons 0) ((AT h r).cons 1)⟩
      ⟨qD, ⟨1, rep 1 m B0, ((AT h (r + 1)).cons 1).cons 0⟩⟩ := by
  rw [mkL_cons]
  refine Run.step (sWC_0 _ _) ?_
  rw [rep_succ 1 (m + 1) B0, mkL_cons]
  refine Run.step (sX_1 _ _) ?_
  unfold AT
  rw [← rep_succ 1 h ((rep 1 r B0).cons 0), ← rep_succ 1 (h + 1) ((rep 1 r B0).cons 0)]
  refine Run.trans (walkW (h + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sZ1_0 _ _) ?_
  rw [rep_succ 1 m B0, mkL_cons]
  exact Run.eq rfl

/-- `WB` on the clear flag (after a composite): the flag is set, the block gives its last cell to the
walker area. -/
theorem prime_f0 (m h r : ℕ) :
    Run landau4z ⟨qWB, Tape.mk' ((rep 1 (m + 1 + 1) B0).cons 0) ((AT h r).cons 0)⟩
      ⟨qD, ⟨1, rep 1 m B0, ((AT h (r + 1)).cons 1).cons 0⟩⟩ := by
  rw [mk'_cons]
  refine Run.step (sWB_0 _ _) ?_
  exact prime_f0_tail m h r

/-!
### Events

`ev t f h r`, for `t ≥ 2`: state `D` on the last `1` of a block of `t` ones (the number under test),
blank left of the block; right of it the separator, the flag `f` and the walker area `AT h r`.
-/

def ev (t : ℕ) (f : Fin 2) (h r : ℕ) : Cfg 20 2 :=
  ⟨qD, ⟨1, rep 1 (t - 1) B0, ((AT h r).cons f).cons 0⟩⟩

/-- An event is a test entry of the core. -/
theorem ev_entry (b : ℕ) (f : Fin 2) (h r : ℕ) :
    ev (b + 2) f h r = core.roundCfg 0 b 0 B0 ((AT h r).cons f) := by
  rw [Core.roundCfg_entry, B0_cons_zero, B0_cons_zero]
  rfl

theorem ev_solid (t r : ℕ) :
    ev (t + 1) 0 r 0 = ⟨qD, ⟨1, rep 1 t B0, ((rep 1 r B0).cons 0).cons 0⟩⟩ :=
  congrArg (fun l : ListBlank (Fin 2) => (⟨qD, ⟨1, rep 1 t B0, (l.cons 0).cons 0⟩⟩ : Cfg 20 2))
    (AT_zero r)

/-- The start: after 25 steps from the blank tape (no beep before) the machine is at the test event of
the number 2 with a clear flag and a solid walker area of 2 cells: interval 1. -/
theorem start_25 : nSteps landau4z 25 init = some (ev 2 0 2 0) := by
  have e : ev 2 0 2 0 = ⟨qD, ⟨1, rep 1 1 B0, ((rep 1 2 B0).cons 0).cons 0⟩⟩ := ev_solid 1 2
  rw [e]
  exact (rfl : nSteps landau4z 25 init =
    some ⟨qD, ⟨1, ListBlank.mk [1], ListBlank.mk [0, 0, 1, 1]⟩⟩)

/-- A composite with the flag clear (the first test of an interval): the flag is set, the walker area
gets one more cell, and the same number is tested again. -/
theorem ev_comp_f0 (b h r : ℕ) (hnp : ¬ (b + 2).Prime) :
    Run1 landau4z (ev (b + 2) 0 h r) (ev (b + 2) 1 h (r + 1)) := by
  obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hnp B0 ((AT h r).cons 0)
  rw [ev_entry b 0 h r]
  refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) ?_)
  have e : j + s + 3 = b + 1 + 1 + 1 := by omega
  rw [e]
  exact prime_f0 (b + 1) h r

/-- A prime with the flag clear: the machine runs to the beep, takes it, and then the flag is set, the
walker area gets one more cell, and the same number is tested again. -/
theorem ev_prime_f0 (b h r : ℕ) (hp : (b + 2).Prime) :
    ∃ c1 c2, Run landau4z (ev (b + 2) 0 h r) c1 ∧ isBeep c1 ∧ step landau4 c1 = some c2 ∧
      Run landau4z c2 (ev (b + 2) 1 h (r + 1)) := by
  refine ⟨⟨qWBP, Tape.mk' ((rep 1 (b + 3) B0).cons 0) ((AT h r).cons 0)⟩,
    ⟨qWC, mkL ((rep 1 (b + 1 + 1 + 1) B0).cons 0) ((AT h r).cons 1)⟩, ?_, ⟨rfl, by simp⟩, ?_, ?_⟩
  · rw [ev_entry b 0 h r]
    exact (Run.trans_run1 (core.test_prime b hp B0 _) (prime_exit b _)).run
  · rw [mk'_cons]
    exact sWBP_0_full _ _
  · exact prime_f0_tail (b + 1) h r

/-- Flag set, hole not at the left end (prime or composite): next number, the hole one cell left. -/
theorem ev_f1_succ (b h r : ℕ) :
    Run1 landau4z (ev (b + 2) 1 (h + 1) r) (ev (b + 3) 1 h (r + 1)) := by
  rw [ev_entry b 1 (h + 1) r]
  by_cases hp : (b + 2).Prime
  · refine Run.trans_run1 (core.test_prime b hp B0 _) (Run1.trans_run (prime_exit b _) ?_)
    exact flag1_passP (b + 2) (h + 1) r
  · obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hp B0 ((AT (h + 1) r).cons 1)
    refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) ?_)
    have e : j + s + 3 = b + 2 + 1 := by omega
    rw [e]
    exact flag1_pass (b + 2) (h + 1) r

/-- Flag set, hole at the left end (prime or composite): next number, the flag is cleared and the
walker area is solid, one cell longer: the next interval starts. -/
theorem ev_f1_zero (b r : ℕ) :
    Run1 landau4z (ev (b + 2) 1 0 r) (ev (b + 3) 0 (r + 1) 0) := by
  have e0 : ev (b + 3) 0 (r + 1) 0 = ⟨qD, ⟨1, rep 1 (b + 2) B0, ((rep 1 (r + 1) B0).cons 0).cons 0⟩⟩ :=
    ev_solid (b + 2) (r + 1)
  rw [e0, ev_entry b 1 0 r]
  by_cases hp : (b + 2).Prime
  · refine Run.trans_run1 (core.test_prime b hp B0 _) (Run1.trans_run (prime_exit b _) ?_)
    exact flag1_passP (b + 2) 0 r
  · obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hp B0 ((AT 0 r).cons 1)
    refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) ?_)
    have e : j + s + 3 = b + 2 + 1 := by omega
    rw [e]
    exact flag1_pass (b + 2) 0 r

/-! ### The event lemmas for a number `t ≥ 2` -/

theorem ev_congr {t t' : ℕ} (f : Fin 2) {h h' r r' : ℕ}
    (ht : t = t') (hh : h = h') (hr : r = r') : ev t f h r = ev t' f h' r' := by
  subst ht hh hr; rfl

theorem evt_comp_f0 (t h r : ℕ) (ht : 2 ≤ t) (hnp : ¬ t.Prime) :
    Run1 landau4z (ev t 0 h r) (ev t 1 h (r + 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_comp_f0 b h r hnp

theorem evt_prime_f0 (t h r : ℕ) (ht : 2 ≤ t) (hp : t.Prime) :
    ∃ c1 c2, Run landau4z (ev t 0 h r) c1 ∧ isBeep c1 ∧ step landau4 c1 = some c2 ∧
      Run landau4z c2 (ev t 1 h (r + 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_prime_f0 b h r hp

theorem evt_f1_succ (t h r : ℕ) (ht : 2 ≤ t) :
    Run1 landau4z (ev t 1 (h + 1) r) (ev (t + 1) 1 h (r + 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_f1_succ b h r

theorem evt_f1_zero (t r : ℕ) (ht : 2 ≤ t) :
    Run1 landau4z (ev t 1 0 r) (ev (t + 1) 0 (r + 1) 0) := by
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 2 := ⟨t - 2, by omega⟩
  exact ev_f1_zero b r

/-- `j` numbers in a row with the flag set: the hole moves `j` cells left. -/
theorem walk1 (h j : ℕ) : ∀ (t r : ℕ), 2 ≤ t →
    Run landau4z (ev t 1 (h + j) r) (ev (t + j) 1 h (r + j)) := by
  induction j with
  | zero => intro t r _; exact Run.refl _
  | succ j ih =>
    intro t r ht
    have h1 := evt_f1_succ t (h + j) r ht
    have h2 := ih (t + 1) (r + 1) (by omega)
    have e2 : ev (t + 1 + j) 1 h (r + 1 + j) = ev (t + (j + 1)) 1 h (r + (j + 1)) :=
      ev_congr 1 (by omega) rfl (by omega)
    rw [e2] at h2
    exact Run.trans h1.run h2

/-! ## Intervals

Interval `w + 1` (`n = w + 1`) starts at `S w := ev (n * n + 1) 0 (2 * n) 0`. -/

/-- The start of interval `w + 1`. -/
def S (w : ℕ) : Cfg 20 2 := ev ((w + 1) * (w + 1) + 1) 0 (2 * (w + 1)) 0

/-- `(w + 1) ^ 2 + 1` is prime. -/
def PP (w : ℕ) : Prop := ((w + 1) * (w + 1) + 1).Prime

theorem S_zero : S 0 = ev 2 0 2 0 := rfl

/-- The part of an interval after its first test: from the donated event to the next interval. -/
theorem after_first (w : ℕ) :
    Run1 landau4z (ev ((w + 1) * (w + 1) + 1) 1 (2 * (w + 1)) 1) (S (w + 1)) := by
  have h4 : 1 ≤ (w + 1) * (w + 1) := Nat.mul_pos (by omega) (by omega)
  have r3 := walk1 0 (2 * (w + 1)) ((w + 1) * (w + 1) + 1) 1 (by omega)
  have r4 := evt_f1_zero ((w + 1) * (w + 1) + 1 + 2 * (w + 1)) (1 + 2 * (w + 1)) (by omega)
  have e3 : ev ((w + 1) * (w + 1) + 1) 1 (2 * (w + 1)) 1 =
      ev ((w + 1) * (w + 1) + 1) 1 (0 + 2 * (w + 1)) 1 := ev_congr 1 rfl (by omega) rfl
  have e4 : ev ((w + 1) * (w + 1) + 1 + 2 * (w + 1) + 1) 0 (1 + 2 * (w + 1) + 1) 0 = S (w + 1) := by
    unfold S
    exact ev_congr 0 (by simp [Nat.mul_add, Nat.add_mul]; omega) (by omega) rfl
  rw [e3]
  rw [e4] at r4
  have r3' : Run landau4z (ev ((w + 1) * (w + 1) + 1) 1 (0 + 2 * (w + 1)) 1)
      (ev ((w + 1) * (w + 1) + 1 + 2 * (w + 1)) 1 0 (1 + 2 * (w + 1))) := r3
  exact Run.trans_run1 r3' r4

theorem seg_exists (w : ℕ) : ∃ s, 1 ≤ s ∧ nSteps landau4 s (S w) = some (S (w + 1)) ∧
    (¬ PP w → ∀ j, j < s → ¬ BeepFrom (S w) j) ∧ (PP w → ∃ j, j < s ∧ BeepFrom (S w) j) := by
  have h4 : 1 ≤ (w + 1) * (w + 1) := Nat.mul_pos (by omega) (by omega)
  have h2 : 2 ≤ (w + 1) * (w + 1) + 1 := by omega
  have eS : S w = ev ((w + 1) * (w + 1) + 1) 0 (2 * (w + 1)) 0 := rfl
  have hA := after_first w
  by_cases hp : PP w
  · obtain ⟨c1, c2, hr1, hb, hst, hr2⟩ :=
      evt_prime_f0 ((w + 1) * (w + 1) + 1) (2 * (w + 1)) 0 h2 hp
    obtain ⟨k1, hk1, hn1⟩ := lift_run hr1
    obtain ⟨k2, hk2, hn2⟩ := lift_run (hr2.trans hA.run)
    refine ⟨k1 + (k2 + 1), by omega, ?_, fun hn => absurd hp hn, fun _ => ⟨k1, by omega, ?_⟩⟩
    · rw [eS, nSteps_add, hk1, Option.bind_some]
      exact nSteps_cons hst hk2
    · exact ⟨c1, hk1, hb⟩
  · have hnp : ¬ ((w + 1) * (w + 1) + 1).Prime := hp
    obtain ⟨k, hk1, hk, hn⟩ := lift_run1 (Run1.trans_run (evt_comp_f0 _ _ 0 h2 hnp) hA.run)
    exact ⟨k, hk1, by rw [eS]; exact hk, fun _ => by rw [eS]; exact hn, fun h => absurd h hp⟩

/-! ## The timeline -/

/-- Length of the segment from `S w` to `S (w + 1)`. -/
noncomputable def len (w : ℕ) : ℕ := Classical.choose (seg_exists w)

theorem len_spec (w : ℕ) : 1 ≤ len w ∧ nSteps landau4 (len w) (S w) = some (S (w + 1)) ∧
    (¬ PP w → ∀ j, j < len w → ¬ BeepFrom (S w) j) ∧ (PP w → ∃ j, j < len w ∧ BeepFrom (S w) j) :=
  Classical.choose_spec (seg_exists w)

/-- The step number at which `S w` is reached. -/
noncomputable def T : ℕ → ℕ
  | 0 => 25
  | w + 1 => T w + len w

theorem T_succ (w : ℕ) : T (w + 1) = T w + len w := rfl

theorem T_ge (w : ℕ) : w ≤ T w := by
  induction w with
  | zero => exact Nat.zero_le _
  | succ w ih => have := (len_spec w).1; rw [T_succ]; omega

theorem T_mono : Monotone T := monotone_nat_of_le_succ fun w => by rw [T_succ]; omega

theorem T_reach (w : ℕ) : nSteps landau4 (T w) init = some (S w) := by
  induction w with
  | zero =>
    obtain ⟨h, _⟩ := lift_nSteps 25 init _ start_25
    exact h
  | succ w ih => rw [T_succ, nSteps_add, ih, Option.bind_some]; exact (len_spec w).2.1

/-- Step number `k` of the computation from the blank tape is the beep. -/
def BeepAt (k : ℕ) : Prop := BeepFrom init k

/-- No beep in the first `25` steps. -/
theorem no_beep_start (k : ℕ) (hk : k < 25) : ¬ BeepAt k :=
  (lift_nSteps 25 init _ start_25).2 k hk

theorem beep_prime (w d : ℕ) (hd : d < len w) (hb : BeepAt (T w + d)) : PP w := by
  by_contra hn
  exact (len_spec w).2.2.1 hn d hd ((BeepFrom_shift (T_reach w) d).1 hb)

theorem prime_beep (w : ℕ) (hp : PP w) : ∃ k, T w ≤ k ∧ BeepAt k := by
  obtain ⟨j, _, hj⟩ := (len_spec w).2.2.2 hp
  exact ⟨T w + j, Nat.le_add_right _ _, (BeepFrom_shift (T_reach w) j).2 hj⟩

/-- Every step number `k ≥ T I` lies in some segment `[T i, T (i + 1))` with `i ≥ I`. -/
theorem cover (I k : ℕ) (hk : T I ≤ k) : ∃ i, I ≤ i ∧ T i ≤ k ∧ k < T (i + 1) := by
  classical
  have hex : ∃ n, k < T n := ⟨k + 1, by have := T_ge (k + 1); omega⟩
  obtain ⟨n, hn⟩ : ∃ n, k < T n ∧ ∀ m, m < n → ¬ k < T m := ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hnI : I < n := by
    by_contra hc
    have := T_mono (by omega : n ≤ I)
    omega
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  exact ⟨i, by omega, by have := hn.2 i (by omega); omega, hn.1⟩

/-! ## Main theorems -/

/-- The machine never halts. -/
theorem landau4_never_halts : ¬ ConjectureMachines.Halts landau4 := by
  unfold ConjectureMachines.Halts
  intro hdom
  rw [Part.dom_iff_mem] at hdom
  obtain ⟨b, hb⟩ := hdom
  rw [mem_eval'] at hb
  obtain ⟨hreach, hnone⟩ := hb
  obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
  have h1 := nSteps_eq_none_of_step_none (T (k + 1)) hk hnone (by have := T_ge (k + 1); omega)
  rw [T_reach (k + 1)] at h1
  cases h1

/-- Finitely many primes `(w + 1) ^ 2 + 1` iff finitely many beeps. -/
theorem beeps_finite_iff : {k : ℕ | BeepAt k}.Finite ↔ {w : ℕ | PP w}.Finite := by
  constructor
  · intro hfin
    obtain ⟨K, hK⟩ := Set.Finite.bddAbove hfin
    refine (Set.finite_lt_nat (K + 1)).subset fun w hw => ?_
    obtain ⟨k, hk1, hk2⟩ := prime_beep w hw
    have := hK hk2
    have := T_ge w
    simp only [Set.mem_ofPred_eq]
    omega
  · intro hfin
    obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
    refine (Set.finite_lt_nat (T (M + 1))).subset fun k hk => ?_
    simp only [Set.mem_ofPred_eq] at hk ⊢
    by_contra hge
    obtain ⟨i, hi, hTi, hTk⟩ := cover (M + 1) k (by omega)
    have hd : k - T i < len i := by rw [T_succ] at hTk; omega
    have e : k = T i + (k - T i) := by omega
    rw [e] at hk
    have hp := beep_prime i (k - T i) hd hk
    have := hM hp
    omega

/-- Landau's fourth problem: infinitely many primes of the form `n ^ 2 + 1`. -/
def LandauFourth : Prop := {p : ℕ | p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 1}.Infinite

theorem primes_finite_iff : {p : ℕ | p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 1}.Finite ↔ {w : ℕ | PP w}.Finite := by
  constructor
  · intro h
    refine (Set.Finite.preimage (f := fun w : ℕ => (w + 1) * (w + 1) + 1) ?_ h).subset fun w hw => ?_
    · intro x _ y _ hxy
      have : (x + 1) * (x + 1) = (y + 1) * (y + 1) := by simpa using hxy
      have := Nat.mul_self_inj.1 this
      omega
    · exact ⟨hw, w + 1, by show (w + 1) * (w + 1) + 1 = (w + 1) ^ 2 + 1; rw [pow_two]⟩
  · intro h
    refine (Set.Finite.image (fun w : ℕ => (w + 1) * (w + 1) + 1) h).subset ?_
    rintro p ⟨hp, n, rfl⟩
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd hp (by decide)
      · exact h
    refine ⟨n - 1, ?_, ?_⟩
    · show PP (n - 1)
      unfold PP
      have : n - 1 + 1 = n := by omega
      rw [this]
      simpa [pow_two] using hp
    · have : n - 1 + 1 = n := by omega
      simp only [this, pow_two]

/-- **Main theorem.** The 20-state machine never halts, and it beeps only finitely often if and only
if there are only finitely many primes `n ^ 2 + 1`; that is, it quasihalts if and only if Landau's
fourth problem has a negative answer. -/
theorem beeps_finite_iff_not_landau :
    ¬ ConjectureMachines.Halts landau4 ∧ ({k : ℕ | BeepAt k}.Finite ↔ ¬ LandauFourth) := by
  refine ⟨landau4_never_halts, ?_⟩
  rw [beeps_finite_iff, ← primes_finite_iff]
  unfold LandauFourth
  rw [Set.not_infinite]


/-! ## The table, printed back

`tableText` prints `landau4` in the format of the table file (state names, one row per state, `---`
for a halting cell); `tableText_eq` compares it with the rows as `gen.py` read them from the file
(comments and extra spaces dropped). -/

def stateNames : List String := ["D", "A", "M", "G", "H", "I", "L", "F", "B", "K", "N", "E", "V", "AP", "A1", "WB", "WBP", "WC", "Z1", "X"]

def cellText : Option (Fin 2 × Dir × Fin 20) → String
  | none => "---"
  | some (w, d, q) =>
    toString w.val ++ (match d with | .left => " L " | .right => " R ") ++ stateNames.getD q.val "?"

def tableText : String :=
  "\n".intercalate ((List.finRange 20).map fun q =>
    stateNames.getD q.val "?" ++ ": " ++ cellText (landau4.transition q 0) ++ ", " ++
      cellText (landau4.transition q 1))

theorem tableText_eq : tableText =
    "D: 0 L E, 0 L E\n" ++
    "A: 1 L K, 1 L A\n" ++
    "M: 0 R G, 1 L B\n" ++
    "G: 1 R G, 0 R H\n" ++
    "H: 1 R I, 1 R H\n" ++
    "I: 0 L A, 0 L L\n" ++
    "L: 1 L F, 1 L L\n" ++
    "F: 1 R M, 0 L F\n" ++
    "B: 0 R M, 0 L B\n" ++
    "K: 1 L V, 1 R D\n" ++
    "N: 0 L B, 0 L N\n" ++
    "E: 1 R K, 1 L N\n" ++
    "V: 0 R AP, 1 R A1\n" ++
    "AP: 0 R WBP, 1 R AP\n" ++
    "A1: 0 R WB, 1 R A1\n" ++
    "WB: 1 L WC, 1 R WB\n" ++
    "WBP: 1 L WC, 1 R WB\n" ++
    "WC: 1 L X, 0 L Z1\n" ++
    "Z1: 0 L D, 1 L Z1\n" ++
    "X: ---, 0 R WB" := by
  decide +kernel

/-! ## Checks

The axiom lists below are checked: the build fails if any of them changes. -/

/-- info: 'ConjectureMachines.Landau4.start_25' does not depend on any axioms -/
#guard_msgs in
#print axioms start_25

/--
info: 'ConjectureMachines.Landau4.beeps_finite_iff_not_landau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms beeps_finite_iff_not_landau


/-! ## Sanity check against the simulator

The beep steps of the first four intervals, by direct evaluation of the machine (no proof involved): step
indices `41` (the number `2`, `n = 1`), `318` (the number `5`, `n = 2`) and `12014` (the number `17`,
`n = 4`); the composite `n = 3` (the number `10`) and the first steps before the beeps give none. The
Python simulator (`sim.py`) reports the same beeps at steps `42`, `319` and `12015`, counting from `1`. -/

/-- The step indices below `k` at which the run from `c` (step index `i`) is on the beep cell. -/
def beepList : ℕ → Cfg 20 2 → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, c, i =>
    let rest := match step landau4 c with
      | none => []
      | some c' => beepList k c' (i + 1)
    if c.state == qWBP && c.tape.head == 0 then i :: rest else rest

example : beepList 13000 init 0 = [41, 318, 12014] := by decide +kernel

/-- info: 'ConjectureMachines.Landau4.beepList' does not depend on any axioms -/
#guard_msgs in
#print axioms beepList

end ConjectureMachines.Landau4
