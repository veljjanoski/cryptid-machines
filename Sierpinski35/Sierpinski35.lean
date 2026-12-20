/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
Portions are adapted from google-deepmind/cryptids, Copyright (c) 2026 Google LLC, Apache 2.0 (text
in the file LICENSE-APACHE):
* the tape and step helpers (`B0` to `stepL`), from `Cryptids/ErdosTernary15.lean` (commit 064db44).
  Changes: written for this machine (`Machine 35 2`, where the source has any number of states) and
  for the framework copy in `Sierpinski35/Machines.lean`; `Tape.mkL`, `Tape.mkL_cons`, `Tape.mk'_cons`,
  `Tape.mk'_B0` are `mkL`, `mkL_cons`, `mk'_cons`, `mk'_B0` here; the `eqns` attribute of `nSteps`
  is left out and the proofs use `nSteps_succ` in its place; `mkL_B0` and `nSteps_cons` are added.
* the section "The primality test", from the kernel part of `Cryptids/Goldbach19.lean` (author
  Teruhashisama; pull request 47 of that repository; the file at commit 4f0a40d of
  Teruhashisama/cryptids), by way of the same section of `Riesel/Riesel37.lean` and of
  `Sierpinski/Sierpinski40.lean` in this repository. Changes: written for this machine with our step
  lemmas, blocks (`rep`) and `Run`, in place of `ones` / `zeros`, the scan lemmas and `Reach` /
  `ReachPos`; the entry (`test_entry`: one cell erased), the prime exit (the run stops in `gD`
  reading `0`) and the composite exit (`CompExit`, `kernel_finish_dvd`: the run stops in `gK`
  reading `0`) are restated for this machine; "no divisor from `d` on" is written out in place of
  `NoFactorFrom` and `IsPrime` (`Nat.prime_def_lt'`).
The adapted portions stay under Apache 2.0.
-/
import Sierpinski35.Machines
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
# Sierpinski35

The 35-state machine `sier35` halts on the blank tape if and only if every odd `k < 78557`
has an `n ≥ 1` with `k * 2 ^ n + 1` prime (`halts_sier35_iff`, at the end). The file starts with the
machine and one step lemma per cell, both generated from the table file `sier35.txt`; the proof
follows.
-/

namespace ConjectureMachines.Sierpinski35

open Turing (Dir)
open StateTransition

/-- The 35-state machine. State `i` is row `i` of `sier35.txt`; `f0_0` (`0`) is the start state. -/
def sier35 : Machine 35 2 := Machine.ofRows [
  [some (1, .left, 1), some (0, .right, 5)],  -- 0 = f0_0
  [some (1, .right, 2), some (0, .left, 4)],  -- 1 = f0_1
  [some (0, .right, 4), some (0, .right, 3)],  -- 2 = f0_2
  [some (1, .right, 2), some (1, .right, 6)],  -- 3 = f0_3
  [some (1, .right, 0), some (0, .left, 1)],  -- 4 = f0_4
  [some (1, .right, 2), some (1, .right, 1)],  -- 5 = f0_5
  [some (0, .right, 7), some (1, .right, 32)],  -- 6 = seed23
  [some (1, .right, 12), some (1, .left, 33)],  -- 7 = seed24
  [some (0, .right, 13), some (0, .right, 9)],  -- 8 = H
  [some (0, .right, 10), some (1, .right, 9)],  -- 9 = R1
  [some (1, .left, 11), some (1, .right, 10)],  -- 10 = R2
  [some (0, .left, 12), some (1, .left, 11)],  -- 11 = L1
  [some (1, .right, 8), some (1, .left, 12)],  -- 12 = L2
  [some (0, .left, 18), some (1, .right, 13)],  -- 13 = E
  [some (0, .right, 2), some (0, .right, 15)],  -- 14 = Q
  [some (1, .left, 16), some (1, .right, 15)],  -- 15 = Rq
  [some (1, .left, 14), some (1, .left, 16)],  -- 16 = Lq
  [some (1, .left, 18), some (0, .left, 17)],  -- 17 = W1
  [some (1, .left, 19), some (0, .left, 14)],  -- 18 = W3
  [some (0, .left, 20), some (1, .left, 19)],  -- 19 = X
  [some (1, .left, 21), some (0, .right, 22)],  -- 20 = D0
  [some (1, .left, 34), some (0, .right, 22)],  -- 21 = D1
  [some (0, .right, 8), some (1, .right, 22)],  -- 22 = ret
  [some (0, .right, 24), some (1, .left, 29)],  -- 23 = gM
  [some (1, .right, 24), some (0, .right, 25)],  -- 24 = gG
  [some (1, .right, 26), some (1, .right, 25)],  -- 25 = gH
  [some (0, .left, 30), some (0, .left, 27)],  -- 26 = gI
  [some (1, .left, 28), some (1, .left, 27)],  -- 27 = gL
  [some (1, .right, 23), some (0, .left, 28)],  -- 28 = gF
  [some (0, .right, 23), some (0, .left, 29)],  -- 29 = gB
  [some (1, .left, 31), some (1, .left, 30)],  -- 30 = gA
  [some (1, .right, 13), some (1, .right, 3)],  -- 31 = gK
  [some (0, .left, 17), some (0, .left, 7)],  -- 32 = gD
  [some (0, .left, 29), some (0, .left, 33)],  -- 33 = gN
  [none, some (1, .left, 20)]  -- 34 = Dm
]

/-! ## State names -/

abbrev qf0_0 : Fin 35 := 0
abbrev qf0_1 : Fin 35 := 1
abbrev qf0_2 : Fin 35 := 2
abbrev qf0_3 : Fin 35 := 3
abbrev qf0_4 : Fin 35 := 4
abbrev qf0_5 : Fin 35 := 5
abbrev qseed23 : Fin 35 := 6
abbrev qseed24 : Fin 35 := 7
abbrev qH : Fin 35 := 8
abbrev qR1 : Fin 35 := 9
abbrev qR2 : Fin 35 := 10
abbrev qL1 : Fin 35 := 11
abbrev qL2 : Fin 35 := 12
abbrev qE : Fin 35 := 13
abbrev qQ : Fin 35 := 14
abbrev qRq : Fin 35 := 15
abbrev qLq : Fin 35 := 16
abbrev qW1 : Fin 35 := 17
abbrev qW3 : Fin 35 := 18
abbrev qX : Fin 35 := 19
abbrev qD0 : Fin 35 := 20
abbrev qD1 : Fin 35 := 21
abbrev qret : Fin 35 := 22
abbrev qgM : Fin 35 := 23
abbrev qgG : Fin 35 := 24
abbrev qgH : Fin 35 := 25
abbrev qgI : Fin 35 := 26
abbrev qgL : Fin 35 := 27
abbrev qgF : Fin 35 := 28
abbrev qgB : Fin 35 := 29
abbrev qgA : Fin 35 := 30
abbrev qgK : Fin 35 := 31
abbrev qgD : Fin 35 := 32
abbrev qgN : Fin 35 := 33
abbrev qDm : Fin 35 := 34

/-! ## Tape and step helpers -/

/-- The all-blank half tape. -/
def B0 : ListBlank (Fin 2) := ListBlank.mk []

theorem B0_cons_zero : B0.cons 0 = B0 := ListBlank.cons_head_tail B0

/-- Head on the first cell of `L`. -/
def mkL (L R : ListBlank (Fin 2)) : Tape (Fin 2) := ⟨L.head, L.tail, R⟩

@[simp] theorem mkL_cons (a : Fin 2) (L R : ListBlank (Fin 2)) : mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp [mkL]

@[simp] theorem mk'_cons (a : Fin 2) (L R : ListBlank (Fin 2)) : Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp [Tape.mk']

@[simp] theorem mk'_B0 (L : ListBlank (Fin 2)) : Tape.mk' L B0 = ⟨0, L, B0⟩ := rfl

theorem mkL_B0 (R : ListBlank (Fin 2)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

/-- `n` steps of `M` from `c`, or `none` if `M` halts first. -/
def nSteps (M : Machine 35 2) (n : ℕ) : Cfg 35 2 → Option (Cfg 35 2) :=
  Nat.rec (motive := fun _ => Cfg 35 2 → Option (Cfg 35 2))
    (fun c => some c)
    (fun _ ih c => (step M c).bind ih)
    n

@[simp] theorem nSteps_zero (M : Machine 35 2) (c : Cfg 35 2) : nSteps M 0 c = some c := rfl

@[simp] theorem nSteps_succ (M : Machine 35 2) (n : ℕ) (c : Cfg 35 2) :
    nSteps M (n + 1) c = (step M c).bind (nSteps M n) := rfl

theorem nSteps_reaches {M : Machine 35 2} {n : ℕ} {c c' : Cfg 35 2}
    (h : nSteps M n c = some c') : Reaches (step M) c c' := by
  induction n generalizing c with
  | zero =>
    injection h with h'
    subst h'
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, hstep, hrest⟩ := h
    exact Relation.ReflTransGen.head hstep (ih hrest)

theorem nSteps_add {M : Machine 35 2} (m n : ℕ) (c : Cfg 35 2) :
    nSteps M (m + n) c = (nSteps M m c).bind (nSteps M n) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, nSteps_succ, nSteps_succ]
    cases step M c <;> simp [ih]

theorem nSteps_bind_eq {M : Machine 35 2} {m n : ℕ} {c c₁ c₂ : Cfg 35 2}
    (h₁ : nSteps M m c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (m + n) c = some c₂ := by
  rw [nSteps_add, h₁, Option.bind_some, h₂]

theorem nSteps_cons {M : Machine 35 2} {n : ℕ} {c c₁ c₂ : Cfg 35 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (n + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem step_one {M : Machine 35 2} {c c₁ : Cfg 35 2} (h : step M c = some c₁) :
    nSteps M 1 c = some c₁ := by
  rw [nSteps_succ, h]; rfl

theorem reaches_imp_nSteps {M : Machine 35 2} {a b : Cfg 35 2}
    (h : Reaches (step M) a b) : ∃ k, nSteps M k a = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, nSteps_bind_eq hk (step_one hstep)⟩

theorem nSteps_eq_none_of_step_none {M : Machine 35 2} {k : ℕ} (s : ℕ) {a b : Cfg 35 2}
    (hk : nSteps M k a = some b) (hnone : step M b = none) (hks : k < s) :
    nSteps M s a = none := by
  have hs : s = k + ((s - k - 1) + 1) := by omega
  rw [hs, nSteps_add, hk, Option.bind_some, nSteps_succ, hnone, Option.bind_none]

theorem stepR {q q' : Fin 35} {a b : Fin 2}
    (h : sier35.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step sier35 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 35} {a b : Fin 2}
    (h : sier35.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step sier35 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-! ## Transition table, one lemma per cell -/

theorem sf0_0_0 (L R) : step sier35 ⟨qf0_0, ⟨0, L, R⟩⟩ = some ⟨qf0_1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sf0_0_1 (L R) : step sier35 ⟨qf0_0, ⟨1, L, R⟩⟩ = some ⟨qf0_5, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf0_1_0 (L R) : step sier35 ⟨qf0_1, ⟨0, L, R⟩⟩ = some ⟨qf0_2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf0_1_1 (L R) : step sier35 ⟨qf0_1, ⟨1, L, R⟩⟩ = some ⟨qf0_4, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sf0_2_0 (L R) : step sier35 ⟨qf0_2, ⟨0, L, R⟩⟩ = some ⟨qf0_4, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf0_2_1 (L R) : step sier35 ⟨qf0_2, ⟨1, L, R⟩⟩ = some ⟨qf0_3, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf0_3_0 (L R) : step sier35 ⟨qf0_3, ⟨0, L, R⟩⟩ = some ⟨qf0_2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf0_3_1 (L R) : step sier35 ⟨qf0_3, ⟨1, L, R⟩⟩ = some ⟨qseed23, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf0_4_0 (L R) : step sier35 ⟨qf0_4, ⟨0, L, R⟩⟩ = some ⟨qf0_0, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf0_4_1 (L R) : step sier35 ⟨qf0_4, ⟨1, L, R⟩⟩ = some ⟨qf0_1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sf0_5_0 (L R) : step sier35 ⟨qf0_5, ⟨0, L, R⟩⟩ = some ⟨qf0_2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf0_5_1 (L R) : step sier35 ⟨qf0_5, ⟨1, L, R⟩⟩ = some ⟨qf0_1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sseed23_0 (L R) : step sier35 ⟨qseed23, ⟨0, L, R⟩⟩ = some ⟨qseed24, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sseed23_1 (L R) : step sier35 ⟨qseed23, ⟨1, L, R⟩⟩ = some ⟨qgD, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sseed24_0 (L R) : step sier35 ⟨qseed24, ⟨0, L, R⟩⟩ = some ⟨qL2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sseed24_1 (L R) : step sier35 ⟨qseed24, ⟨1, L, R⟩⟩ = some ⟨qgN, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sH_0 (L R) : step sier35 ⟨qH, ⟨0, L, R⟩⟩ = some ⟨qE, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sH_1 (L R) : step sier35 ⟨qH, ⟨1, L, R⟩⟩ = some ⟨qR1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sR1_0 (L R) : step sier35 ⟨qR1, ⟨0, L, R⟩⟩ = some ⟨qR2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sR1_1 (L R) : step sier35 ⟨qR1, ⟨1, L, R⟩⟩ = some ⟨qR1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sR2_0 (L R) : step sier35 ⟨qR2, ⟨0, L, R⟩⟩ = some ⟨qL1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sR2_1 (L R) : step sier35 ⟨qR2, ⟨1, L, R⟩⟩ = some ⟨qR2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sL1_0 (L R) : step sier35 ⟨qL1, ⟨0, L, R⟩⟩ = some ⟨qL2, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL1_1 (L R) : step sier35 ⟨qL1, ⟨1, L, R⟩⟩ = some ⟨qL1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL2_0 (L R) : step sier35 ⟨qL2, ⟨0, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sL2_1 (L R) : step sier35 ⟨qL2, ⟨1, L, R⟩⟩ = some ⟨qL2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sE_0 (L R) : step sier35 ⟨qE, ⟨0, L, R⟩⟩ = some ⟨qW3, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sE_1 (L R) : step sier35 ⟨qE, ⟨1, L, R⟩⟩ = some ⟨qE, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sQ_0 (L R) : step sier35 ⟨qQ, ⟨0, L, R⟩⟩ = some ⟨qf0_2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sQ_1 (L R) : step sier35 ⟨qQ, ⟨1, L, R⟩⟩ = some ⟨qRq, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sRq_0 (L R) : step sier35 ⟨qRq, ⟨0, L, R⟩⟩ = some ⟨qLq, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sRq_1 (L R) : step sier35 ⟨qRq, ⟨1, L, R⟩⟩ = some ⟨qRq, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sLq_0 (L R) : step sier35 ⟨qLq, ⟨0, L, R⟩⟩ = some ⟨qQ, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sLq_1 (L R) : step sier35 ⟨qLq, ⟨1, L, R⟩⟩ = some ⟨qLq, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sW1_0 (L R) : step sier35 ⟨qW1, ⟨0, L, R⟩⟩ = some ⟨qW3, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sW1_1 (L R) : step sier35 ⟨qW1, ⟨1, L, R⟩⟩ = some ⟨qW1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sW3_0 (L R) : step sier35 ⟨qW3, ⟨0, L, R⟩⟩ = some ⟨qX, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sW3_1 (L R) : step sier35 ⟨qW3, ⟨1, L, R⟩⟩ = some ⟨qQ, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sX_0 (L R) : step sier35 ⟨qX, ⟨0, L, R⟩⟩ = some ⟨qD0, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sX_1 (L R) : step sier35 ⟨qX, ⟨1, L, R⟩⟩ = some ⟨qX, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD0_0 (L R) : step sier35 ⟨qD0, ⟨0, L, R⟩⟩ = some ⟨qD1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD0_1 (L R) : step sier35 ⟨qD0, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sD1_0 (L R) : step sier35 ⟨qD1, ⟨0, L, R⟩⟩ = some ⟨qDm, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD1_1 (L R) : step sier35 ⟨qD1, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sret_0 (L R) : step sier35 ⟨qret, ⟨0, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sret_1 (L R) : step sier35 ⟨qret, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgM_0 (L R) : step sier35 ⟨qgM, ⟨0, L, R⟩⟩ = some ⟨qgG, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sgM_1 (L R) : step sier35 ⟨qgM, ⟨1, L, R⟩⟩ = some ⟨qgB, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgG_0 (L R) : step sier35 ⟨qgG, ⟨0, L, R⟩⟩ = some ⟨qgG, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgG_1 (L R) : step sier35 ⟨qgG, ⟨1, L, R⟩⟩ = some ⟨qgH, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sgH_0 (L R) : step sier35 ⟨qgH, ⟨0, L, R⟩⟩ = some ⟨qgI, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgH_1 (L R) : step sier35 ⟨qgH, ⟨1, L, R⟩⟩ = some ⟨qgH, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgI_0 (L R) : step sier35 ⟨qgI, ⟨0, L, R⟩⟩ = some ⟨qgA, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgI_1 (L R) : step sier35 ⟨qgI, ⟨1, L, R⟩⟩ = some ⟨qgL, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgL_0 (L R) : step sier35 ⟨qgL, ⟨0, L, R⟩⟩ = some ⟨qgF, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgL_1 (L R) : step sier35 ⟨qgL, ⟨1, L, R⟩⟩ = some ⟨qgL, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgF_0 (L R) : step sier35 ⟨qgF, ⟨0, L, R⟩⟩ = some ⟨qgM, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgF_1 (L R) : step sier35 ⟨qgF, ⟨1, L, R⟩⟩ = some ⟨qgF, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgB_0 (L R) : step sier35 ⟨qgB, ⟨0, L, R⟩⟩ = some ⟨qgM, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sgB_1 (L R) : step sier35 ⟨qgB, ⟨1, L, R⟩⟩ = some ⟨qgB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgA_0 (L R) : step sier35 ⟨qgA, ⟨0, L, R⟩⟩ = some ⟨qgK, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgA_1 (L R) : step sier35 ⟨qgA, ⟨1, L, R⟩⟩ = some ⟨qgA, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgK_0 (L R) : step sier35 ⟨qgK, ⟨0, L, R⟩⟩ = some ⟨qE, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgK_1 (L R) : step sier35 ⟨qgK, ⟨1, L, R⟩⟩ = some ⟨qf0_3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgD_0 (L R) : step sier35 ⟨qgD, ⟨0, L, R⟩⟩ = some ⟨qW1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgD_1 (L R) : step sier35 ⟨qgD, ⟨1, L, R⟩⟩ = some ⟨qseed24, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgN_0 (L R) : step sier35 ⟨qgN, ⟨0, L, R⟩⟩ = some ⟨qgB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgN_1 (L R) : step sier35 ⟨qgN, ⟨1, L, R⟩⟩ = some ⟨qgN, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sDm_0 (L R : ListBlank (Fin 2)) : step sier35 ⟨qDm, ⟨0, L, R⟩⟩ = none := rfl
theorem sDm_1 (L R) : step sier35 ⟨qDm, ⟨1, L, R⟩⟩ = some ⟨qD0, mkL L (R.cons 1)⟩ :=
  stepL rfl L R

/-! ## Blocks -/

/-- `k` cells holding `a` in front of `L` (nearest first). -/
def rep (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  ListBlank.append (List.replicate k a) L

theorem rep_zero (a : Fin 2) (L : ListBlank (Fin 2)) : rep a 0 L = L := rfl

theorem rep_succ (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) : rep a (k + 1) L = (rep a k L).cons a :=
  rfl

theorem rep_succ' (a : Fin 2) (k : ℕ) (L : ListBlank (Fin 2)) : rep a (k + 1) L = rep a k (L.cons a) := by
  rw [rep, List.replicate_succ', ListBlank.append_assoc]
  rfl

theorem rep_add (a : Fin 2) (j k : ℕ) (L : ListBlank (Fin 2)) : rep a (j + k) L = rep a j (rep a k L) := by
  rw [rep, List.replicate_add, ListBlank.append_assoc]
  rfl

/-! ## Seed: from the blank tape to the first test entry -/

set_option maxRecDepth 4000 in
/-- From the blank tape the machine reaches, after 369 steps, the first test entry: `Q` reads the
`0` between `K` and `B`, the tape is `C 0 K 0 B` with `K = 111` (`k + 2` cells for `k = 1`),
`B = 1111` (`k * 2 ^ n + 2` cells for `n = 1`) and `C` the counter `39268`: nearest the head its
bits 0 and 1, then seven groups, each a marker `1` and then two bits, least significant first. The
left part is listed nearest first. (This is the only step of the start-up where `Q` reads a `0`.) -/
theorem seed_369 : nSteps sier35 369 init =
    some ⟨qQ, ⟨0, ListBlank.mk [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0,
      1, 0, 1], ListBlank.mk [1, 1, 1, 1]⟩⟩ := by
  rfl

/-! ## Sweeps and chained runs -/

/-- A state that reads `a`, writes `b` and moves right to itself crosses `k` cells `a`. -/
theorem sweepR {q : Fin 35} {a b : Fin 2}
    (h : ∀ L R, step sier35 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons b) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps sier35 k ⟨q, Tape.mk' L (rep a k R)⟩ = some ⟨q, Tape.mk' (rep b k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mk'_cons, h, Option.bind_some, ih, rep_succ']

/-- A state that reads `a`, writes `b` and moves left to itself crosses `k` cells `a`. -/
theorem sweepL {q : Fin 35} {a b : Fin 2}
    (h : ∀ L R, step sier35 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, mkL L (R.cons b)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps sier35 k ⟨q, mkL (rep a k L) R⟩ = some ⟨q, mkL L (rep b k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mkL_cons, h, Option.bind_some, ih, rep_succ']

/-- `c` reaches `c'` in some number of steps. -/
def Run (c c' : Cfg 35 2) : Prop := ∃ k, nSteps sier35 k c = some c'

theorem Run.refl (c : Cfg 35 2) : Run c c := ⟨0, rfl⟩

theorem Run.trans {c c₁ c₂ : Cfg 35 2} (h₁ : Run c c₁) (h₂ : Run c₁ c₂) : Run c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, nSteps_bind_eq h₁ h₂⟩

theorem Run.step {c c₁ c₂ : Cfg 35 2} (h₁ : step sier35 c = some c₁) (h₂ : Run c₁ c₂) : Run c c₂ :=
  Run.trans ⟨1, step_one h₁⟩ h₂

theorem Run.sweep {k : ℕ} {c c₁ c₂ : Cfg 35 2} (h₁ : nSteps sier35 k c = some c₁) (h₂ : Run c₁ c₂) :
    Run c c₂ :=
  Run.trans ⟨k, h₁⟩ h₂

theorem Run.eq {c c₁ : Cfg 35 2} (h : c = c₁) : Run c c₁ := h ▸ Run.refl c

/-! ## The primality test (states `gM gG gH gI gL gF gB gA gK gD gN` and the cells `(f0_2, 1)`,
`(f0_3, 1)`, `(seed23, 1)`, `(seed24, 1)`)

This is the 14-state primality kernel of the 19-state Goldbach machine `goldbach_19` (Teruhashisama).
Our table has eleven of its states and the `1`-cells of four more, which are also cells of the
start-up states: `(f0_2, 1)` erases the block's first cell, `(f0_3, 1)` and `(seed23, 1)` step over
two cells (the first divisor is `2`), and `(seed24, 1)` is the cell that `gD` reaches. Two cells are
changed: the exits `(gD, 0)`, which leads into our prime path, and `(gK, 0)`, which leads into our
doubling.
The statements and the proofs of this section are adapted from the kernel part of
`Cryptids/Goldbach19.lean` in google-deepmind/cryptids pull request 47 (author Teruhashisama;
Apache 2.0, text in the file LICENSE-APACHE), by way of the same section of
`Riesel/Riesel37.lean` and `Sierpinski/Sierpinski40.lean`: the configurations `stage3Cfg` and
`kernelCfg`, the lemmas `stage3_enter_kernel` to `stage3_loop` and their invariants. Changes: written
for this machine with our step lemmas, blocks (`rep`) and `Run`; the entry erases one cell
(`test_entry`); the prime exit stops in `gD` reading the `0` right of the block (here `(gD, 0)`
moves left into the prime path); the composite exit stops in `gK` reading a `0` inside the block
(`CompExit`: only the block's length is kept, not the position; here `(gK, 0) = 1 R E` fills the
cell); "no divisor from `d` on" is written out instead of `NoFactorFrom`.

The test divides the block of `p` ones by `d = 2, 3, ...`. The divisor is the split counter
`1^a 0 1^b` (`a + b = d`) at the left end of the block, the rest `1^r` of the dividend is right of
the head. One pass takes `d` cells off the rest again and again (`kernel_loop`); when the rest is
used up, either the counter is whole (`d` divides `p`: composite exit) or not (the next divisor,
`stage3_loop`). When the divisor has grown to the whole block (`r = 0`), `p` is prime. -/

/-- `gD` on the first cell of the rest `1^r` of the dividend; left of the head the divisor counter
(`b` ones, a `0`, `a` ones, a `0`), then `L`; right of the block a `0`, then `R`. -/
def stage3Cfg (a b r : ℕ) (L R : ListBlank (Fin 2)) : Cfg 35 2 :=
  ⟨qgD, Tape.mk' (rep 1 b ((rep 1 a (L.cons 0)).cons 0)) (rep 1 r (R.cons 0))⟩

/-- `gM` reading a `0` inside a pass: left of the head `u` ones, a `0`, `L`; right of it `v` zeros,
`m` ones, a `0`, `q` ones, a `0`, `R`. -/
def kernelCfg (u v m q : ℕ) (L R : ListBlank (Fin 2)) : Cfg 35 2 :=
  ⟨qgM, ⟨0, rep 1 u (L.cons 0), rep 0 v (rep 1 m ((rep 1 q (R.cons 0)).cons 0))⟩⟩

/-- A new divisor starts its pass. -/
theorem stage3_enter_kernel (a b r' : ℕ) (L R : ListBlank (Fin 2)) :
    Run (stage3Cfg a (b + 2) (r' + 1) L R) (kernelCfg 0 (a + b + 1) 1 r' L R) := by
  unfold stage3Cfg kernelCfg
  rw [rep_succ 1 r', mk'_cons]
  refine Run.step (sgD_1 _ _) ?_
  rw [rep_succ 1 (b + 1), mkL_cons]
  refine Run.step (sseed24_1 _ _) ?_
  refine Run.sweep (sweepL sgN_1 (b + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sgN_0 _ _) ?_
  refine Run.sweep (sweepL sgB_1 a _ _) ?_
  rw [mkL_cons]
  refine Run.step (sgB_0 _ _) ?_
  rw [← rep_succ 0 (b + 1), ← rep_add, show a + (b + 1 + 1) = a + b + 1 + 1 by omega,
    rep_succ 0 (a + b + 1), mk'_cons]
  exact Run.refl _

/-- The first half of a step of the pass, while the rest is not empty: one cell moves from the rest
to the middle block, `gF` comes back to the zeros. -/
theorem kernel_sweep_q_succ (u v m q' : ℕ) (L R : ListBlank (Fin 2)) :
    Run (kernelCfg u v (m + 1) (q' + 1) L R)
      ⟨qgF, mkL (rep 1 v ((rep 1 u (L.cons 0)).cons 0))
        (rep 1 (m + 2) ((rep 1 q' (R.cons 0)).cons 0))⟩ := by
  unfold kernelCfg
  refine Run.step (sgM_0 _ _) ?_
  refine Run.sweep (sweepR sgG_0 v _ _) ?_
  rw [rep_succ 1 m, mk'_cons]
  refine Run.step (sgG_1 _ _) ?_
  refine Run.sweep (sweepR sgH_1 m _ _) ?_
  rw [mk'_cons]
  refine Run.step (sgH_0 _ _) ?_
  rw [rep_succ 1 q', mk'_cons]
  refine Run.step (sgI_1 _ _) ?_
  rw [← rep_succ 1 m]
  refine Run.sweep (sweepL sgL_1 (m + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sgL_0 _ _) ?_
  exact Run.refl _

/-- A step of the pass with zeros left in the counter. -/
theorem kernel_step_v_succ (u v' m q' : ℕ) (L R : ListBlank (Fin 2)) :
    Run (kernelCfg u (v' + 1) (m + 1) (q' + 1) L R) (kernelCfg (u + 1) v' (m + 2) q' L R) := by
  refine (kernel_sweep_q_succ u (v' + 1) m q' L R).trans ?_
  unfold kernelCfg
  refine Run.sweep (sweepL sgF_1 (v' + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sgF_0 _ _) ?_
  rw [rep_succ 0 v', mk'_cons]
  exact Run.refl _

/-- A step of the pass with no zero left in the counter: the counter starts again. -/
theorem kernel_step_v_zero (u m q' : ℕ) (L R : ListBlank (Fin 2)) :
    Run (kernelCfg u 0 (m + 1) (q' + 1) L R) (kernelCfg 0 u (m + 2) q' L R) := by
  refine (kernel_sweep_q_succ u 0 m q' L R).trans ?_
  unfold kernelCfg
  rw [rep_zero 1 ((rep 1 u (L.cons 0)).cons 0), mkL_cons]
  refine Run.step (sgF_0 _ _) ?_
  rw [rep_succ 1 (m + 1), mk'_cons]
  refine Run.step (sgM_1 _ _) ?_
  rw [← rep_succ 1 u]
  refine Run.sweep (sweepL sgB_1 (u + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sgB_0 _ _) ?_
  rw [rep_succ 0 u, mk'_cons]
  exact Run.refl _

/-- The end of the pass (the rest is empty): `gK` reads the counter's last cell. -/
theorem kernel_sweep_q_zero (u v m : ℕ) (L R : ListBlank (Fin 2)) :
    Run (kernelCfg u v (m + 1) 0 L R)
      ⟨qgK, mkL (rep 1 v ((rep 1 u (L.cons 0)).cons 0)) (rep 1 (m + 2) (R.cons 0))⟩ := by
  unfold kernelCfg
  refine Run.step (sgM_0 _ _) ?_
  refine Run.sweep (sweepR sgG_0 v _ _) ?_
  rw [rep_succ 1 m, mk'_cons]
  refine Run.step (sgG_1 _ _) ?_
  refine Run.sweep (sweepR sgH_1 m _ _) ?_
  rw [mk'_cons]
  refine Run.step (sgH_0 _ _) ?_
  rw [rep_zero 1 (R.cons 0), mk'_cons]
  refine Run.step (sgI_0 _ _) ?_
  rw [← rep_succ 1 m]
  refine Run.sweep (sweepL sgA_1 (m + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sgA_0 _ _) ?_
  exact Run.refl _

/-- The divisor divides: `gK` reads the counter's `0`; the rest of the block is whole. -/
theorem kernel_finish_dvd (u m : ℕ) (L R : ListBlank (Fin 2)) :
    Run (kernelCfg u 0 (m + 1) 0 L R)
      ⟨qgK, ⟨0, rep 1 u (L.cons 0), rep 1 (m + 2) (R.cons 0)⟩⟩ := by
  refine (kernel_sweep_q_zero u 0 m L R).trans ?_
  rw [rep_zero 1 ((rep 1 u (L.cons 0)).cons 0), mkL_cons]
  exact Run.refl _

/-- The divisor does not divide: the next divisor (`(gK, 1)`, `(f0_3, 1)`, `(seed23, 1)`). -/
theorem kernel_finish_not_dvd (u v' m : ℕ) (L R : ListBlank (Fin 2)) :
    Run (kernelCfg u (v' + 1) (m + 1) 0 L R) (stage3Cfg u (v' + 3) m L R) := by
  refine (kernel_sweep_q_zero u (v' + 1) m L R).trans ?_
  unfold stage3Cfg
  rw [rep_succ 1 v', mkL_cons]
  refine Run.step (sgK_1 _ _) ?_
  rw [rep_succ 1 (m + 1), mk'_cons]
  refine Run.step (sf0_3_1 _ _) ?_
  rw [rep_succ 1 m, mk'_cons]
  refine Run.step (sseed23_1 _ _) ?_
  exact Run.refl _

theorem not_dvd_of_rem {d k r : ℕ} (hr1 : 0 < r) (hr2 : r < d) : ¬ (d ∣ k * d + r) := by
  intro ⟨q, hq⟩
  rcases Nat.lt_or_ge k q with hlt | hge
  · have h1 : d * (k + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d k] at h1
    omega
  · have h2 : d * q ≤ d * k := Nat.mul_le_mul_left d hge
    rw [Nat.mul_comm d k] at h2
    omega

/-- The composite exit: from `c` the machine reaches `gK` reading a `0` inside the block, whose
other `p` cells are ones (`u` of them left of the head, `w` right of it); a `0` and `L` left of the
block, a `0` and `R` right of it. -/
def CompExit (c : Cfg 35 2) (p : ℕ) (L R : ListBlank (Fin 2)) : Prop :=
  ∃ u w, u + w = p ∧ Run c ⟨qgK, ⟨0, rep 1 u (L.cons 0), rep 1 w (R.cons 0)⟩⟩

theorem CompExit.of_run {c c' : Cfg 35 2} {p : ℕ} {L R : ListBlank (Fin 2)} (h : Run c c')
    (h' : CompExit c' p L R) : CompExit c p L R := by
  obtain ⟨u, w, huw, hr⟩ := h'
  exact ⟨u, w, huw, h.trans hr⟩

/-- One pass for the divisor `d = u + v + 1`: `m + 1 ≡ u + 1 (mod d)` cells are done, `q` are left. -/
theorem kernel_loop (q : ℕ) :
    ∀ (u v m k d p : ℕ) (L R : ListBlank (Fin 2)),
      u + v + 1 = d →
      m + 1 = k * d + u + 1 →
      d + (m + 1) + q = p →
      (d ∣ p → CompExit (kernelCfg u v (m + 1) q L R) p L R) ∧
      (¬ d ∣ p →
        ∃ a b : ℕ, a + b = d + 1 ∧ 2 ≤ b ∧ (d + 1 = p → a = 0) ∧
          Run (kernelCfg u v (m + 1) q L R) (stage3Cfg a b (p - (d + 1)) L R)) := by
  induction q with
  | zero =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hdvd : d ∣ p := by
        refine ⟨k + 2, ?_⟩
        rw [Nat.mul_add, Nat.mul_comm d k]
        omega
      constructor
      · intro _
        exact ⟨u, m + 2, by omega, kernel_finish_dvd u m L R⟩
      · intro hndvd
        exact absurd hdvd hndvd
    | succ v' =>
      have hndvd : ¬ d ∣ p := by
        have hpEq : p = (k + 1) * d + (u + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [hpEq]
        exact not_dvd_of_rem (by omega) (by omega)
      constructor
      · intro hdvd
        exact absurd hdvd hndvd
      · intro _
        refine ⟨u, v' + 3, by omega, by omega, fun hdp => by omega, ?_⟩
        rw [show p - (d + 1) = m by omega]
        exact kernel_finish_not_dvd u v' m L R
  | succ q' ih =>
    intro u v m k d p L R huv hmod hsum
    cases v with
    | zero =>
      have hstep := kernel_step_v_zero u m q' L R
      have hrec := ih 0 u (m + 1) (k + 1) d p L R (by omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega) (by omega)
      constructor
      · intro hdvd
        exact (hrec.1 hdvd).of_run hstep
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, hstep.trans hreach⟩
    | succ v' =>
      have hstep := kernel_step_v_succ u v' m q' L R
      have hrec := ih (u + 1) v' (m + 1) k d p L R (by omega) (by omega) (by omega)
      constructor
      · intro hdvd
        exact (hrec.1 hdvd).of_run hstep
      · intro hndvd
        obtain ⟨a, b, hab, hb, hzero, hreach⟩ := hrec.2 hndvd
        exact ⟨a, b, hab, hb, hzero, hstep.trans hreach⟩

/-- The divisors from `d = a + b` on, with `r` cells of rest (`d + r = p`): if no `x` with
`d ≤ x < p` divides `p`, the divisor grows to the whole block (`gD` reads the `0` right of it);
otherwise the composite exit. -/
theorem stage3_loop (r : ℕ) :
    ∀ (a b d p : ℕ) (L R : ListBlank (Fin 2)),
      a + b = d →
      2 ≤ b →
      d + r = p →
      (r = 0 → a = 0) →
      ((∀ x, d ≤ x → x < p → ¬ x ∣ p) → Run (stage3Cfg a b r L R) (stage3Cfg 0 p 0 L R)) ∧
      (¬ (∀ x, d ≤ x → x < p → ¬ x ∣ p) → CompExit (stage3Cfg a b r L R) p L R) := by
  induction r with
  | zero =>
    intro a b d p L R hab hb hsum hzero
    have ha : a = 0 := hzero rfl
    have hbp : b = p := by omega
    constructor
    · intro _
      rw [ha, hbp]
      exact Run.refl _
    · intro hnf
      exfalso
      exact hnf (fun x hx1 hx2 _ => by omega)
  | succ r' ih =>
    intro a b d p L R hab hb hsum _
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have henter := stage3_enter_kernel a b' r' L R
    have hker := kernel_loop r' 0 (a + b' + 1) 0 0 d p L R (by omega) (by omega) (by omega)
    constructor
    · intro hnf
      have hnd : ¬ d ∣ p := hnf d le_rfl (by omega)
      obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hnd
      rw [show p - (d + 1) = r' by omega] at hnext
      have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
      exact henter.trans (hnext.trans (hrec.1 (fun x hx1 hx2 => hnf x (by omega) hx2)))
    · intro hnf
      by_cases hd : d ∣ p
      · exact (hker.1 hd).of_run henter
      · obtain ⟨a1, b1, hab1, hb1, hzero1, hnext⟩ := hker.2 hd
        rw [show p - (d + 1) = r' by omega] at hnext
        have hrec := ih a1 b1 (d + 1) p L R hab1 hb1 (by omega) (fun hr0 => hzero1 (by omega))
        have hnf' : ¬ (∀ x, d + 1 ≤ x → x < p → ¬ x ∣ p) := by
          intro hall
          apply hnf
          intro x hx1 hx2
          rcases Nat.eq_or_lt_of_le hx1 with rfl | hgt
          · exact hd
          · exact hall x (by omega) hx2
        exact (hrec.2 hnf').of_run (henter.trans hnext)

/-- The test entry: `f0_2` erases the block's first cell (the cell `(f0_2, 1)`), then `(f0_3, 1)` and
`(seed23, 1)` step over two cells: the first divisor is `2`. -/
theorem test_entry (p' : ℕ) (Lg R : ListBlank (Fin 2)) :
    Run ⟨qf0_2, Tape.mk' (Lg.cons 0) (rep 1 (p' + 3) (R.cons 0))⟩ (stage3Cfg 0 2 p' Lg R) := by
  unfold stage3Cfg
  rw [rep_succ 1 (p' + 2), mk'_cons]
  refine Run.step (sf0_2_1 _ _) ?_
  rw [rep_succ 1 (p' + 1), mk'_cons]
  refine Run.step (sf0_3_1 _ _) ?_
  rw [rep_succ 1 p', mk'_cons]
  refine Run.step (sseed23_1 _ _) ?_
  exact Run.refl _

/-- The test on a prime: `gD` reads the `0` right of the block, whose first cell is `0`. -/
theorem test_prime {p : ℕ} (hp : Nat.Prime p) (Lg : ListBlank (Fin 2)) :
    Run ⟨qf0_2, Tape.mk' (Lg.cons 0) (rep 1 (p + 1) B0)⟩
      ⟨qgD, ⟨0, rep 1 p ((Lg.cons 0).cons 0), B0⟩⟩ := by
  obtain ⟨hp2, hnf⟩ := Nat.prime_def_lt'.mp hp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := test_entry p' Lg B0
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) Lg B0 rfl (by omega) (by omega)
    (fun _ => rfl)).1 (fun x hx1 hx2 => hnf x hx1 hx2)
  have h := h1.trans h2
  unfold stage3Cfg at h
  rw [B0_cons_zero] at h
  exact h

/-- The test on a composite: `gK` reads a `0` inside the block; its other `p` cells are ones. -/
theorem test_comp {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ Nat.Prime p) (Lg : ListBlank (Fin 2)) :
    ∃ u w, u + w = p ∧
      Run ⟨qf0_2, Tape.mk' (Lg.cons 0) (rep 1 (p + 1) B0)⟩
        ⟨qgK, ⟨0, rep 1 u (Lg.cons 0), rep 1 w B0⟩⟩ := by
  have hnf : ¬ (∀ x, 2 ≤ x → x < p → ¬ x ∣ p) := fun h => hnp (Nat.prime_def_lt'.mpr ⟨hp2, h⟩)
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := test_entry p' Lg B0
  obtain ⟨u, w, huw, hr⟩ := (stage3_loop p' 0 2 2 (p' + 2) Lg B0 rfl (by omega)
    (by omega) (fun _ => rfl)).2 hnf
  have h := h1.trans hr
  rw [B0_cons_zero] at h
  exact ⟨u, w, huw, h⟩

/-! ## Copy and doubling (states `H R1 R2 L1 L2`, `E`, `W3`, `Q Rq Lq`)

Copy: `H` on a cell `1` of `K` writes a hole `0`; `R1` runs right over the rest of `K` to the
separator, `R2` over the new block to the blank and appends one `1`; `L1` runs back to the
separator, `L2` to the hole and refills it; `H` is on the next cell of `K`. When `H` reads the
separator, `K` is copied: `(H, 0) = 0 R E`.

`E` runs right over the block and steps back onto its last cell, in `W3`; `(W3, 1) = 0 L Q` erases
that cell and `Q` is on the cell to its left. So the block loses one cell: `m = B - 1` ones are left.

Doubling in place: `Q` on a cell `1` writes a hole `0`; `Rq` runs right to the blank and appends one
`1`; `Lq` runs back to the hole, refills it and steps left: `Q` is on the next cell to the left. When
`Q` reads the `0` left of the block, the block is twice as long and its left end has not moved. -/

/-- One trip of the copy: `H` on a cell `1` of `K`, `r` more cells of `K` right of it, the
separator, a new block of `t` ones, then blank. -/
theorem copy_trip (X : ListBlank (Fin 2)) (r t : ℕ) :
    Run ⟨qH, ⟨1, X, rep 1 r ((rep 1 t B0).cons 0)⟩⟩
        ⟨qH, Tape.mk' (X.cons 1) (rep 1 r ((rep 1 (t + 1) B0).cons 0))⟩ := by
  refine Run.step (sH_1 _ _) ?_
  refine Run.sweep (sweepR sR1_1 r _ _) ?_
  rw [mk'_cons]
  refine Run.step (sR1_0 _ _) ?_
  refine Run.sweep (sweepR sR2_1 t _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR2_0 _ _) ?_
  refine Run.sweep (sweepL sL1_1 t _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_0 _ _) ?_
  refine Run.sweep (sweepL sL2_1 r _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL2_0 _ _) ?_
  rw [← rep_succ']
  exact Run.refl _

/-- The copy over `r` cells of `K`: the block grows by `r`, and `H` reads the separator. -/
theorem copy_loop : ∀ (r t : ℕ) (X : ListBlank (Fin 2)),
    Run ⟨qH, Tape.mk' X (rep 1 r ((rep 1 t B0).cons 0))⟩ ⟨qH, ⟨0, rep 1 r X, rep 1 (t + r) B0⟩⟩
  | 0, t, X => by
    show Run ⟨qH, Tape.mk' X ((rep 1 t B0).cons 0)⟩ ⟨qH, ⟨0, X, rep 1 t B0⟩⟩
    rw [mk'_cons]
    exact Run.refl _
  | r + 1, t, X => by
    have h1 : (⟨qH, Tape.mk' X (rep 1 (r + 1) ((rep 1 t B0).cons 0))⟩ : Cfg 35 2) =
        ⟨qH, ⟨1, X, rep 1 r ((rep 1 t B0).cons 0)⟩⟩ := by rw [rep_succ, mk'_cons]
    rw [h1]
    refine Run.trans (copy_trip X r t) ?_
    have h := copy_loop r (t + 1) (X.cons 1)
    have e1 : rep 1 r (X.cons 1) = rep 1 (r + 1) X := (rep_succ' 1 r X).symm
    have e2 : t + 1 + r = t + (r + 1) := by omega
    rw [e1, e2] at h
    exact h

/-- One trip of the doubling: `Q` on a cell `1`, right of it `2 j` ones, then blank. -/
theorem double_trip (X : ListBlank (Fin 2)) (j : ℕ) :
    Run ⟨qQ, ⟨1, X, rep 1 (2 * j) B0⟩⟩ ⟨qQ, mkL X (rep 1 (2 * j + 2) B0)⟩ := by
  refine Run.step (sQ_1 _ _) ?_
  refine Run.sweep (sweepR sRq_1 (2 * j) _ _) ?_
  rw [mk'_B0]
  refine Run.step (sRq_0 _ _) ?_
  refine Run.sweep (sweepL sLq_1 (2 * j) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sLq_0 _ _) ?_
  rw [← rep_succ', ← rep_succ]
  exact Run.refl _

/-- The doubling: `Q` on the last of `m` ones (left of them a `0`), right of it `2 j` ones. At the
end `Q` reads that `0` and the block has `2 (j + m)` ones. -/
theorem double_loop : ∀ (m j : ℕ) (X : ListBlank (Fin 2)),
    Run ⟨qQ, mkL (rep 1 m (X.cons 0)) (rep 1 (2 * j) B0)⟩ ⟨qQ, ⟨0, X, rep 1 (2 * (j + m)) B0⟩⟩
  | 0, j, X => by
    show Run ⟨qQ, mkL (X.cons 0) (rep 1 (2 * j) B0)⟩ ⟨qQ, ⟨0, X, rep 1 (2 * j) B0⟩⟩
    rw [mkL_cons]
    exact Run.refl _
  | m + 1, j, X => by
    have h1 : (⟨qQ, mkL (rep 1 (m + 1) (X.cons 0)) (rep 1 (2 * j) B0)⟩ : Cfg 35 2) =
        ⟨qQ, ⟨1, rep 1 m (X.cons 0), rep 1 (2 * j) B0⟩⟩ := by rw [rep_succ, mkL_cons]
    rw [h1]
    refine Run.trans (double_trip _ j) ?_
    have h := double_loop m (j + 1) X
    have e1 : 2 * (j + 1) = 2 * j + 2 := by omega
    have e2 : j + 1 + m = j + (m + 1) := by omega
    rw [e1, e2] at h
    exact h

/-- From `E` on a block (`u` ones left of the head, `w` from the head on, blank beyond; left of the
block a `0`), `u + w = m + 1`: `E` runs to the end of the block and steps back, `W3` erases the last
cell, and the doubling ends with `Q` on the `0` left of the block, the block `2 m` ones long. -/
theorem scan_double (X : ListBlank (Fin 2)) (u w m : ℕ) (h : u + w = m + 1) :
    Run ⟨qE, Tape.mk' (rep 1 u (X.cons 0)) (rep 1 w B0)⟩ ⟨qQ, ⟨0, X, rep 1 (2 * m) B0⟩⟩ := by
  refine Run.sweep (sweepR sE_1 w _ _) ?_
  rw [mk'_B0]
  refine Run.step (sE_0 _ _) ?_
  rw [B0_cons_zero, ← rep_add, show w + u = m + 1 by omega, rep_succ, mkL_cons]
  refine Run.step (sW3_1 _ _) ?_
  rw [B0_cons_zero]
  have h2 := double_loop m 0 X
  have e0 : rep 1 (2 * 0) B0 = B0 := rfl
  have e : 2 * (0 + m) = 2 * m := by omega
  rw [e0, e] at h2
  exact h2

/-- A new block: `H` on the first of `r + 1` cells of `K` (blank beyond `K`). `K` is copied, the copy
loses its last cell and is doubled: `Q` reads the `0` between `K` and a block of `2 r` ones. -/
theorem new_block (X : ListBlank (Fin 2)) (r : ℕ) :
    Run ⟨qH, Tape.mk' X (rep 1 (r + 1) B0)⟩ ⟨qQ, ⟨0, rep 1 (r + 1) X, rep 1 (2 * r) B0⟩⟩ := by
  have h := copy_loop (r + 1) 0 X
  have e : (rep 1 0 B0).cons 0 = B0 := B0_cons_zero
  rw [e, Nat.zero_add] at h
  refine Run.trans h ?_
  refine Run.step (sH_0 _ _) ?_
  exact scan_double (rep 1 (r + 1) X) 0 (r + 1) r (by omega)

/-! ## Prime path (states `W1 W3 X`)

The prime exit `(gD, 0) = 0 L W1`: `W1` erases the block from the right and reads the `0` left of
its ones (the cell erased at the test entry): `1 L W3`; `W3` reads the `0` between `K` and the block:
`1 L X`. So `K` is two cells longer. `X` runs left over `K` to the separator and hands over to the
counter (`D0` on its nearest cell). -/

theorem rep_zero_B0 (n : ℕ) : rep 0 n B0 = B0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, B0_cons_zero]

/-- From `W1` on the last of the block's `p` ones (left of them two zeros, `K` of `k` ones, the
separator, the counter `Lc`; blank right of the head) to `D0` on the counter, with `K` of `k + 2`
ones and blank beyond. -/
theorem wipe_path (Lc : ListBlank (Fin 2)) (k p : ℕ) :
    Run ⟨qW1, mkL (rep 1 p (((rep 1 k (Lc.cons 0)).cons 0).cons 0)) B0⟩
        ⟨qD0, mkL Lc ((rep 1 (k + 2) B0).cons 0)⟩ := by
  refine Run.sweep (sweepL sW1_1 p _ _) ?_
  rw [mkL_cons]
  refine Run.step (sW1_0 _ _) ?_
  rw [rep_zero_B0, mkL_cons]
  refine Run.step (sW3_0 _ _) ?_
  have e : (B0.cons 1).cons 1 = rep 1 2 B0 := rfl
  rw [e]
  refine Run.sweep (sweepL sX_1 k _ _) ?_
  rw [mkL_cons]
  refine Run.step (sX_0 _ _) ?_
  rw [← rep_add]
  exact Run.refl _

/-- From the prime exit (`gD` on the blank right of the block's `p` ones). -/
theorem prime_path (Lc : ListBlank (Fin 2)) (k p : ℕ) :
    Run ⟨qgD, ⟨0, rep 1 p (((rep 1 k (Lc.cons 0)).cons 0).cons 0), B0⟩⟩
        ⟨qD0, mkL Lc ((rep 1 (k + 2) B0).cons 0)⟩ := by
  refine Run.step (sgD_0 _ _) ?_
  rw [B0_cons_zero]
  exact wipe_path Lc k p

/-! ## Counter (states `D0 D1 Dm ret`)

Reams's binary counter with group markers, here with groups of two bits. Nearest the separator are
bits 0 and 1 of the value; then come seven groups, each a marker `1` and then two bits, least
significant first (`16` bits in `23` cells). `D0` and `D1` read the two bits of a group, `Dm` a
marker (`1 L D0`): a `0` becomes `1` and the borrow goes on (`1 L`), a `1` becomes `0` and `ret`
runs back right over the ones to the separator. A borrow past the top group makes `Dm` read a blank:
`(Dm, 0)` is undefined, the machine halts. -/

/-- The `r` low bits of `u`, least significant first. -/
def bitsL : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | r + 1, u => (if u % 2 = 0 then 0 else 1) :: bitsL r (u / 2)

theorem bitsL_even (r u : ℕ) (h : u % 2 = 0) : bitsL (r + 1) u = 0 :: bitsL r (u / 2) := by
  simp [bitsL, h]

theorem bitsL_odd (r u : ℕ) (h : u % 2 = 1) : bitsL (r + 1) u = 1 :: bitsL r (u / 2) := by
  simp [bitsL, h]

/-- The cells of `G` groups holding the value `c`, nearest first. -/
def ctrCells : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | G + 1, c => 1 :: (bitsL 2 (c % 4) ++ ctrCells G (c / 4))

/-- The state that reads a bit when `r` bits are still to read before the next marker; `Dm` when
none is left. -/
def Dst : ℕ → Fin 35
  | 0 => qDm
  | 1 => qD1
  | _ => qD0

theorem dst_one (r : ℕ) (hr : r < 2) (L R : ListBlank (Fin 2)) :
    step sier35 ⟨Dst (r + 1), ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ := by
  obtain _ | _ | r := r
  · exact sD1_1 L R
  · exact sD0_1 L R
  · omega

theorem dst_zero (r : ℕ) (hr : r < 2) (L R : ListBlank (Fin 2)) :
    step sier35 ⟨Dst (r + 1), ⟨0, L, R⟩⟩ = some ⟨Dst r, mkL L (R.cons 1)⟩ := by
  obtain _ | _ | r := r
  · exact sD1_0 L R
  · exact sD0_0 L R
  · omega

theorem append_cons (a : Fin 2) (l : List (Fin 2)) (L : ListBlank (Fin 2)) :
    ListBlank.append (a :: l) L = (ListBlank.append l L).cons a := rfl

/-- The bits of one group. `u ≥ 1`: the lowest `1` becomes `0`, the bits below it `1`, and `ret`
is back right of them and of the `j` ones already crossed. `u = 0`: all `r` bits become `1` and
`Dm` reads the next marker. -/
theorem bits_dec : ∀ (r u : ℕ), r ≤ 2 → u < 2 ^ r → ∀ (Lt Rr : ListBlank (Fin 2)) (j : ℕ),
    (1 ≤ u → Run ⟨Dst r, mkL (ListBlank.append (bitsL r u) Lt) (rep 1 j Rr)⟩
        ⟨qret, Tape.mk' (rep 1 j (ListBlank.append (bitsL r (u - 1)) Lt)) Rr⟩) ∧
    (u = 0 → Run ⟨Dst r, mkL (ListBlank.append (bitsL r u) Lt) (rep 1 j Rr)⟩
        ⟨qDm, mkL Lt (rep 1 (j + r) Rr)⟩) := by
  intro r
  induction r with
  | zero =>
    intro u _ hu Lt Rr j
    refine ⟨fun h => by simp at hu; omega, fun h => ?_⟩
    exact Run.refl _
  | succ r ih =>
    intro u hr hu Lt Rr j
    have hu2 : u / 2 < 2 ^ r := by rw [pow_succ] at hu; omega
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
    · -- the bit is `0`: it becomes `1`, the borrow goes on
      rw [bitsL_even r u h0, append_cons, mkL_cons]
      have hs := dst_zero r (by omega) (ListBlank.append (bitsL r (u / 2)) Lt) (rep 1 j Rr)
      rw [← rep_succ] at hs
      obtain ⟨ih1, ih0⟩ := ih (u / 2) (by omega) hu2 Lt Rr (j + 1)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · refine Run.step hs ?_
        refine (ih1 (by omega)).trans (Run.eq ?_)
        rw [bitsL_odd r (u - 1) (by omega), show (u - 1) / 2 = u / 2 - 1 by omega, append_cons,
          ← rep_succ']
      · refine Run.step hs ?_
        refine (ih0 (by omega)).trans (Run.eq ?_)
        rw [show j + 1 + r = j + (r + 1) by omega]
    · -- the bit is `1`: it becomes `0`, `ret` runs back
      rw [bitsL_odd r u h1, append_cons, mkL_cons]
      refine ⟨fun _ => ?_, fun h => by omega⟩
      refine Run.step (dst_one r (by omega) _ _) ?_
      refine Run.sweep (sweepR sret_1 j _ _) (Run.eq ?_)
      rw [bitsL_even r (u - 1) (by omega), show (u - 1) / 2 = u / 2 by omega, append_cons]

/-- `G` groups, from `Dm` on the first marker: `c ≥ 1` is decremented and `ret` is back right of
the groups; `c = 0`: every cell becomes `1` and `Dm` reads the cell beyond the top group. -/
theorem grp_dec : ∀ (G c : ℕ), c < 4 ^ G → ∀ (Lt Rr : ListBlank (Fin 2)) (j : ℕ),
    (1 ≤ c → Run ⟨qDm, mkL (ListBlank.append (ctrCells G c) Lt) (rep 1 j Rr)⟩
        ⟨qret, Tape.mk' (rep 1 j (ListBlank.append (ctrCells G (c - 1)) Lt)) Rr⟩) ∧
    (c = 0 → Run ⟨qDm, mkL (ListBlank.append (ctrCells G c) Lt) (rep 1 j Rr)⟩
        ⟨qDm, mkL Lt (rep 1 (j + 3 * G) Rr)⟩) := by
  intro G
  induction G with
  | zero =>
    intro c hc Lt Rr j
    refine ⟨fun h => by simp at hc; omega, fun h => ?_⟩
    exact Run.refl _
  | succ G ih =>
    intro c hc Lt Rr j
    have hc4 : c / 4 < 4 ^ G := by rw [pow_succ] at hc; omega
    have hm : c % 4 < 2 ^ 2 := Nat.mod_lt c (by decide)
    have hstart : ∀ c', ctrCells (G + 1) c' = 1 :: (bitsL 2 (c' % 4) ++ ctrCells G (c' / 4)) :=
      fun _ => rfl
    rw [hstart, append_cons, mkL_cons, ListBlank.append_assoc]
    have hs := sDm_1 (ListBlank.append (bitsL 2 (c % 4)) (ListBlank.append (ctrCells G (c / 4)) Lt))
      (rep 1 j Rr)
    rw [← rep_succ] at hs
    obtain ⟨b1, b0⟩ := bits_dec 2 (c % 4) le_rfl hm (ListBlank.append (ctrCells G (c / 4)) Lt) Rr
      (j + 1)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine Run.step hs ?_
      rcases Nat.eq_zero_or_pos (c % 4) with hz | hp
      · -- the low group is `0`: it becomes `11`, the borrow goes to the next group
        obtain ⟨i1, -⟩ := ih (c / 4) hc4 Lt Rr (j + 1 + 2)
        refine (b0 hz).trans ((i1 (by omega)).trans (Run.eq ?_))
        rw [hstart, show (c - 1) % 4 = 3 by omega, show (c - 1) / 4 = c / 4 - 1 by omega,
          append_cons, ListBlank.append_assoc]
        rw [show j + 1 + 2 = j + 3 by omega, rep_add]
        rfl
      · refine (b1 hp).trans (Run.eq ?_)
        rw [hstart, show (c - 1) % 4 = c % 4 - 1 by omega, show (c - 1) / 4 = c / 4 by omega,
          append_cons, ListBlank.append_assoc, ← rep_succ']
    · refine Run.step hs ?_
      obtain ⟨-, i0⟩ := ih (c / 4) hc4 Lt Rr (j + 1 + 2)
      refine (b0 (by omega)).trans ((i0 (by omega)).trans (Run.eq ?_))
      rw [show j + 1 + 2 + 3 * G = j + 3 * (G + 1) by omega]

/-- The counter on the tape: bits 0 and 1, seven groups, blank beyond. -/
def ctr (c : ℕ) : ListBlank (Fin 2) :=
  ListBlank.append (bitsL 2 (c % 4)) (ListBlank.append (ctrCells 7 (c / 4)) B0)

/-- The whole counter, from `D0` on its nearest cell: `c ≥ 1` is decremented and `ret` is back
right of it; `c = 0`: `Dm` reads the blank beyond the top group. -/
theorem ctr_dec (c : ℕ) (hc : c < 2 ^ 16) (Rr : ListBlank (Fin 2)) :
    (1 ≤ c → Run ⟨qD0, mkL (ctr c) Rr⟩ ⟨qret, Tape.mk' (ctr (c - 1)) Rr⟩) ∧
    (c = 0 → Run ⟨qD0, mkL (ctr c) Rr⟩ ⟨qDm, mkL B0 (rep 1 23 Rr)⟩) := by
  have hm : c % 4 < 2 ^ 2 := Nat.mod_lt c (by decide)
  have hc4 : c / 4 < 4 ^ 7 := by
    have : (2 : ℕ) ^ 16 = 4 * 4 ^ 7 := by decide
    omega
  obtain ⟨b1, b0⟩ := bits_dec 2 (c % 4) le_rfl hm (ListBlank.append (ctrCells 7 (c / 4)) B0) Rr 0
  obtain ⟨g1, g0⟩ := grp_dec 7 (c / 4) hc4 B0 Rr (0 + 2)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases Nat.eq_zero_or_pos (c % 4) with hz | hp
    · -- bits 0 and 1 are `0`: they become `11`, the borrow goes to the groups
      refine (b0 hz).trans ((g1 (by omega)).trans (Run.eq ?_))
      unfold ctr
      rw [show (c - 1) % 4 = 3 by omega, show (c - 1) / 4 = c / 4 - 1 by omega]
      rfl
    · refine (b1 hp).trans (Run.eq ?_)
      unfold ctr
      rw [show (c - 1) % 4 = c % 4 - 1 by omega, show (c - 1) / 4 = c / 4 by omega]
      rfl
  · exact (b0 (by omega)).trans (g0 (by omega))

/-- The test entry of `k`, `n` with counter `c`: `Q` reads the `0` between `K` (`k + 2` ones) and the
block (`k * 2 ^ n + 2` ones, blank beyond); left of `K` a `0` and the counter. -/
def entry (c k n : ℕ) : Cfg 35 2 :=
  ⟨qQ, ⟨0, rep 1 (k + 2) ((ctr c).cons 0), rep 1 (k * 2 ^ n + 2) B0⟩⟩

/-- After a prime, with `c ≥ 1`: the counter is decremented and the next `k` starts at `n = 1`
(`K` already has its two new cells; the old `K` had `k` ones). -/
theorem next_k (c k : ℕ) (h1 : 1 ≤ c) (hc : c < 2 ^ 16) :
    Run ⟨qD0, mkL (ctr c) ((rep 1 (k + 2) B0).cons 0)⟩ (entry (c - 1) k 1) := by
  obtain ⟨d1, -⟩ := ctr_dec c hc ((rep 1 (k + 2) B0).cons 0)
  refine (d1 h1).trans ?_
  rw [mk'_cons]
  refine Run.step (sret_0 _ _) ?_
  refine (new_block _ (k + 1)).trans (Run.eq ?_)
  unfold entry
  rw [show k * 2 ^ 1 + 2 = 2 * (k + 1) by rw [Nat.pow_one]; omega]

/-- After a prime, with `c = 0`: the machine halts. -/
theorem halt_k (k : ℕ) : ∃ c', Run ⟨qD0, mkL (ctr 0) ((rep 1 (k + 2) B0).cons 0)⟩ c' ∧
    step sier35 c' = none := by
  obtain ⟨-, d0⟩ := ctr_dec 0 (by decide) ((rep 1 (k + 2) B0).cons 0)
  refine ⟨_, d0 rfl, ?_⟩
  rw [mkL_B0]
  exact sDm_0 _ _

/-- The seed tape in this notation. -/
theorem tape_seed : ListBlank.mk [(1 : Fin 2), 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1,
      0, 1, 1, 1, 0, 1, 0, 1] = rep 1 3 ((ctr 39268).cons 0) := by
  have h : rep 1 3 ((ctr 39268).cons 0) = ListBlank.mk [(1 : Fin 2), 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1,
      1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] := rfl
  rw [h]

/-- The blank tape reaches the first test entry: counter `39268`, `k = 1`, `n = 1`. -/
theorem seed : Run init (entry 39268 1 1) := by
  refine ⟨369, ?_⟩
  rw [seed_369]
  unfold entry
  rw [← tape_seed]
  rfl

/-! ## One round

`TestSpec` is what the primality test does (proved in `test_spec`, near the end): `f0_2` on the first
cell of a block of `p + 1` ones, the `0` left of the block (the cell `Q` has just read), anything
`Lg` left of that, blank right of the block. `f0_2` erases the block's first cell and the test runs
on the other `p` cells. If `p` is prime, the machine reaches `gD` reading the blank right of the
block, whose first cell is `0`. Otherwise it reaches `gK` reading a `0` inside the block, which is
whole apart from that cell: `u` ones left of the head, `w` right of it, `u + w = p`. -/

def TestSpec : Prop := ∀ (Lg : ListBlank (Fin 2)) (p : ℕ), 2 ≤ p →
  (Nat.Prime p →
    Run ⟨qf0_2, Tape.mk' (Lg.cons 0) (rep 1 (p + 1) B0)⟩
      ⟨qgD, ⟨0, rep 1 p ((Lg.cons 0).cons 0), B0⟩⟩) ∧
  (¬ Nat.Prime p → ∃ u w, u + w = p ∧
    Run ⟨qf0_2, Tape.mk' (Lg.cons 0) (rep 1 (p + 1) B0)⟩
      ⟨qgK, ⟨0, rep 1 u (Lg.cons 0), rep 1 w B0⟩⟩)

theorem two_le_cand (k n : ℕ) (hk : 1 ≤ k) : 2 ≤ k * 2 ^ n + 1 := by
  have h : 1 * 1 ≤ k * 2 ^ n := Nat.mul_le_mul hk Nat.one_le_two_pow
  omega

/-- The first step of a round: `Q` reads the `0` and `f0_2` is on the block's first cell. -/
theorem entry_step (c k n : ℕ) :
    step sier35 (entry c k n) =
      some ⟨qf0_2, Tape.mk' ((rep 1 (k + 2) ((ctr c).cons 0)).cons 0)
        (rep 1 (k * 2 ^ n + 1 + 1) B0)⟩ :=
  sQ_0 _ _

/-- A composite: the block is doubled in place (less its last cell), the next `n`. At least one
step. -/
theorem round_comp (hT : TestSpec) (c k n : ℕ) (hk : 1 ≤ k)
    (hp : ¬ Nat.Prime (k * 2 ^ n + 1)) :
    ∃ t, nSteps sier35 (t + 1) (entry c k n) = some (entry c k (n + 1)) := by
  obtain ⟨u, w, huw, hr0⟩ :=
    (hT (rep 1 (k + 2) ((ctr c).cons 0)) (k * 2 ^ n + 1) (two_le_cand k n hk)).2 hp
  have hr : Run ⟨qf0_2, Tape.mk' ((rep 1 (k + 2) ((ctr c).cons 0)).cons 0)
      (rep 1 (k * 2 ^ n + 1 + 1) B0)⟩ (entry c k (n + 1)) := by
    refine hr0.trans ?_
    refine Run.step (sgK_0 _ _) ?_
    rw [← rep_succ]
    refine (scan_double _ (u + 1) w (k * 2 ^ n + 1) (by omega)).trans (Run.eq ?_)
    unfold entry
    rw [show k * 2 ^ (n + 1) = 2 * (k * 2 ^ n) by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2],
      show 2 * (k * 2 ^ n + 1) = 2 * (k * 2 ^ n) + 2 by omega]
  obtain ⟨t, ht⟩ := hr
  exact ⟨t, nSteps_cons (entry_step c k n) ht⟩

/-- A prime with counter `c ≥ 1`: the next `k`, at `n = 1`. -/
theorem round_prime (hT : TestSpec) (c k n : ℕ) (hk : 1 ≤ k)
    (hp : Nat.Prime (k * 2 ^ n + 1)) (h1 : 1 ≤ c) (hc : c < 2 ^ 16) :
    Run (entry c k n) (entry (c - 1) (k + 2) 1) := by
  refine Run.step (entry_step c k n) ?_
  refine ((hT _ _ (two_le_cand k n hk)).1 hp).trans ?_
  exact (prime_path _ (k + 2) _).trans (next_k c (k + 2) h1 hc)

/-- A prime with counter `0`: the machine halts. -/
theorem round_halt (hT : TestSpec) (k n : ℕ) (hk : 1 ≤ k)
    (hp : Nat.Prime (k * 2 ^ n + 1)) :
    ∃ c', Run (entry 0 k n) c' ∧ step sier35 c' = none := by
  obtain ⟨c', hr, hs⟩ := halt_k (k + 2)
  refine ⟨c', Run.step (entry_step 0 k n) ?_, hs⟩
  refine ((hT _ _ (two_le_cand k n hk)).1 hp).trans ?_
  exact (prime_path _ (k + 2) _).trans hr

/-- `m` composites in a row from `n = 1`: at least `m` steps. -/
theorem comp_steps (hT : TestSpec) (c k : ℕ) (hk : 1 ≤ k) : ∀ m : ℕ,
    (∀ n, 1 ≤ n → n < 1 + m → ¬ Nat.Prime (k * 2 ^ n + 1)) →
    ∃ t, m ≤ t ∧ nSteps sier35 t (entry c k 1) = some (entry c k (1 + m)) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, le_rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨t, hmt, ht⟩ := ih (fun n h1 h2 => hm n h1 (by omega))
    obtain ⟨t', ht'⟩ := round_comp hT c k (1 + m) hk (hm (1 + m) (by omega) (by omega))
    exact ⟨t + (t' + 1), by omega, nSteps_bind_eq ht ht'⟩

/-! ## The whole run

The machine tests the odd `k = 2 i + 1`, `i = 0, 1, 2, ...`; the test entry of `2 i + 1` at `n = 1`
has counter `39268 - i`. The last one, `i = 39268`, is `k = 78537`; its prime makes the machine halt.
The nine odd `k < 78557` it does not test, `78539, 78541, ..., 78555`, each have a prime, checked
here (`good_78539` to `good_78555`). -/

/-- `k * 2 ^ n + 1` is prime for some `n ≥ 1`. -/
def Good (k : ℕ) : Prop := ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1)

/-- `1317699321857 = 78541 * 2 ^ 24 + 1` is prime, by Lucas's test (`lucas_primality`) with the witness
`3`: `1317699321857 - 1 = 2 ^ 24 * 78541` with `78541` prime, and `3 ^ (p - 1) = 1` but
`3 ^ ((p - 1) / 2) ≠ 1` and `3 ^ ((p - 1) / 78541) ≠ 1` in `ZMod p` (`reduce_mod_char` computes the
powers). The number is too big for `norm_num`'s trial division. -/
theorem prime_1317699321857 : Nat.Prime 1317699321857 := by
  have hq : Nat.Prime 78541 := by norm_num
  refine lucas_primality 1317699321857 (3 : ZMod 1317699321857) ?_ ?_
  · show (3 : ZMod 1317699321857) ^ 1317699321856 = 1
    reduce_mod_char
  · intro q hqp hdvd
    have hfac : (1317699321857 : ℕ) - 1 = 2 ^ 24 * 78541 := by norm_num
    rw [hfac] at hdvd
    have hq2 : q = 2 ∨ q = 78541 := by
      rcases (Nat.Prime.dvd_mul hqp).mp hdvd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hqp hq).mp h)
    rcases hq2 with rfl | rfl
    · intro h
      have h' : (3 : ZMod 1317699321857) ^ 658849660928 = 1 := h
      reduce_mod_char at h'
      revert h'
      decide +kernel
    · intro h
      have h' : (3 : ZMod 1317699321857) ^ 16777216 = 1 := h
      reduce_mod_char at h'
      revert h'
      decide +kernel

/-- `k = 78539`: `78539 * 2 ^ 5 + 1 = 2513249`. -/
theorem good_78539 : Good (2 * 39269 + 1) := ⟨5, by decide, by norm_num⟩

/-- `k = 78541`: `78541 * 2 ^ 24 + 1 = 1317699321857`. -/
theorem good_78541 : Good (2 * 39270 + 1) :=
  ⟨24, by decide, by
    rw [show (2 * 39270 + 1) * 2 ^ 24 + 1 = 1317699321857 by norm_num]
    exact prime_1317699321857⟩

/-- `k = 78543`: `78543 * 2 ^ 2 + 1 = 314173`. -/
theorem good_78543 : Good (2 * 39271 + 1) := ⟨2, by decide, by norm_num⟩

/-- `k = 78545`: `78545 * 2 ^ 7 + 1 = 10053761`. -/
theorem good_78545 : Good (2 * 39272 + 1) := ⟨7, by decide, by norm_num⟩

/-- `k = 78547`: `78547 * 2 ^ 2 + 1 = 314189`. -/
theorem good_78547 : Good (2 * 39273 + 1) := ⟨2, by decide, by norm_num⟩

/-- `k = 78549`: `78549 * 2 ^ 6 + 1 = 5027137`. -/
theorem good_78549 : Good (2 * 39274 + 1) := ⟨6, by decide, by norm_num⟩

/-- `k = 78551`: `78551 * 2 ^ 1 + 1 = 157103`. -/
theorem good_78551 : Good (2 * 39275 + 1) := ⟨1, by decide, by norm_num⟩

/-- `k = 78553`: `78553 * 2 ^ 2 + 1 = 314213`. -/
theorem good_78553 : Good (2 * 39276 + 1) := ⟨2, by decide, by norm_num⟩

/-- `k = 78555`: `78555 * 2 ^ 5 + 1 = 2513761`. -/
theorem good_78555 : Good (2 * 39277 + 1) := ⟨5, by decide, by norm_num⟩

/-- With `Good k`, the first round of `k` (from `n = 1`) reaches the first prime. -/
theorem to_first_prime (hT : TestSpec) (c k : ℕ) (hk : 1 ≤ k) (hg : Good k) :
    ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1) ∧ Run (entry c k 1) (entry c k n) := by
  classical
  let n0 := Nat.find hg
  obtain ⟨h1, hp⟩ := Nat.find_spec hg
  have hmin : ∀ n, 1 ≤ n → n < 1 + (n0 - 1) → ¬ Nat.Prime (k * 2 ^ n + 1) :=
    fun n hn hlt hpn => Nat.find_min hg (show n < n0 by omega) ⟨hn, hpn⟩
  obtain ⟨t, -, ht⟩ := comp_steps hT c k hk (n0 - 1) hmin
  refine ⟨n0, h1, hp, ⟨t, ?_⟩⟩
  rw [ht, show 1 + (n0 - 1) = n0 by omega]

/-- If every odd `k` below `2 i + 1` is good, the machine reaches the entry of `2 i + 1`. -/
theorem reach (hT : TestSpec) : ∀ i, i ≤ 39268 → (∀ j, j < i → Good (2 * j + 1)) →
    Run init (entry (39268 - i) (2 * i + 1) 1) := by
  intro i
  induction i with
  | zero => intro _ _; exact seed
  | succ i ih =>
    intro hi hg
    obtain ⟨n, hn, hp, hr⟩ := to_first_prime hT (39268 - i) (2 * i + 1) (by omega) (hg i (by omega))
    refine (ih (by omega) (fun j hj => hg j (by omega))).trans (hr.trans ?_)
    have h := round_prime hT (39268 - i) (2 * i + 1) n (by omega) hp (by omega)
      (lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
    rw [show 39268 - i - 1 = 39268 - (i + 1) by omega,
      show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega] at h
    exact h

/-- The machine halts on the blank tape if and only if every odd `k < 78557` has an `n ≥ 1`
with `k * 2 ^ n + 1` prime, provided the test does what `TestSpec` says. -/
theorem halts_iff_of_test (hT : TestSpec) : ConjectureMachines.Halts sier35 ↔
    ∀ k, Odd k → k < 78557 → ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1) := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨b, hb⟩ := hdom
    rw [mem_eval'] at hb
    obtain ⟨hreach, hnone⟩ := hb
    obtain ⟨K, hK⟩ := reaches_imp_nSteps hreach
    intro k hodd hlt
    by_contra hbad
    classical
    obtain ⟨i, rfl⟩ := hodd
    have hbad' : ¬ Good (2 * i + 1) := hbad
    -- the nine `k` the machine does not test are good
    have hi2 : i ≤ 39268 := by
      by_contra h
      have h9 : i = 39269 ∨ i = 39270 ∨ i = 39271 ∨ i = 39272 ∨ i = 39273 ∨ i = 39274 ∨
          i = 39275 ∨ i = 39276 ∨ i = 39277 := by omega
      rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbad' good_78539
      · exact hbad' good_78541
      · exact hbad' good_78543
      · exact hbad' good_78545
      · exact hbad' good_78547
      · exact hbad' good_78549
      · exact hbad' good_78551
      · exact hbad' good_78553
      · exact hbad' good_78555
    -- the first bad odd number among those it tests
    have hex : ∃ j, j ≤ 39268 ∧ ¬ Good (2 * j + 1) := ⟨i, hi2, hbad'⟩
    let j0 := Nat.find hex
    obtain ⟨hj0, hbad0⟩ := Nat.find_spec hex
    have hgood : ∀ j, j < j0 → Good (2 * j + 1) := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj ⟨by omega, h⟩
    obtain ⟨t1, h1⟩ := reach hT j0 hj0 hgood
    have hall : ∀ n, 1 ≤ n → n < 1 + (K + 1) → ¬ Nat.Prime ((2 * j0 + 1) * 2 ^ n + 1) :=
      fun n hn _ hp => hbad0 ⟨n, hn, hp⟩
    obtain ⟨t, ht, h2⟩ := comp_steps hT (39268 - j0) (2 * j0 + 1) (by omega) (K + 1) hall
    have := nSteps_bind_eq h1 h2
    rw [nSteps_eq_none_of_step_none (t1 + t) hK hnone (by omega)] at this
    cases this
  · intro hall
    have hgood : ∀ j, j < 39268 → Good (2 * j + 1) :=
      fun j hj => hall (2 * j + 1) ⟨j, rfl⟩ (by omega)
    have h1 := reach hT 39268 le_rfl hgood
    obtain ⟨n, hn, hp, hr⟩ := to_first_prime hT 0 78537 (by omega)
      (hall 78537 ⟨39268, rfl⟩ (by omega))
    obtain ⟨c', hc', hs⟩ := round_halt hT 78537 n (by omega) hp
    obtain ⟨t, ht⟩ := h1.trans (hr.trans hc')
    rw [Part.dom_iff_mem]
    exact ⟨c', mem_eval'.mpr ⟨nSteps_reaches ht, hs⟩⟩

/-! ## The final theorem -/

/-- The primality test does what `TestSpec` says. -/
theorem test_spec : TestSpec := fun Lg _ hp2 =>
  ⟨fun hp => test_prime hp Lg, fun hnp => test_comp hp2 hnp Lg⟩

/-- **The 35-state machine `sier35` halts on the blank tape if and only if every odd `k < 78557`
has an `n ≥ 1` with `k * 2 ^ n + 1` prime.** (So it runs forever if and only if some odd
`k < 78557` is a Sierpinski number, which is the open half of the Sierpinski problem.) -/
theorem halts_sier35_iff : ConjectureMachines.Halts sier35 ↔
    ∀ k, Odd k → k < 78557 → ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1) :=
  halts_iff_of_test test_spec

/-! ## The table, printed back

`tableText` prints `sier35` in the format of `sier35.txt` (state names of the file, one
row per state, `---` for a halting cell); `tableText_eq` checks it against a copy of the
file's rows (the string in its statement; Lean does not read the file). -/

/-- The state names of `sier35.txt`, in file order. -/
def stateNames : List String := ["f0_0", "f0_1", "f0_2", "f0_3", "f0_4", "f0_5", "seed23", "seed24", "H", "R1", "R2", "L1", "L2", "E", "Q", "Rq", "Lq", "W1", "W3", "X", "D0", "D1", "ret", "gM", "gG", "gH", "gI", "gL", "gF", "gB", "gA", "gK", "gD", "gN", "Dm"]

def cellText : Option (Fin 2 × Dir × Fin 35) → String
  | none => "---"
  | some (w, d, q) =>
    toString w.val ++ (match d with | .left => " L " | .right => " R ") ++ stateNames.getD q.val "?"

def tableText : String :=
  "\n".intercalate ((List.finRange 35).map fun q => -- one row per state
    stateNames.getD q.val "?" ++ " " ++ cellText (sier35.transition q 0) ++ " | " ++
      cellText (sier35.transition q 1))

theorem tableText_eq : tableText =
    "f0_0 1 L f0_1 | 0 R f0_5\n" ++
    "f0_1 1 R f0_2 | 0 L f0_4\n" ++
    "f0_2 0 R f0_4 | 0 R f0_3\n" ++
    "f0_3 1 R f0_2 | 1 R seed23\n" ++
    "f0_4 1 R f0_0 | 0 L f0_1\n" ++
    "f0_5 1 R f0_2 | 1 R f0_1\n" ++
    "seed23 0 R seed24 | 1 R gD\n" ++
    "seed24 1 R L2 | 1 L gN\n" ++
    "H 0 R E | 0 R R1\n" ++
    "R1 0 R R2 | 1 R R1\n" ++
    "R2 1 L L1 | 1 R R2\n" ++
    "L1 0 L L2 | 1 L L1\n" ++
    "L2 1 R H | 1 L L2\n" ++
    "E 0 L W3 | 1 R E\n" ++
    "Q 0 R f0_2 | 0 R Rq\n" ++
    "Rq 1 L Lq | 1 R Rq\n" ++
    "Lq 1 L Q | 1 L Lq\n" ++
    "W1 1 L W3 | 0 L W1\n" ++
    "W3 1 L X | 0 L Q\n" ++
    "X 0 L D0 | 1 L X\n" ++
    "D0 1 L D1 | 0 R ret\n" ++
    "D1 1 L Dm | 0 R ret\n" ++
    "ret 0 R H | 1 R ret\n" ++
    "gM 0 R gG | 1 L gB\n" ++
    "gG 1 R gG | 0 R gH\n" ++
    "gH 1 R gI | 1 R gH\n" ++
    "gI 0 L gA | 0 L gL\n" ++
    "gL 1 L gF | 1 L gL\n" ++
    "gF 1 R gM | 0 L gF\n" ++
    "gB 0 R gM | 0 L gB\n" ++
    "gA 1 L gK | 1 L gA\n" ++
    "gK 1 R E | 1 R f0_3\n" ++
    "gD 0 L W1 | 0 L seed24\n" ++
    "gN 0 L gB | 0 L gN\n" ++
    "Dm --- | 1 L D0" := by
  decide +kernel

/-! ## Checks

The axiom lists below are checked: the build fails if any of them changes. -/

/-- info: 'ConjectureMachines.Sierpinski35.seed_369' does not depend on any axioms -/
#guard_msgs in
#print axioms seed_369

/-- info: 'ConjectureMachines.Sierpinski35.tableText_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms tableText_eq

/-- info: 'ConjectureMachines.Sierpinski35.halts_iff_of_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms halts_iff_of_test

/-- info: 'ConjectureMachines.Sierpinski35.test_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms test_spec

/-- info: 'ConjectureMachines.Sierpinski35.halts_sier35_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms halts_sier35_iff

end ConjectureMachines.Sierpinski35
