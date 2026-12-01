/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
Portions are adapted from google-deepmind/cryptids, Copyright (c) 2026 Google LLC, Apache 2.0 (text
in the file LICENSE-APACHE):
* the tape and step helpers (`B0` to `stepL`), from `Cryptids/ErdosTernary15.lean` (commit 064db44).
  Changes: written for this machine (`Machine 40 2`, where the source has any number of states) and
  for the framework copy in `Sierpinski/Machines.lean`; `Tape.mkL`, `Tape.mkL_cons`, `Tape.mk'_cons`,
  `Tape.mk'_B0` are `mkL`, `mkL_cons`, `mk'_cons`, `mk'_B0` here; the `eqns` attribute of `nSteps`
  is left out and the proofs use `nSteps_succ` in its place; `mkL_B0` and `nSteps_cons` are added.
* the section "The primality test", from the kernel part of `Cryptids/Goldbach19.lean` as in pull
  request 47 of that repository (author Teruhashisama; the file at commit 4f0a40d of
  Teruhashisama/cryptids; the pull request was open, not merged, on 2026-12-01). Changes: written
  for this machine with our step lemmas, blocks (`rep`) and `Run`, in place of `ones` / `zeros`,
  the scan lemmas and `Reach` / `ReachPos`; the entry (`test_entry`: three cells erased), the prime
  exit (the run stops in `gD` reading `0`) and the composite exit (`CompExit`, `kernel_finish_dvd`:
  `(gK, 0) = 1 L L2`) are restated for this machine; "no divisor from `d` on" is written out in
  place of `NoFactorFrom` and `IsPrime` (`Nat.prime_def_lt'`).
The adapted portions stay under Apache 2.0.
-/
import Sierpinski.Machines
import Mathlib.Data.Nat.Prime.Basic

/-!
# Sierpinski40

The 40-state machine `sier40` halts on the blank tape if and only if every odd `k < 78557`
has an `n ≥ 1` with `k * 2 ^ n + 1` prime (`halts_sier40_iff`, at the end). The file starts with the
machine and one step lemma per cell, both generated from the table file `sier40.txt`; the proof
follows.
-/

namespace ConjectureMachines.Sierpinski40

open Turing (Dir)
open StateTransition

/-- The 40-state machine. State `i` is row `i` of `sier40.txt`; `f0_0` (`0`) is the start state. -/
def sier40 : Machine 40 2 := Machine.ofRows [
  [some (1, .right, 1), some (0, .right, 4)],  -- 0 = f0_0
  [some (1, .right, 2), some (0, .left, 1)],  -- 1 = f0_1
  [some (0, .right, 3), some (1, .left, 2)],  -- 2 = f0_2
  [some (1, .left, 1), some (1, .right, 0)],  -- 3 = f0_3
  [some (1, .right, 5), some (1, .right, 3)],  -- 4 = f0_4
  [some (0, .right, 6), some (1, .right, 17)],  -- 5 = f14_0
  [some (0, .right, 7), some (1, .right, 8)],  -- 6 = f14_1
  [some (1, .left, 7), some (1, .left, 5)],  -- 7 = f14_2
  [some (0, .right, 17), some (1, .right, 6)],  -- 8 = f14_3
  [some (1, .right, 27), some (0, .right, 18)],  -- 9 = seed25
  [some (0, .right, 9), some (0, .right, 11)],  -- 10 = H
  [some (0, .right, 12), some (1, .right, 11)],  -- 11 = R1
  [some (1, .right, 13), some (1, .right, 12)],  -- 12 = R2
  [some (1, .left, 14), some (1, .left, 38)],  -- 13 = R3
  [some (0, .left, 15), some (1, .left, 14)],  -- 14 = L1
  [some (0, .left, 16), some (1, .left, 15)],  -- 15 = L2
  [some (0, .right, 18), some (1, .right, 17)],  -- 16 = L3
  [some (1, .right, 10), some (0, .right, 5)],  -- 17 = L4
  [some (0, .right, 10), some (0, .right, 22)],  -- 18 = L5
  [some (0, .left, 20), some (0, .left, 19)],  -- 19 = W1
  [some (0, .left, 20), some (1, .right, 21)],  -- 20 = W2
  [some (1, .right, 22), some (1, .right, 37)],  -- 21 = W3
  [some (1, .left, 23), some (0, .right, 20)],  -- 22 = W4
  [some (0, .left, 39), some (1, .left, 23)],  -- 23 = X
  [some (1, .left, 25), some (0, .right, 26)],  -- 24 = D0
  [some (1, .left, 39), some (0, .right, 26)],  -- 25 = D1
  [some (0, .right, 27), some (1, .right, 26)],  -- 26 = ret
  [some (1, .right, 21), some (1, .right, 10)],  -- 27 = S
  [some (0, .right, 29), some (1, .left, 34)],  -- 28 = gM
  [some (1, .right, 29), some (0, .right, 30)],  -- 29 = gG
  [some (1, .right, 31), some (1, .right, 30)],  -- 30 = gH
  [some (0, .left, 35), some (0, .left, 32)],  -- 31 = gI
  [some (1, .left, 33), some (1, .left, 32)],  -- 32 = gL
  [some (1, .right, 28), some (0, .left, 33)],  -- 33 = gF
  [some (0, .right, 28), some (0, .left, 34)],  -- 34 = gB
  [some (1, .left, 36), some (1, .left, 35)],  -- 35 = gA
  [some (1, .left, 15), some (1, .right, 20)],  -- 36 = gK
  [some (0, .left, 19), some (0, .left, 13)],  -- 37 = gD
  [some (0, .left, 34), some (0, .left, 38)],  -- 38 = gN
  [none, some (1, .left, 24)]  -- 39 = Dm
]

/-! ## State names -/

abbrev qf0_0 : Fin 40 := 0
abbrev qf0_1 : Fin 40 := 1
abbrev qf0_2 : Fin 40 := 2
abbrev qf0_3 : Fin 40 := 3
abbrev qf0_4 : Fin 40 := 4
abbrev qf14_0 : Fin 40 := 5
abbrev qf14_1 : Fin 40 := 6
abbrev qf14_2 : Fin 40 := 7
abbrev qf14_3 : Fin 40 := 8
abbrev qseed25 : Fin 40 := 9
abbrev qH : Fin 40 := 10
abbrev qR1 : Fin 40 := 11
abbrev qR2 : Fin 40 := 12
abbrev qR3 : Fin 40 := 13
abbrev qL1 : Fin 40 := 14
abbrev qL2 : Fin 40 := 15
abbrev qL3 : Fin 40 := 16
abbrev qL4 : Fin 40 := 17
abbrev qL5 : Fin 40 := 18
abbrev qW1 : Fin 40 := 19
abbrev qW2 : Fin 40 := 20
abbrev qW3 : Fin 40 := 21
abbrev qW4 : Fin 40 := 22
abbrev qX : Fin 40 := 23
abbrev qD0 : Fin 40 := 24
abbrev qD1 : Fin 40 := 25
abbrev qret : Fin 40 := 26
abbrev qS : Fin 40 := 27
abbrev qgM : Fin 40 := 28
abbrev qgG : Fin 40 := 29
abbrev qgH : Fin 40 := 30
abbrev qgI : Fin 40 := 31
abbrev qgL : Fin 40 := 32
abbrev qgF : Fin 40 := 33
abbrev qgB : Fin 40 := 34
abbrev qgA : Fin 40 := 35
abbrev qgK : Fin 40 := 36
abbrev qgD : Fin 40 := 37
abbrev qgN : Fin 40 := 38
abbrev qDm : Fin 40 := 39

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
def nSteps (M : Machine 40 2) (n : ℕ) : Cfg 40 2 → Option (Cfg 40 2) :=
  Nat.rec (motive := fun _ => Cfg 40 2 → Option (Cfg 40 2))
    (fun c => some c)
    (fun _ ih c => (step M c).bind ih)
    n

@[simp] theorem nSteps_zero (M : Machine 40 2) (c : Cfg 40 2) : nSteps M 0 c = some c := rfl

@[simp] theorem nSteps_succ (M : Machine 40 2) (n : ℕ) (c : Cfg 40 2) :
    nSteps M (n + 1) c = (step M c).bind (nSteps M n) := rfl

theorem nSteps_reaches {M : Machine 40 2} {n : ℕ} {c c' : Cfg 40 2}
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

theorem nSteps_add {M : Machine 40 2} (m n : ℕ) (c : Cfg 40 2) :
    nSteps M (m + n) c = (nSteps M m c).bind (nSteps M n) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, nSteps_succ, nSteps_succ]
    cases step M c <;> simp [ih]

theorem nSteps_bind_eq {M : Machine 40 2} {m n : ℕ} {c c₁ c₂ : Cfg 40 2}
    (h₁ : nSteps M m c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (m + n) c = some c₂ := by
  rw [nSteps_add, h₁, Option.bind_some, h₂]

theorem nSteps_cons {M : Machine 40 2} {n : ℕ} {c c₁ c₂ : Cfg 40 2}
    (h₁ : step M c = some c₁) (h₂ : nSteps M n c₁ = some c₂) :
    nSteps M (n + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem step_one {M : Machine 40 2} {c c₁ : Cfg 40 2} (h : step M c = some c₁) :
    nSteps M 1 c = some c₁ := by
  rw [nSteps_succ, h]; rfl

theorem reaches_imp_nSteps {M : Machine 40 2} {a b : Cfg 40 2}
    (h : Reaches (step M) a b) : ∃ k, nSteps M k a = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, nSteps_bind_eq hk (step_one hstep)⟩

theorem nSteps_eq_none_of_step_none {M : Machine 40 2} {k : ℕ} (s : ℕ) {a b : Cfg 40 2}
    (hk : nSteps M k a = some b) (hnone : step M b = none) (hks : k < s) :
    nSteps M s a = none := by
  have hs : s = k + ((s - k - 1) + 1) := by omega
  rw [hs, nSteps_add, hk, Option.bind_some, nSteps_succ, hnone, Option.bind_none]

theorem stepR {q q' : Fin 40} {a b : Fin 2}
    (h : sier40.transition q a = some (b, .right, q')) (L R : ListBlank (Fin 2)) :
    step sier40 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

theorem stepL {q q' : Fin 40} {a b : Fin 2}
    (h : sier40.transition q a = some (b, .left, q')) (L R : ListBlank (Fin 2)) :
    step sier40 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-! ## Transition table, one lemma per cell -/

theorem sf0_0_0 (L R) : step sier40 ⟨qf0_0, ⟨0, L, R⟩⟩ = some ⟨qf0_1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf0_0_1 (L R) : step sier40 ⟨qf0_0, ⟨1, L, R⟩⟩ = some ⟨qf0_4, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf0_1_0 (L R) : step sier40 ⟨qf0_1, ⟨0, L, R⟩⟩ = some ⟨qf0_2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf0_1_1 (L R) : step sier40 ⟨qf0_1, ⟨1, L, R⟩⟩ = some ⟨qf0_1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sf0_2_0 (L R) : step sier40 ⟨qf0_2, ⟨0, L, R⟩⟩ = some ⟨qf0_3, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf0_2_1 (L R) : step sier40 ⟨qf0_2, ⟨1, L, R⟩⟩ = some ⟨qf0_2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sf0_3_0 (L R) : step sier40 ⟨qf0_3, ⟨0, L, R⟩⟩ = some ⟨qf0_1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sf0_3_1 (L R) : step sier40 ⟨qf0_3, ⟨1, L, R⟩⟩ = some ⟨qf0_0, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf0_4_0 (L R) : step sier40 ⟨qf0_4, ⟨0, L, R⟩⟩ = some ⟨qf14_0, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf0_4_1 (L R) : step sier40 ⟨qf0_4, ⟨1, L, R⟩⟩ = some ⟨qf0_3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf14_0_0 (L R) : step sier40 ⟨qf14_0, ⟨0, L, R⟩⟩ = some ⟨qf14_1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf14_0_1 (L R) : step sier40 ⟨qf14_0, ⟨1, L, R⟩⟩ = some ⟨qL4, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf14_1_0 (L R) : step sier40 ⟨qf14_1, ⟨0, L, R⟩⟩ = some ⟨qf14_2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf14_1_1 (L R) : step sier40 ⟨qf14_1, ⟨1, L, R⟩⟩ = some ⟨qf14_3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sf14_2_0 (L R) : step sier40 ⟨qf14_2, ⟨0, L, R⟩⟩ = some ⟨qf14_2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sf14_2_1 (L R) : step sier40 ⟨qf14_2, ⟨1, L, R⟩⟩ = some ⟨qf14_0, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sf14_3_0 (L R) : step sier40 ⟨qf14_3, ⟨0, L, R⟩⟩ = some ⟨qL4, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sf14_3_1 (L R) : step sier40 ⟨qf14_3, ⟨1, L, R⟩⟩ = some ⟨qf14_1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sseed25_0 (L R) : step sier40 ⟨qseed25, ⟨0, L, R⟩⟩ = some ⟨qS, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sseed25_1 (L R) : step sier40 ⟨qseed25, ⟨1, L, R⟩⟩ = some ⟨qL5, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sH_0 (L R) : step sier40 ⟨qH, ⟨0, L, R⟩⟩ = some ⟨qseed25, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sH_1 (L R) : step sier40 ⟨qH, ⟨1, L, R⟩⟩ = some ⟨qR1, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sR1_0 (L R) : step sier40 ⟨qR1, ⟨0, L, R⟩⟩ = some ⟨qR2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sR1_1 (L R) : step sier40 ⟨qR1, ⟨1, L, R⟩⟩ = some ⟨qR1, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sR2_0 (L R) : step sier40 ⟨qR2, ⟨0, L, R⟩⟩ = some ⟨qR3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sR2_1 (L R) : step sier40 ⟨qR2, ⟨1, L, R⟩⟩ = some ⟨qR2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sR3_0 (L R) : step sier40 ⟨qR3, ⟨0, L, R⟩⟩ = some ⟨qL1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sR3_1 (L R) : step sier40 ⟨qR3, ⟨1, L, R⟩⟩ = some ⟨qgN, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL1_0 (L R) : step sier40 ⟨qL1, ⟨0, L, R⟩⟩ = some ⟨qL2, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL1_1 (L R) : step sier40 ⟨qL1, ⟨1, L, R⟩⟩ = some ⟨qL1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL2_0 (L R) : step sier40 ⟨qL2, ⟨0, L, R⟩⟩ = some ⟨qL3, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sL2_1 (L R) : step sier40 ⟨qL2, ⟨1, L, R⟩⟩ = some ⟨qL2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sL3_0 (L R) : step sier40 ⟨qL3, ⟨0, L, R⟩⟩ = some ⟨qL5, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sL3_1 (L R) : step sier40 ⟨qL3, ⟨1, L, R⟩⟩ = some ⟨qL4, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sL4_0 (L R) : step sier40 ⟨qL4, ⟨0, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sL4_1 (L R) : step sier40 ⟨qL4, ⟨1, L, R⟩⟩ = some ⟨qf14_0, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sL5_0 (L R) : step sier40 ⟨qL5, ⟨0, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sL5_1 (L R) : step sier40 ⟨qL5, ⟨1, L, R⟩⟩ = some ⟨qW4, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sW1_0 (L R) : step sier40 ⟨qW1, ⟨0, L, R⟩⟩ = some ⟨qW2, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sW1_1 (L R) : step sier40 ⟨qW1, ⟨1, L, R⟩⟩ = some ⟨qW1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sW2_0 (L R) : step sier40 ⟨qW2, ⟨0, L, R⟩⟩ = some ⟨qW2, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sW2_1 (L R) : step sier40 ⟨qW2, ⟨1, L, R⟩⟩ = some ⟨qW3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sW3_0 (L R) : step sier40 ⟨qW3, ⟨0, L, R⟩⟩ = some ⟨qW4, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sW3_1 (L R) : step sier40 ⟨qW3, ⟨1, L, R⟩⟩ = some ⟨qgD, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sW4_0 (L R) : step sier40 ⟨qW4, ⟨0, L, R⟩⟩ = some ⟨qX, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sW4_1 (L R) : step sier40 ⟨qW4, ⟨1, L, R⟩⟩ = some ⟨qW2, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sX_0 (L R) : step sier40 ⟨qX, ⟨0, L, R⟩⟩ = some ⟨qDm, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sX_1 (L R) : step sier40 ⟨qX, ⟨1, L, R⟩⟩ = some ⟨qX, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD0_0 (L R) : step sier40 ⟨qD0, ⟨0, L, R⟩⟩ = some ⟨qD1, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD0_1 (L R) : step sier40 ⟨qD0, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sD1_0 (L R) : step sier40 ⟨qD1, ⟨0, L, R⟩⟩ = some ⟨qDm, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sD1_1 (L R) : step sier40 ⟨qD1, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sret_0 (L R) : step sier40 ⟨qret, ⟨0, L, R⟩⟩ = some ⟨qS, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sret_1 (L R) : step sier40 ⟨qret, ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sS_0 (L R) : step sier40 ⟨qS, ⟨0, L, R⟩⟩ = some ⟨qW3, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sS_1 (L R) : step sier40 ⟨qS, ⟨1, L, R⟩⟩ = some ⟨qH, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgM_0 (L R) : step sier40 ⟨qgM, ⟨0, L, R⟩⟩ = some ⟨qgG, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sgM_1 (L R) : step sier40 ⟨qgM, ⟨1, L, R⟩⟩ = some ⟨qgB, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgG_0 (L R) : step sier40 ⟨qgG, ⟨0, L, R⟩⟩ = some ⟨qgG, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgG_1 (L R) : step sier40 ⟨qgG, ⟨1, L, R⟩⟩ = some ⟨qgH, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sgH_0 (L R) : step sier40 ⟨qgH, ⟨0, L, R⟩⟩ = some ⟨qgI, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgH_1 (L R) : step sier40 ⟨qgH, ⟨1, L, R⟩⟩ = some ⟨qgH, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgI_0 (L R) : step sier40 ⟨qgI, ⟨0, L, R⟩⟩ = some ⟨qgA, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgI_1 (L R) : step sier40 ⟨qgI, ⟨1, L, R⟩⟩ = some ⟨qgL, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgL_0 (L R) : step sier40 ⟨qgL, ⟨0, L, R⟩⟩ = some ⟨qgF, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgL_1 (L R) : step sier40 ⟨qgL, ⟨1, L, R⟩⟩ = some ⟨qgL, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgF_0 (L R) : step sier40 ⟨qgF, ⟨0, L, R⟩⟩ = some ⟨qgM, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgF_1 (L R) : step sier40 ⟨qgF, ⟨1, L, R⟩⟩ = some ⟨qgF, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgB_0 (L R) : step sier40 ⟨qgB, ⟨0, L, R⟩⟩ = some ⟨qgM, Tape.mk' (L.cons 0) R⟩ :=
  stepR rfl L R
theorem sgB_1 (L R) : step sier40 ⟨qgB, ⟨1, L, R⟩⟩ = some ⟨qgB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgA_0 (L R) : step sier40 ⟨qgA, ⟨0, L, R⟩⟩ = some ⟨qgK, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgA_1 (L R) : step sier40 ⟨qgA, ⟨1, L, R⟩⟩ = some ⟨qgA, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgK_0 (L R) : step sier40 ⟨qgK, ⟨0, L, R⟩⟩ = some ⟨qL2, mkL L (R.cons 1)⟩ :=
  stepL rfl L R
theorem sgK_1 (L R) : step sier40 ⟨qgK, ⟨1, L, R⟩⟩ = some ⟨qW2, Tape.mk' (L.cons 1) R⟩ :=
  stepR rfl L R
theorem sgD_0 (L R) : step sier40 ⟨qgD, ⟨0, L, R⟩⟩ = some ⟨qW1, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgD_1 (L R) : step sier40 ⟨qgD, ⟨1, L, R⟩⟩ = some ⟨qR3, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgN_0 (L R) : step sier40 ⟨qgN, ⟨0, L, R⟩⟩ = some ⟨qgB, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sgN_1 (L R) : step sier40 ⟨qgN, ⟨1, L, R⟩⟩ = some ⟨qgN, mkL L (R.cons 0)⟩ :=
  stepL rfl L R
theorem sDm_0 (L R : ListBlank (Fin 2)) : step sier40 ⟨qDm, ⟨0, L, R⟩⟩ = none := rfl
theorem sDm_1 (L R) : step sier40 ⟨qDm, ⟨1, L, R⟩⟩ = some ⟨qD0, mkL L (R.cons 1)⟩ :=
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

/-- From the blank tape the machine reaches, after 149 steps, the first test entry: `H` reads the
`0` between `K` and `B`, the tape is `C 0 K 0 B` with `C` the counter (`39277`, eight groups of two
bits, each followed by a marker `1`, most significant group first), `K = 1111` (`k + 3` cells for
`k = 1`) and `B = 111111` (`k * 2 ^ n + 4` cells for `n = 1`). The left part is listed nearest
first; its last `0` is the blank cell left of the counter, which the seed visits. (After 88 steps `H`
also reads a `0`: that is a step of the seed, not a test entry.) -/
theorem seed_149 : nSteps sier40 149 init =
    some ⟨qH, ⟨0, ListBlank.mk [1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1,
      1, 1, 0, 1, 0, 1, 0], ListBlank.mk [1, 1, 1, 1, 1, 1]⟩⟩ := by
  rfl

/-! ## Sweeps and chained runs -/

/-- A state that reads `a`, writes `b` and moves right to itself crosses `k` cells `a`. -/
theorem sweepR {q : Fin 40} {a b : Fin 2}
    (h : ∀ L R, step sier40 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons b) R⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps sier40 k ⟨q, Tape.mk' L (rep a k R)⟩ = some ⟨q, Tape.mk' (rep b k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mk'_cons, h, Option.bind_some, ih, rep_succ']

/-- A state that reads `a`, writes `b` and moves left to itself crosses `k` cells `a`. -/
theorem sweepL {q : Fin 40} {a b : Fin 2}
    (h : ∀ L R, step sier40 ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, mkL L (R.cons b)⟩)
    (k : ℕ) (L R : ListBlank (Fin 2)) :
    nSteps sier40 k ⟨q, mkL (rep a k L) R⟩ = some ⟨q, mkL L (rep b k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mkL_cons, h, Option.bind_some, ih, rep_succ']

/-- `c` reaches `c'` in some number of steps. -/
def Run (c c' : Cfg 40 2) : Prop := ∃ k, nSteps sier40 k c = some c'

theorem Run.refl (c : Cfg 40 2) : Run c c := ⟨0, rfl⟩

theorem Run.trans {c c₁ c₂ : Cfg 40 2} (h₁ : Run c c₁) (h₂ : Run c₁ c₂) : Run c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, nSteps_bind_eq h₁ h₂⟩

theorem Run.step {c c₁ c₂ : Cfg 40 2} (h₁ : step sier40 c = some c₁) (h₂ : Run c₁ c₂) : Run c c₂ :=
  Run.trans ⟨1, step_one h₁⟩ h₂

theorem Run.sweep {k : ℕ} {c c₁ c₂ : Cfg 40 2} (h₁ : nSteps sier40 k c = some c₁) (h₂ : Run c₁ c₂) :
    Run c c₂ :=
  Run.trans ⟨k, h₁⟩ h₂

theorem Run.eq {c c₁ : Cfg 40 2} (h : c = c₁) : Run c c₁ := h ▸ Run.refl c

/-! ## The primality test (states `gM gG gH gI gL gF gB gA gK gD gN` and the cells `(W2, 1)`,
`(W3, 1)`, `(R3, 1)`)

This is the 14-state primality kernel of the 19-state Goldbach machine `goldbach_19` (Teruhashisama).
Our table has eleven of its states and the `1`-cells of the other three (in `W2`, `W3`, `R3`). Two
cells are changed, the exits: `(gD, 0)` leads into our prime path and `(gK, 0)` into our loop. Its
entry state is replaced by three erase cells (in `seed25`, `L5`, `W4`). The statements and the proofs of this section are adapted
from the kernel part of `Cryptids/Goldbach19.lean` in google-deepmind/cryptids pull request 47 (author
Teruhashisama; Apache 2.0, text in the file LICENSE-APACHE): the configurations `stage3Cfg` and
`kernelCfg`, the lemmas `stage3_enter_kernel` to `stage3_loop` and their invariants. Changes: written
for this machine with our step lemmas, blocks (`rep`) and `Run`; the entry erases three cells
(`test_entry`); the prime exit stops in `gD` reading the `0` right of the block (here `(gD, 0)` moves
left into the prime path); the composite exit stops after `(gK, 0) = 1 L L2` with the head inside the
block (`CompExit`: only the block's length is kept, not the position); "no divisor from `d` on" is
written out instead of `NoFactorFrom`.

The test divides the block of `p` ones by `d = 2, 3, ...`. The divisor is the split counter
`1^a 0 1^b` (`a + b = d`) at the left end of the block, the rest `1^r` of the dividend is right of
the head. One pass takes `d` cells off the rest again and again (`kernel_loop`); when the rest is
used up, either the counter is whole (`d` divides `p`: composite exit) or not (the next divisor,
`stage3_loop`). When the divisor has grown to the whole block (`r = 0`), `p` is prime. -/

/-- `gD` on the first cell of the rest `1^r` of the dividend; left of the head the divisor counter
(`b` ones, a `0`, `a` ones, a `0`), then `L`; right of the block a `0`, then `R`. -/
def stage3Cfg (a b r : ℕ) (L R : ListBlank (Fin 2)) : Cfg 40 2 :=
  ⟨qgD, Tape.mk' (rep 1 b ((rep 1 a (L.cons 0)).cons 0)) (rep 1 r (R.cons 0))⟩

/-- `gM` reading a `0` inside a pass: left of the head `u` ones, a `0`, `L`; right of it `v` zeros,
`m` ones, a `0`, `q` ones, a `0`, `R`. -/
def kernelCfg (u v m q : ℕ) (L R : ListBlank (Fin 2)) : Cfg 40 2 :=
  ⟨qgM, ⟨0, rep 1 u (L.cons 0), rep 0 v (rep 1 m ((rep 1 q (R.cons 0)).cons 0))⟩⟩

/-- A new divisor starts its pass. -/
theorem stage3_enter_kernel (a b r' : ℕ) (L R : ListBlank (Fin 2)) :
    Run (stage3Cfg a (b + 2) (r' + 1) L R) (kernelCfg 0 (a + b + 1) 1 r' L R) := by
  unfold stage3Cfg kernelCfg
  rw [rep_succ 1 r', mk'_cons]
  refine Run.step (sgD_1 _ _) ?_
  rw [rep_succ 1 (b + 1), mkL_cons]
  refine Run.step (sR3_1 _ _) ?_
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

/-- The divisor divides: `(gK, 0) = 1 L L2` closes the block, `L2` is inside it. -/
theorem kernel_finish_dvd (u m : ℕ) (L R : ListBlank (Fin 2)) :
    Run (kernelCfg u 0 (m + 1) 0 L R)
      ⟨qL2, mkL (rep 1 u (L.cons 0)) (rep 1 (m + 3) (R.cons 0))⟩ := by
  refine (kernel_sweep_q_zero u 0 m L R).trans ?_
  rw [rep_zero 1 ((rep 1 u (L.cons 0)).cons 0), mkL_cons]
  refine Run.step (sgK_0 _ _) ?_
  exact Run.refl _

/-- The divisor does not divide: the next divisor (`(gK, 1)`, `(W2, 1)`, `(W3, 1)`). -/
theorem kernel_finish_not_dvd (u v' m : ℕ) (L R : ListBlank (Fin 2)) :
    Run (kernelCfg u (v' + 1) (m + 1) 0 L R) (stage3Cfg u (v' + 3) m L R) := by
  refine (kernel_sweep_q_zero u (v' + 1) m L R).trans ?_
  unfold stage3Cfg
  rw [rep_succ 1 v', mkL_cons]
  refine Run.step (sgK_1 _ _) ?_
  rw [rep_succ 1 (m + 1), mk'_cons]
  refine Run.step (sW2_1 _ _) ?_
  rw [rep_succ 1 m, mk'_cons]
  refine Run.step (sW3_1 _ _) ?_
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

/-- The composite exit: from `c` the machine reaches `L2` inside the block of `p + 1` ones (`u` of
them from the head leftwards, `w` right of the head), a `0` and `L` left of the block, a `0` and `R`
right of it. -/
def CompExit (c : Cfg 40 2) (p : ℕ) (L R : ListBlank (Fin 2)) : Prop :=
  ∃ u w, u + w = p + 1 ∧ Run c ⟨qL2, mkL (rep 1 u (L.cons 0)) (rep 1 w (R.cons 0))⟩

theorem CompExit.of_run {c c' : Cfg 40 2} {p : ℕ} {L R : ListBlank (Fin 2)} (h : Run c c')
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
        exact ⟨u, m + 3, by omega, kernel_finish_dvd u m L R⟩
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

/-- The test entry: `seed25`, `L5`, `W4` erase the block's first three cells (the cells
`(seed25, 1)`, `(L5, 1)`, `(W4, 1)`), then `(W2, 1)` and `(W3, 1)` step over two cells: the first
divisor is `2`. -/
theorem test_entry (p' : ℕ) (Lg R : ListBlank (Fin 2)) :
    Run ⟨qseed25, Tape.mk' (Lg.cons 0) (rep 1 (p' + 5) (R.cons 0))⟩
      (stage3Cfg 0 2 p' ((Lg.cons 0).cons 0) R) := by
  unfold stage3Cfg
  rw [rep_succ 1 (p' + 4), mk'_cons]
  refine Run.step (sseed25_1 _ _) ?_
  rw [rep_succ 1 (p' + 3), mk'_cons]
  refine Run.step (sL5_1 _ _) ?_
  rw [rep_succ 1 (p' + 2), mk'_cons]
  refine Run.step (sW4_1 _ _) ?_
  rw [rep_succ 1 (p' + 1), mk'_cons]
  refine Run.step (sW2_1 _ _) ?_
  rw [rep_succ 1 p', mk'_cons]
  refine Run.step (sW3_1 _ _) ?_
  exact Run.refl _

/-- The test on a prime: `gD` reads the `0` right of the block, whose first three cells are `0`. -/
theorem test_prime {p : ℕ} (hp : Nat.Prime p) (Lg : ListBlank (Fin 2)) :
    Run ⟨qseed25, Tape.mk' (Lg.cons 0) (rep 1 (p + 3) B0)⟩
      ⟨qgD, ⟨0, rep 1 p ((rep 0 3 Lg).cons 0), B0⟩⟩ := by
  obtain ⟨hp2, hnf⟩ := Nat.prime_def_lt'.mp hp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := test_entry p' Lg B0
  have h2 := (stage3_loop p' 0 2 2 (p' + 2) ((Lg.cons 0).cons 0) B0 rfl (by omega) (by omega)
    (fun _ => rfl)).1 (fun x hx1 hx2 => hnf x hx1 hx2)
  have h := h1.trans h2
  unfold stage3Cfg at h
  rw [B0_cons_zero] at h
  exact h

/-- The test on a composite: `L2` is inside the block, which is whole again from its third cell
(`p + 1` ones); the first two cells are `0`. -/
theorem test_comp {p : ℕ} (hp2 : 2 ≤ p) (hnp : ¬ Nat.Prime p) (Lg : ListBlank (Fin 2)) :
    ∃ u w, u + w = p + 1 ∧
      Run ⟨qseed25, Tape.mk' (Lg.cons 0) (rep 1 (p + 3) B0)⟩
        ⟨qL2, mkL (rep 1 u (((Lg.cons 0).cons 0).cons 0)) (rep 1 w B0)⟩ := by
  have hnf : ¬ (∀ x, 2 ≤ x → x < p → ¬ x ∣ p) := fun h => hnp (Nat.prime_def_lt'.mpr ⟨hp2, h⟩)
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
  have h1 := test_entry p' Lg B0
  obtain ⟨u, w, huw, hr⟩ := (stage3_loop p' 0 2 2 (p' + 2) ((Lg.cons 0).cons 0) B0 rfl (by omega)
    (by omega) (fun _ => rfl)).2 hnf
  have h := h1.trans hr
  rw [B0_cons_zero] at h
  exact ⟨u, w, huw, h⟩

/-! ## The walking-hole loop (states `H R1 R2 R3 L1 L2 L3 L4 L5`)

`H` on a source cell `1` writes a hole `0`; `R1` runs right over the rest of the source to the
separator `0`, `R2` over the target to the blank, `R2 R3` append two `1`s; `L1` runs back to the
separator, `L2` to the hole, `L3` reads the cell `x` left of the hole and `L4` (`x = 1`) or `L5`
(`x = 0`) writes `x` into the hole; `H` is on the next source cell. So the source cell becomes `x`:
restored when the source sits right of a `1` (copy mode, the source is `K` from its second cell),
erased when it sits right of a `0` (consume mode, the source is `B`). -/

/-- The loop tape: `H` on the source, `m` source cells from the head on, the separator, a target
of `t` ones, then blank; `X` left of the head, its first cell is the mode cell. -/
def loopCfg (X : ListBlank (Fin 2)) (m t : ℕ) : Cfg 40 2 :=
  ⟨qH, Tape.mk' X (rep 1 m ((rep 1 t B0).cons 0))⟩

/-- One trip, `x = 1`. -/
theorem trip_one (X : ListBlank (Fin 2)) (s t : ℕ) :
    Run (loopCfg (X.cons 1) (s + 1) t) (loopCfg ((X.cons 1).cons 1) s (t + 2)) := by
  unfold loopCfg
  rw [rep_succ, mk'_cons]
  refine Run.step (sH_1 _ _) ?_
  refine Run.sweep (sweepR sR1_1 s _ _) ?_
  rw [mk'_cons]
  refine Run.step (sR1_0 _ _) ?_
  refine Run.sweep (sweepR sR2_1 t _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR2_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR3_0 _ _) ?_
  rw [← rep_succ]
  refine Run.sweep (sweepL sL1_1 (t + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_0 _ _) ?_
  refine Run.sweep (sweepL sL2_1 s _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL3_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sL4_0 _ _) ?_
  rw [← rep_succ']
  exact Run.refl _

/-- One trip, `x = 0`. -/
theorem trip_zero (X : ListBlank (Fin 2)) (s t : ℕ) :
    Run (loopCfg (X.cons 0) (s + 1) t) (loopCfg ((X.cons 0).cons 0) s (t + 2)) := by
  unfold loopCfg
  rw [rep_succ, mk'_cons]
  refine Run.step (sH_1 _ _) ?_
  refine Run.sweep (sweepR sR1_1 s _ _) ?_
  rw [mk'_cons]
  refine Run.step (sR1_0 _ _) ?_
  refine Run.sweep (sweepR sR2_1 t _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR2_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sR3_0 _ _) ?_
  rw [← rep_succ]
  refine Run.sweep (sweepL sL1_1 (t + 1) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL1_0 _ _) ?_
  refine Run.sweep (sweepL sL2_1 s _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL3_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sL5_0 _ _) ?_
  rw [← rep_succ']
  exact Run.refl _

theorem trip (x : Fin 2) (X : ListBlank (Fin 2)) (s t : ℕ) :
    Run (loopCfg (X.cons x) (s + 1) t) (loopCfg ((X.cons x).cons x) s (t + 2)) := by
  obtain rfl | rfl : x = 0 ∨ x = 1 := by revert x; decide
  · exact trip_zero X s t
  · exact trip_one X s t

/-- The whole loop over `m` source cells: every source cell becomes `x`, the target grows by
`2 m`, and `H` reads the separator. -/
theorem loop (x : Fin 2) : ∀ (m t : ℕ) (X : ListBlank (Fin 2)),
    Run (loopCfg (X.cons x) m t) (loopCfg (rep x m (X.cons x)) 0 (t + 2 * m)) := by
  intro m
  induction m with
  | zero => intro t X; exact Run.refl _
  | succ m ih =>
    intro t X
    refine (trip x X m t).trans ?_
    have h := ih (t + 2) (X.cons x)
    rw [show t + 2 + 2 * m = t + 2 * (m + 1) by omega, ← rep_succ'] at h
    exact h

/-- `H` on the separator is a test entry: `H` reads `0`, the target is right of it. -/
theorem loopCfg_zero (X : ListBlank (Fin 2)) (t : ℕ) :
    loopCfg X 0 t = ⟨qH, ⟨0, X, rep 1 t B0⟩⟩ := by
  unfold loopCfg
  rw [rep_zero, mk'_cons]

/-- Consume mode: `L5` reading the `0` left of a block of `b` ones (the tape is blank right of the
block) reaches the next test entry: the block is erased, the new block of `2 b` ones starts right
after it. -/
theorem consume (Le : ListBlank (Fin 2)) (b : ℕ) :
    Run ⟨qL5, ⟨0, Le, rep 1 b B0⟩⟩ ⟨qH, ⟨0, rep 0 b (Le.cons 0), rep 1 (2 * b) B0⟩⟩ := by
  refine Run.step (sL5_0 _ _) ?_
  have h := loop 0 b 0 Le
  rw [loopCfg_zero, Nat.zero_add] at h
  unfold loopCfg at h
  rw [rep_zero, B0_cons_zero] at h
  exact h

/-- The composite exit of the test: `L2` inside the block, which is whole again from its third cell
(`u` ones from the head leftwards, `w` ones right of the head), the block's first two cells are `0`
and the tape is blank right of the block. `L2` runs to the `0` left of the block, `L3` reads the
`0` left of that one, so the loop consumes the `u + w` ones: the next test entry has a block of
`2 (u + w)` ones. -/
theorem consume_exit (Le : ListBlank (Fin 2)) (u w : ℕ) :
    Run ⟨qL2, mkL (rep 1 u ((Le.cons 0).cons 0)) (rep 1 w B0)⟩
      ⟨qH, ⟨0, rep 0 (u + w) ((Le.cons 0).cons 0), rep 1 (2 * (u + w)) B0⟩⟩ := by
  refine Run.sweep (sweepL sL2_1 u _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL2_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sL3_0 _ _) ?_
  rw [mk'_cons, ← rep_add]
  exact consume (Le.cons 0) (u + w)

/-- Copy mode: `S` on the first cell of `K` (`k + 1` ones here, then blank) reaches the test entry
of `n = 1`: `K` is kept, a block of `2 k` ones follows it after one `0`. -/
theorem copy (Lc : ListBlank (Fin 2)) (k : ℕ) :
    Run ⟨qS, ⟨1, Lc, rep 1 k B0⟩⟩ ⟨qH, ⟨0, rep 1 k (Lc.cons 1), rep 1 (2 * k) B0⟩⟩ := by
  refine Run.step (sS_1 _ _) ?_
  have h := loop 1 k 0 Lc
  rw [loopCfg_zero, Nat.zero_add] at h
  unfold loopCfg at h
  rw [rep_zero, B0_cons_zero] at h
  exact h

/-! ## Prime path (states `W1 W2 W3 W4 X`)

The prime exit `(gD, 0) = 0 L W1`: `W1` erases the block from the right and reads the `0` left of
its ones, `W2` runs left over the zeros to the last cell of `K`, `W3 W4` append two ones to `K`,
`X` runs left over `K` to the separator and hands over to the counter (`Dm` on its nearest cell).
(The `1`-cells of `W2 W3 W4` belong to the test and its entry; they are not read here.) -/

theorem rep_zero_B0 (n : ℕ) : rep 0 n B0 = B0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, B0_cons_zero]

/-- From the prime exit (`gD` on the `0` right of the block's `p` ones; left of them a `0`, then
`g` more zeros, `K` of `m + 1` ones, the separator, the counter `Lc`; blank right of the head) to
`Dm` on the counter, with `K` of `m + 3` ones and blank beyond. -/
theorem prime_path (Lc : ListBlank (Fin 2)) (m g p : ℕ) :
    Run ⟨qgD, ⟨0, rep 1 p ((rep 0 g (rep 1 (m + 1) (Lc.cons 0))).cons 0), B0⟩⟩
        ⟨qDm, mkL Lc ((rep 1 (m + 3) B0).cons 0)⟩ := by
  refine Run.step (sgD_0 _ _) ?_
  refine Run.sweep (sweepL sW1_1 p _ _) ?_
  rw [mkL_cons]
  refine Run.step (sW1_0 _ _) ?_
  refine Run.sweep (sweepL sW2_0 g _ _) ?_
  rw [B0_cons_zero, rep_zero_B0, B0_cons_zero, rep_zero_B0, rep_succ, mkL_cons]
  refine Run.step (sW2_1 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sW3_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sW4_0 _ _) ?_
  rw [← rep_succ, ← rep_succ]
  refine Run.sweep (sweepL sX_1 (m + 2) _ _) ?_
  rw [mkL_cons]
  refine Run.step (sX_0 _ _) ?_
  rw [← rep_succ']
  exact Run.refl _

/-! ## Counter (states `Dm D0 D1 ret`)

Reams's binary counter with groups of two bits: each group is followed (on the tape, right of it)
by a marker `1`, the most significant group leftmost. Read from the right (nearest first), a group
is its marker, then its bits least significant first. `Dm` reads a marker (`1 L D0`); `D0` and `D1`
read the bits: a `0` becomes `1` and the borrow goes on (`1 L`), a `1` becomes `0` and `ret` runs
back right over the ones to the separator (`0 R S`). A borrow past the top group makes `Dm` read a
blank: `(Dm, 0)` is undefined, the machine halts. The counter always has eight groups. -/

/-- The `r` low bits of `u`, least significant first. -/
def bitsL : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | r + 1, u => (if u % 2 = 0 then 0 else 1) :: bitsL r (u / 2)

theorem bitsL_even (r u : ℕ) (h : u % 2 = 0) : bitsL (r + 1) u = 0 :: bitsL r (u / 2) := by
  simp [bitsL, h]

theorem bitsL_odd (r u : ℕ) (h : u % 2 = 1) : bitsL (r + 1) u = 1 :: bitsL r (u / 2) := by
  simp [bitsL, h]

/-- The cells of the counter value `c` in `G` groups, nearest first. -/
def ctrCells : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | G + 1, c => 1 :: (bitsL 2 (c % 4) ++ ctrCells G (c / 4))

/-- The state that reads the bit `2 - r` of a group (`r` bits of it still to read); `Dm` when the
group is done. -/
def Dst : ℕ → Fin 40
  | 0 => qDm
  | 1 => qD1
  | _ => qD0

theorem dst_one (r : ℕ) (hr : r < 2) (L R : ListBlank (Fin 2)) :
    step sier40 ⟨Dst (r + 1), ⟨1, L, R⟩⟩ = some ⟨qret, Tape.mk' (L.cons 0) R⟩ := by
  obtain _ | _ | r := r
  · exact sD1_1 L R
  · exact sD0_1 L R
  · omega

theorem dst_zero (r : ℕ) (hr : r < 2) (L R : ListBlank (Fin 2)) :
    step sier40 ⟨Dst (r + 1), ⟨0, L, R⟩⟩ = some ⟨Dst r, mkL L (R.cons 1)⟩ := by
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

/-- The whole counter of `G` groups: `c ≥ 1` is decremented and `ret` is back right of it;
`c = 0`: every cell becomes `1` and `Dm` reads the cell beyond the top group. -/
theorem ctr_dec : ∀ (G c : ℕ), c < 4 ^ G → ∀ (Lt Rr : ListBlank (Fin 2)) (j : ℕ),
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

/-- The counter on the tape: eight groups, blank beyond. -/
def ctr (c : ℕ) : ListBlank (Fin 2) := ListBlank.append (ctrCells 8 c) B0

/-- The test entry of `k`, `n` with counter `c` and a gap of `g` zeros: `H` reads the `0` left of
`B` (`k * 2 ^ n + 4` ones, blank beyond); left of it the gap, `K` (`k + 3` ones), `0`, the
counter. -/
def entry (c k n g : ℕ) : Cfg 40 2 :=
  ⟨qH, ⟨0, rep 0 g (rep 1 (k + 3) ((ctr c).cons 0)), rep 1 (k * 2 ^ n + 4) B0⟩⟩

/-- After a prime, with `c ≥ 1`: the counter is decremented and the next `k` starts at `n = 1`
(`K` already has its two new cells). -/
theorem next_k (c k : ℕ) (h1 : 1 ≤ c) (hc : c < 4 ^ 8) :
    Run ⟨qDm, mkL (ctr c) ((rep 1 (k + 5) B0).cons 0)⟩ (entry (c - 1) (k + 2) 1 0) := by
  obtain ⟨d1, -⟩ := ctr_dec 8 c hc B0 ((rep 1 (k + 5) B0).cons 0) 0
  refine (d1 h1).trans ?_
  rw [rep_zero, mk'_cons]
  refine Run.step (sret_0 _ _) ?_
  rw [show k + 5 = (k + 4) + 1 by omega, rep_succ, mk'_cons]
  refine (copy _ (k + 4)).trans (Run.eq ?_)
  unfold entry ctr
  rw [rep_zero, ← rep_succ', show k + 2 + 3 = k + 4 + 1 by omega,
    show (k + 2) * 2 ^ 1 + 4 = 2 * (k + 4) by rw [Nat.pow_one]; omega]

/-- After a prime, with `c = 0`: the machine halts. -/
theorem halt_k (k : ℕ) : ∃ c', Run ⟨qDm, mkL (ctr 0) ((rep 1 (k + 5) B0).cons 0)⟩ c' ∧
    step sier40 c' = none := by
  obtain ⟨-, d0⟩ := ctr_dec 8 0 (by decide) B0 ((rep 1 (k + 5) B0).cons 0) 0
  refine ⟨_, d0 rfl, ?_⟩
  rw [mkL_B0]
  exact sDm_0 _ _

/-- The seed tape in this notation (the list of `seed_149` ends in a visited blank cell). -/
theorem tape_seed : ListBlank.mk [(1 : Fin 2), 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0,
      1, 0, 1, 1, 1, 0, 1, 0, 1, 0] = rep 0 0 (rep 1 (1 + 3) ((ctr 39277).cons 0)) := by
  have h : rep 0 0 (rep 1 (1 + 3) ((ctr 39277).cons 0)) = ListBlank.mk [(1 : Fin 2), 1, 1, 1, 0, 1,
      1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] := rfl
  rw [h]
  exact ListBlank.mk_append_replicate_default [(1 : Fin 2), 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1,
    1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1] 1

/-- The blank tape reaches the first test entry: counter `39277`, `k = 1`, `n = 1`, no gap. -/
theorem seed : Run init (entry 39277 1 1 0) := by
  refine ⟨149, ?_⟩
  rw [seed_149]
  unfold entry
  rw [← tape_seed]
  rfl

/-! ## One round

`TestSpec` is what the primality test does (proved in `test_spec`, near the end): the entry state `seed25` on
the first cell of a block of `p + 3` ones, the `0` left of the block (the cell `H` has just read),
anything `Lg` left of that, blank right of the block. The entry erases the block's first three cells
and the test runs on the other `p` cells. If `p` is prime, the machine reaches `gD` reading the `0`
right of the block, whose first three cells are `0`. Otherwise it reaches `L2` inside the block,
which is whole again from its third cell (`p + 1` ones, `u` of them from the head leftwards); the
first two cells stay `0`. -/

def TestSpec : Prop := ∀ (Lg : ListBlank (Fin 2)) (p : ℕ), 2 ≤ p →
  (Nat.Prime p →
    Run ⟨qseed25, Tape.mk' (Lg.cons 0) (rep 1 (p + 3) B0)⟩
      ⟨qgD, ⟨0, rep 1 p ((rep 0 3 Lg).cons 0), B0⟩⟩) ∧
  (¬ Nat.Prime p → ∃ u w, u + w = p + 1 ∧
    Run ⟨qseed25, Tape.mk' (Lg.cons 0) (rep 1 (p + 3) B0)⟩
      ⟨qL2, mkL (rep 1 u (((Lg.cons 0).cons 0).cons 0)) (rep 1 w B0)⟩)

theorem cons3 (L : ListBlank (Fin 2)) : ((L.cons 0).cons 0).cons 0 = rep 0 3 L := rfl

theorem two_le_cand (k n : ℕ) (hk : 1 ≤ k) : 2 ≤ k * 2 ^ n + 1 := by
  have h : 1 * 1 ≤ k * 2 ^ n := Nat.mul_le_mul hk Nat.one_le_two_pow
  omega

/-- A composite: the next `n`, the gap grows by `|B| + 1`. At least one step. -/
theorem round_comp (hT : TestSpec) (c k n g : ℕ) (hk : 1 ≤ k)
    (hp : ¬ Nat.Prime (k * 2 ^ n + 1)) :
    ∃ t, nSteps sier40 (t + 1) (entry c k n g) =
      some (entry c k (n + 1) (g + k * 2 ^ n + 5)) := by
  obtain ⟨u, w, huw, hr0⟩ := (hT (rep 0 g (rep 1 (k + 3) ((ctr c).cons 0))) (k * 2 ^ n + 1)
    (two_le_cand k n hk)).2 hp
  have hr : Run ⟨qseed25, Tape.mk' ((rep 0 g (rep 1 (k + 3) ((ctr c).cons 0))).cons 0)
      (rep 1 (k * 2 ^ n + 1 + 3) B0)⟩ (entry c k (n + 1) (g + k * 2 ^ n + 5)) := by
    refine hr0.trans ((consume_exit _ u w).trans (Run.eq ?_))
    unfold entry
    rw [huw, cons3, ← rep_add, ← rep_add,
      show k * 2 ^ n + 1 + 1 + 3 + g = g + k * 2 ^ n + 5 by omega,
      show k * 2 ^ (n + 1) = 2 * (k * 2 ^ n) by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2],
      show 2 * (k * 2 ^ n + 1 + 1) = 2 * (k * 2 ^ n) + 4 by omega]
  obtain ⟨t, ht⟩ := hr
  exact ⟨t, nSteps_cons (sH_0 _ _) ht⟩

/-- A prime with counter `c ≥ 1`: the next `k`, at `n = 1`, no gap. -/
theorem round_prime (hT : TestSpec) (c k n g : ℕ) (hk : 1 ≤ k)
    (hp : Nat.Prime (k * 2 ^ n + 1)) (h1 : 1 ≤ c) (hc : c < 4 ^ 8) :
    Run (entry c k n g) (entry (c - 1) (k + 2) 1 0) := by
  refine Run.step (sH_0 _ _) ?_
  refine ((hT _ _ (two_le_cand k n hk)).1 hp).trans ?_
  rw [← rep_add]
  exact (prime_path _ (k + 2) (3 + g) _).trans (next_k c k h1 hc)

/-- A prime with counter `0`: the machine halts. -/
theorem round_halt (hT : TestSpec) (k n g : ℕ) (hk : 1 ≤ k)
    (hp : Nat.Prime (k * 2 ^ n + 1)) :
    ∃ c', Run (entry 0 k n g) c' ∧ step sier40 c' = none := by
  obtain ⟨c', hr, hs⟩ := halt_k k
  refine ⟨c', Run.step (sH_0 _ _) ?_, hs⟩
  refine ((hT _ _ (two_le_cand k n hk)).1 hp).trans ?_
  rw [← rep_add]
  exact (prime_path _ (k + 2) (3 + g) _).trans hr

/-- `m` composites in a row from `n = 1`: at least `m` steps. -/
theorem comp_steps (hT : TestSpec) (c k : ℕ) (hk : 1 ≤ k) : ∀ m : ℕ,
    (∀ n, 1 ≤ n → n < 1 + m → ¬ Nat.Prime (k * 2 ^ n + 1)) →
    ∃ g t, m ≤ t ∧ nSteps sier40 t (entry c k 1 0) = some (entry c k (1 + m) g) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, 0, le_rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨g, t, hmt, ht⟩ := ih (fun n h1 h2 => hm n h1 (by omega))
    obtain ⟨t', ht'⟩ := round_comp hT c k (1 + m) g hk (hm (1 + m) (by omega) (by omega))
    exact ⟨_, t + (t' + 1), by omega, nSteps_bind_eq ht ht'⟩

/-! ## The whole run

The odd `k` are `2 i + 1`; the test entry of `k = 2 i + 1` at `n = 1` has counter `39277 - i`.
The last one, `i = 39277`, is `k = 78555`; its prime makes the machine halt. -/

/-- `k * 2 ^ n + 1` is prime for some `n ≥ 1`. -/
def Good (k : ℕ) : Prop := ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1)

/-- With `Good k`, the first round of `k` (from `n = 1`) reaches the first prime. -/
theorem to_first_prime (hT : TestSpec) (c k : ℕ) (hk : 1 ≤ k) (hg : Good k) :
    ∃ n g, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1) ∧ Run (entry c k 1 0) (entry c k n g) := by
  classical
  let n0 := Nat.find hg
  obtain ⟨h1, hp⟩ := Nat.find_spec hg
  have hmin : ∀ n, 1 ≤ n → n < 1 + (n0 - 1) → ¬ Nat.Prime (k * 2 ^ n + 1) :=
    fun n hn hlt hpn => Nat.find_min hg (show n < n0 by omega) ⟨hn, hpn⟩
  obtain ⟨g, t, -, ht⟩ := comp_steps hT c k hk (n0 - 1) hmin
  refine ⟨n0, g, h1, hp, ⟨t, ?_⟩⟩
  rw [ht, show 1 + (n0 - 1) = n0 by omega]

/-- If every odd `k` before `2 i + 1` is good, the machine reaches the entry of `2 i + 1`. -/
theorem reach (hT : TestSpec) : ∀ i, i ≤ 39277 → (∀ j, j < i → Good (2 * j + 1)) →
    Run init (entry (39277 - i) (2 * i + 1) 1 0) := by
  intro i
  induction i with
  | zero => intro _ _; exact seed
  | succ i ih =>
    intro hi hg
    obtain ⟨n, g, hn, hp, hr⟩ := to_first_prime hT (39277 - i) (2 * i + 1) (by omega) (hg i (by omega))
    refine (ih (by omega) (fun j hj => hg j (by omega))).trans (hr.trans ?_)
    have h := round_prime hT (39277 - i) (2 * i + 1) n g (by omega) hp (by omega)
      (lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
    rw [show 39277 - i - 1 = 39277 - (i + 1) by omega, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega] at h
    exact h

/-- The machine halts on the blank tape if and only if every odd `k < 78557` has an `n ≥ 1`
with `k * 2 ^ n + 1` prime, provided the test does what `TestSpec` says. -/
theorem halts_iff_of_test (hT : TestSpec) : ConjectureMachines.Halts sier40 ↔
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
    -- the first bad odd number
    have hex : ∃ i, i ≤ 39277 ∧ ¬ Good (2 * i + 1) := by
      obtain ⟨i, rfl⟩ := hodd
      exact ⟨i, by omega, hbad⟩
    let i0 := Nat.find hex
    obtain ⟨hi0, hbad0⟩ := Nat.find_spec hex
    have hgood : ∀ j, j < i0 → Good (2 * j + 1) := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj ⟨by omega, h⟩
    obtain ⟨t1, h1⟩ := reach hT i0 hi0 hgood
    have hall : ∀ n, 1 ≤ n → n < 1 + (K + 1) → ¬ Nat.Prime ((2 * i0 + 1) * 2 ^ n + 1) :=
      fun n hn _ hp => hbad0 ⟨n, hn, hp⟩
    obtain ⟨g, t, ht, h2⟩ := comp_steps hT (39277 - i0) (2 * i0 + 1) (by omega) (K + 1) hall
    have := nSteps_bind_eq h1 h2
    rw [nSteps_eq_none_of_step_none (t1 + t) hK hnone (by omega)] at this
    cases this
  · intro hall
    have hgood : ∀ j, j < 39277 → Good (2 * j + 1) :=
      fun j hj => hall (2 * j + 1) ⟨j, rfl⟩ (by omega)
    have h1 := reach hT 39277 le_rfl hgood
    obtain ⟨n, g, hn, hp, hr⟩ := to_first_prime hT 0 78555 (by omega) (hall 78555 ⟨39277, rfl⟩ (by omega))
    obtain ⟨c', hc', hs⟩ := round_halt hT 78555 n g (by omega) hp
    obtain ⟨t, ht⟩ := h1.trans (hr.trans hc')
    rw [Part.dom_iff_mem]
    exact ⟨c', mem_eval'.mpr ⟨nSteps_reaches ht, hs⟩⟩

/-! ## The final theorem -/

/-- The primality test does what `TestSpec` says. -/
theorem test_spec : TestSpec := fun Lg _ hp2 =>
  ⟨fun hp => test_prime hp Lg, fun hnp => test_comp hp2 hnp Lg⟩

/-- **The 40-state machine `sier40` halts on the blank tape if and only if every odd `k < 78557`
has an `n ≥ 1` with `k * 2 ^ n + 1` prime.** (So it runs forever if and only if some odd
`k < 78557` is a Sierpinski number, which is the open half of the Sierpinski problem.) -/
theorem halts_sier40_iff : ConjectureMachines.Halts sier40 ↔
    ∀ k, Odd k → k < 78557 → ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1) :=
  halts_iff_of_test test_spec

/-! ## The table, printed back

`tableText` prints `sier40` in the format of `sier40.txt` (state names of the file, one
row per state, `---` for a halting cell); `tableText_eq` checks it against a copy of the
file's rows (the string in its statement; Lean does not read the file). -/

/-- The state names of `sier40.txt`, in file order. -/
def stateNames : List String := ["f0_0", "f0_1", "f0_2", "f0_3", "f0_4", "f14_0", "f14_1", "f14_2", "f14_3", "seed25", "H", "R1", "R2", "R3", "L1", "L2", "L3", "L4", "L5", "W1", "W2", "W3", "W4", "X", "D0", "D1", "ret", "S", "gM", "gG", "gH", "gI", "gL", "gF", "gB", "gA", "gK", "gD", "gN", "Dm"]

def cellText : Option (Fin 2 × Dir × Fin 40) → String
  | none => "---"
  | some (w, d, q) =>
    toString w.val ++ (match d with | .left => " L " | .right => " R ") ++ stateNames.getD q.val "?"

def tableText : String :=
  "\n".intercalate ((List.finRange 40).map fun q => -- one row per state
    stateNames.getD q.val "?" ++ " " ++ cellText (sier40.transition q 0) ++ " | " ++
      cellText (sier40.transition q 1))

theorem tableText_eq : tableText =
    "f0_0 1 R f0_1 | 0 R f0_4\n" ++
    "f0_1 1 R f0_2 | 0 L f0_1\n" ++
    "f0_2 0 R f0_3 | 1 L f0_2\n" ++
    "f0_3 1 L f0_1 | 1 R f0_0\n" ++
    "f0_4 1 R f14_0 | 1 R f0_3\n" ++
    "f14_0 0 R f14_1 | 1 R L4\n" ++
    "f14_1 0 R f14_2 | 1 R f14_3\n" ++
    "f14_2 1 L f14_2 | 1 L f14_0\n" ++
    "f14_3 0 R L4 | 1 R f14_1\n" ++
    "seed25 1 R S | 0 R L5\n" ++
    "H 0 R seed25 | 0 R R1\n" ++
    "R1 0 R R2 | 1 R R1\n" ++
    "R2 1 R R3 | 1 R R2\n" ++
    "R3 1 L L1 | 1 L gN\n" ++
    "L1 0 L L2 | 1 L L1\n" ++
    "L2 0 L L3 | 1 L L2\n" ++
    "L3 0 R L5 | 1 R L4\n" ++
    "L4 1 R H | 0 R f14_0\n" ++
    "L5 0 R H | 0 R W4\n" ++
    "W1 0 L W2 | 0 L W1\n" ++
    "W2 0 L W2 | 1 R W3\n" ++
    "W3 1 R W4 | 1 R gD\n" ++
    "W4 1 L X | 0 R W2\n" ++
    "X 0 L Dm | 1 L X\n" ++
    "D0 1 L D1 | 0 R ret\n" ++
    "D1 1 L Dm | 0 R ret\n" ++
    "ret 0 R S | 1 R ret\n" ++
    "S 1 R W3 | 1 R H\n" ++
    "gM 0 R gG | 1 L gB\n" ++
    "gG 1 R gG | 0 R gH\n" ++
    "gH 1 R gI | 1 R gH\n" ++
    "gI 0 L gA | 0 L gL\n" ++
    "gL 1 L gF | 1 L gL\n" ++
    "gF 1 R gM | 0 L gF\n" ++
    "gB 0 R gM | 0 L gB\n" ++
    "gA 1 L gK | 1 L gA\n" ++
    "gK 1 L L2 | 1 R W2\n" ++
    "gD 0 L W1 | 0 L R3\n" ++
    "gN 0 L gB | 0 L gN\n" ++
    "Dm --- | 1 L D0" := by
  decide +kernel

/-! ## Checks

The axiom lists below are checked: the build fails if any of them changes. -/

/-- info: 'ConjectureMachines.Sierpinski40.seed_149' does not depend on any axioms -/
#guard_msgs in
#print axioms seed_149

/-- info: 'ConjectureMachines.Sierpinski40.tableText_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms tableText_eq

/-- info: 'ConjectureMachines.Sierpinski40.halts_iff_of_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms halts_iff_of_test

/-- info: 'ConjectureMachines.Sierpinski40.test_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms test_spec

/-- info: 'ConjectureMachines.Sierpinski40.halts_sier40_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms halts_sier40_iff

end ConjectureMachines.Sierpinski40
