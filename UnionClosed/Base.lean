/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
Portions are adapted from google-deepmind/cryptids (commit 064db44), Copyright (c) 2026 Google LLC,
Apache 2.0 (text in the file LICENSE-APACHE): the tape and step helpers (`B0` to `stepL`), from
`Cryptids/ErdosTernary15.lean`, by way of `Core12/Core.lean` of veljjanoski/cryptid-machines, where they
were changed to be stated for any number of states (`Machine n m`). Here they are used with the framework
copy in `UnionClosed/Machines.lean`. The adapted portions stay under Apache 2.0. `rep`, `sweepR`, `sweepL`,
`Run` and `Run1` are taken from `Core12/Core.lean` (MIT).
-/
import UnionClosed.Machines
import Mathlib.Data.Nat.Prime.Basic

namespace ConjectureMachines.UC

open Turing (Dir)
open StateTransition

variable {n m : ℕ} [NeZero n] [NeZero m]

/-! ## Tape and step helpers -/

/-- The all-blank half tape. -/
def B0 : ListBlank (Fin m) := ListBlank.mk []

theorem B0_cons_zero : (B0 : ListBlank (Fin m)).cons 0 = B0 := ListBlank.cons_head_tail B0

/-- Head on the first cell of `L`. -/
def mkL (L R : ListBlank (Fin m)) : Tape (Fin m) := ⟨L.head, L.tail, R⟩

@[simp] theorem mkL_cons (a : Fin m) (L R : ListBlank (Fin m)) : mkL (L.cons a) R = ⟨a, L, R⟩ := by
  simp [mkL]

@[simp] theorem mk'_cons (a : Fin m) (L R : ListBlank (Fin m)) : Tape.mk' L (R.cons a) = ⟨a, L, R⟩ := by
  simp [Tape.mk']

@[simp] theorem mk'_B0 (L : ListBlank (Fin m)) : Tape.mk' L B0 = ⟨0, L, B0⟩ := rfl

theorem mkL_B0 (R : ListBlank (Fin m)) : mkL B0 R = ⟨0, B0, R⟩ := rfl

/-- `k` steps of `M` from `c`, or `none` if `M` halts first. -/
def nSteps (M : Machine n m) (k : ℕ) : Cfg n m → Option (Cfg n m) :=
  Nat.rec (motive := fun _ => Cfg n m → Option (Cfg n m))
    (fun c => some c)
    (fun _ ih c => (step M c).bind ih)
    k

@[simp] theorem nSteps_zero (M : Machine n m) (c : Cfg n m) : nSteps M 0 c = some c := rfl

@[simp] theorem nSteps_succ (M : Machine n m) (k : ℕ) (c : Cfg n m) :
    nSteps M (k + 1) c = (step M c).bind (nSteps M k) := rfl

theorem nSteps_reaches {M : Machine n m} {k : ℕ} {c c' : Cfg n m}
    (h : nSteps M k c = some c') : Reaches (step M) c c' := by
  induction k generalizing c with
  | zero =>
    injection h with h'
    subst h'
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c₁, hstep, hrest⟩ := h
    exact Relation.ReflTransGen.head hstep (ih hrest)

theorem nSteps_add {M : Machine n m} (j k : ℕ) (c : Cfg n m) :
    nSteps M (j + k) c = (nSteps M j c).bind (nSteps M k) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, nSteps_succ, nSteps_succ]
    cases step M c <;> simp [ih]

theorem nSteps_bind_eq {M : Machine n m} {j k : ℕ} {c c₁ c₂ : Cfg n m}
    (h₁ : nSteps M j c = some c₁) (h₂ : nSteps M k c₁ = some c₂) :
    nSteps M (j + k) c = some c₂ := by
  rw [nSteps_add, h₁, Option.bind_some, h₂]

theorem nSteps_cons {M : Machine n m} {k : ℕ} {c c₁ c₂ : Cfg n m}
    (h₁ : step M c = some c₁) (h₂ : nSteps M k c₁ = some c₂) :
    nSteps M (k + 1) c = some c₂ := by
  rw [nSteps_succ, h₁, Option.bind_some, h₂]

theorem step_one {M : Machine n m} {c c₁ : Cfg n m} (h : step M c = some c₁) :
    nSteps M 1 c = some c₁ := by
  rw [nSteps_succ, h]; rfl

theorem reaches_imp_nSteps {M : Machine n m} {a b : Cfg n m}
    (h : Reaches (step M) a b) : ∃ k, nSteps M k a = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, nSteps_bind_eq hk (step_one hstep)⟩

theorem nSteps_eq_none_of_step_none {M : Machine n m} {k : ℕ} (s : ℕ) {a b : Cfg n m}
    (hk : nSteps M k a = some b) (hnone : step M b = none) (hks : k < s) :
    nSteps M s a = none := by
  have hs : s = k + ((s - k - 1) + 1) := by omega
  rw [hs, nSteps_add, hk, Option.bind_some, nSteps_succ, hnone, Option.bind_none]

/-- A cell that writes `b` and moves right. -/
theorem stepR {M : Machine n m} {q q' : Fin n} {a b : Fin m}
    (h : M.transition q a = some (b, .right, q')) (L R : ListBlank (Fin m)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', Tape.mk' (L.cons b) R⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-- A cell that writes `b` and moves left. -/
theorem stepL {M : Machine n m} {q q' : Fin n} {a b : Fin m}
    (h : M.transition q a = some (b, .left, q')) (L R : ListBlank (Fin m)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q', mkL L (R.cons b)⟩ := by
  simp only [step, h, Option.map_some]; rfl

/-- An undefined cell: the machine halts. -/
theorem stepN {M : Machine n m} {q : Fin n} {a : Fin m}
    (h : M.transition q a = none) (L R : ListBlank (Fin m)) :
    step M ⟨q, ⟨a, L, R⟩⟩ = none := by
  simp only [step, h, Option.map_none]

/-! ## Blocks -/

/-- `k` cells holding `a` in front of `L` (nearest first). -/
def rep (a : Fin m) (k : ℕ) (L : ListBlank (Fin m)) : ListBlank (Fin m) :=
  ListBlank.append (List.replicate k a) L

theorem rep_zero (a : Fin m) (L : ListBlank (Fin m)) : rep a 0 L = L := rfl

theorem rep_succ (a : Fin m) (k : ℕ) (L : ListBlank (Fin m)) : rep a (k + 1) L = (rep a k L).cons a :=
  rfl

theorem rep_succ' (a : Fin m) (k : ℕ) (L : ListBlank (Fin m)) : rep a (k + 1) L = rep a k (L.cons a) := by
  rw [rep, List.replicate_succ', ListBlank.append_assoc]
  rfl

theorem rep_add (a : Fin m) (j k : ℕ) (L : ListBlank (Fin m)) : rep a (j + k) L = rep a j (rep a k L) := by
  rw [rep, List.replicate_add, ListBlank.append_assoc]
  rfl

/-! ## Sweeps and chained runs -/

/-- A state that reads `a`, writes `b` and moves right to itself crosses `k` cells `a`. -/
theorem sweepR {M : Machine n m} {q : Fin n} {a b : Fin m}
    (h : ∀ L R, step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, Tape.mk' (L.cons b) R⟩)
    (k : ℕ) (L R : ListBlank (Fin m)) :
    nSteps M k ⟨q, Tape.mk' L (rep a k R)⟩ = some ⟨q, Tape.mk' (rep b k L) R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mk'_cons, h, Option.bind_some, ih, rep_succ']

/-- A state that reads `a`, writes `b` and moves left to itself crosses `k` cells `a`. -/
theorem sweepL {M : Machine n m} {q : Fin n} {a b : Fin m}
    (h : ∀ L R, step M ⟨q, ⟨a, L, R⟩⟩ = some ⟨q, mkL L (R.cons b)⟩)
    (k : ℕ) (L R : ListBlank (Fin m)) :
    nSteps M k ⟨q, mkL (rep a k L) R⟩ = some ⟨q, mkL L (rep b k R)⟩ := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [nSteps_succ, rep_succ, mkL_cons, h, Option.bind_some, ih, rep_succ']

/-- `c` reaches `c'` in some number of steps of `M`. -/
def Run (M : Machine n m) (c c' : Cfg n m) : Prop := ∃ k, nSteps M k c = some c'

theorem Run.refl {M : Machine n m} (c : Cfg n m) : Run M c c := ⟨0, rfl⟩

theorem Run.trans {M : Machine n m} {c c₁ c₂ : Cfg n m} (h₁ : Run M c c₁) (h₂ : Run M c₁ c₂) :
    Run M c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, nSteps_bind_eq h₁ h₂⟩

theorem Run.step {M : Machine n m} {c c₁ c₂ : Cfg n m} (h₁ : step M c = some c₁) (h₂ : Run M c₁ c₂) :
    Run M c c₂ :=
  Run.trans ⟨1, step_one h₁⟩ h₂

theorem Run.sweep {M : Machine n m} {k : ℕ} {c c₁ c₂ : Cfg n m} (h₁ : nSteps M k c = some c₁)
    (h₂ : Run M c₁ c₂) : Run M c c₂ :=
  Run.trans ⟨k, h₁⟩ h₂

theorem Run.eq {M : Machine n m} {c c₁ : Cfg n m} (h : c = c₁) : Run M c c₁ := h ▸ Run.refl c

/-- `c` reaches `c'` in at least one step of `M`. -/
def Run1 (M : Machine n m) (c c' : Cfg n m) : Prop := ∃ k, 1 ≤ k ∧ nSteps M k c = some c'

theorem Run1.run {M : Machine n m} {c c' : Cfg n m} (h : Run1 M c c') : Run M c c' := by
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk⟩

theorem Run1.of_step {M : Machine n m} {c c₁ c₂ : Cfg n m} (h₁ : step M c = some c₁)
    (h₂ : Run M c₁ c₂) : Run1 M c c₂ := by
  obtain ⟨k, hk⟩ := h₂
  exact ⟨k + 1, by omega, nSteps_cons h₁ hk⟩

theorem Run1.trans_run {M : Machine n m} {c c₁ c₂ : Cfg n m} (h₁ : Run1 M c c₁)
    (h₂ : Run M c₁ c₂) : Run1 M c c₂ := by
  obtain ⟨k₁, hk, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

theorem Run.trans_run1 {M : Machine n m} {c c₁ c₂ : Cfg n m} (h₁ : Run M c c₁)
    (h₂ : Run1 M c₁ c₂) : Run1 M c c₂ := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, hk, h₂⟩ := h₂
  exact ⟨k₁ + k₂, by omega, nSteps_bind_eq h₁ h₂⟩

end ConjectureMachines.UC
