/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.Go
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# The primality test, from two entries

The core tests a block of `b + 2` ones that has two zeros on its left and a zero on its right. The
machine enters it in `D` on the last cell of the block (`tcfg`) or, after a pair test, on the cell before
the last one (`tcfgE`). The answer is the same: for a prime `K` ends on the zero left of the block and the
block is unchanged; for a composite number `K` ends on a zero inside the block, and the cell left of the
block holds a `1`.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The test entry on the last cell of a block of `b + 2` ones. -/
def tcfg (b : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qD, ⟨1, rep 1 (b + 1) ((Lc.cons 0).cons 0), R.cons 0⟩⟩

/-- The test entry on the cell before the last one of a block of `b + 2` ones. -/
def tcfgE (b : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qD, ⟨1, rep 1 b ((Lc.cons 0).cons 0), (R.cons 0).cons 1⟩⟩

/-- One of the two entries (the early one needs a block of at least three cells). -/
def IsT (b : ℕ) (Lc R : ListBlank (Fin 2)) (c : Cfg ND 2) : Prop :=
  c = tcfg b Lc R ∨ (1 ≤ b ∧ c = tcfgE b Lc R)

/-- The exit of the test of a prime. -/
def kprime (b : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qK, ⟨0, Lc.cons 0, rep 1 (b + 2) (R.cons 0)⟩⟩

/-- The exit of the test of a composite number: `j + 1` ones left of the hole, `s + 1` right of it. -/
def kcomp (j s : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qK, ⟨0, rep 1 (j + 1) (Lc.cons 0), rep 1 (s + 1) (R.cons 0)⟩⟩

theorem t_prime (b : ℕ) (hp : (b + 2).Prime) (Lc R : ListBlank (Fin 2)) (c : Cfg ND 2)
    (h : IsT b Lc R c) : Run m97 c (kprime b Lc R) := by
  rcases h with rfl | ⟨hb, rfl⟩
  · exact core.test_prime b hp Lc R
  · obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
    obtain ⟨j, hj, hjd, -, hrun⟩ := core.rounds e 0 e 1 Lc R (Nat.zero_add e)
    have h1 : j + 1 = 1 ∨ j + 1 = e + 1 + 2 := (Nat.dvd_prime hp).1 hjd
    have hj0 : j = 0 := by omega
    subst hj0
    exact hrun

theorem t_comp (b : ℕ) (hc : ¬ (b + 2).Prime) (Lc R : ListBlank (Fin 2)) (c : Cfg ND 2)
    (h : IsT b Lc R c) : ∃ j s, j + s = b ∧ Run m97 c (kcomp j s Lc R) := by
  rcases h with rfl | ⟨hb, rfl⟩
  · exact core.test_composite b hc Lc R
  · obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
    obtain ⟨j, hj, hjd, hmax, hrun⟩ := core.rounds e 0 e 1 Lc R (Nat.zero_add e)
    obtain ⟨d, hd, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hc
    have hne : d ≠ e + 2 := by
      rintro rfl
      have h1 : (e + 2) ∣ 1 := (Nat.dvd_add_right (dvd_refl (e + 2))).1 (by
        rw [show e + 2 + 1 = e + 1 + 2 by omega]; exact hd)
      have := Nat.le_of_dvd (by omega) h1
      omega
    have hjpos : 1 ≤ j := by
      by_contra hlt
      have hj0 : j = 0 := by omega
      subst hj0
      exact hmax (d - 1) (by omega) (by omega) (by rw [show d - 1 + 1 = d by omega]; exact hd)
    obtain ⟨j1, rfl⟩ : ∃ j1, j = j1 + 1 := ⟨j - 1, by omega⟩
    refine ⟨j1, e + 1 - j1, by omega, ?_⟩
    have hs : e + 1 + 1 - (j1 + 1) = e + 1 - j1 := by omega
    rw [hs] at hrun
    exact hrun

end ConjectureMachines.FeitThompson
