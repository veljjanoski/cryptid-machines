/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import HardyLittlewood2.Test

/-!
# The start-up

From the blank tape the machine reaches, after 454 steps, the test of the number `6` with the true
tape: `M` has 6 cells, `C` is empty, and the blocks are those of the gaps `2, 2` (from `1` to `3`, `5`).
The 454 steps are checked by computation in the kernel.
-/
namespace ConjectureMachines.HardyLittlewood2

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The checker: after `k` steps from the blank tape the machine has the given state, head cell and cells. -/
def chk (k : ℕ) (q : Fin 50) (h : Fin 2) (l r : List (Fin 2)) : Bool :=
  match nSteps m50 k init with
  | some c => decide (c.state = q) && decide (c.tape.head = h) && decide (c.tape.left.toList = l) &&
      decide (c.tape.right.toList = r)
  | none => false

set_option maxRecDepth 100000 in
theorem seed_chk : chk 454 qD 1 [1, 1, 1, 1, 1]
    [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1] = true := by
  decide +kernel

/-- The test of the number `6`, with the cells written out. -/
def seedCfg : Cfg 50 2 :=
  ⟨qD, ⟨1, ListBlank.mk [1, 1, 1, 1, 1],
    ListBlank.mk [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1]⟩⟩

theorem seedCfg_eq : seedCfg = TestCfg 5 0 [2] [2, 2] := rfl

/-- The checker is sound. -/
theorem chk_sound (k : ℕ) (q : Fin 50) (h : Fin 2) (l r : List (Fin 2)) (hc : chk k q h l r = true) :
    nSteps m50 k init = some ⟨q, ⟨h, ListBlank.mk l, ListBlank.mk r⟩⟩ := by
  unfold chk at hc
  cases hn : nSteps m50 k init with
  | none => rw [hn] at hc; cases hc
  | some c =>
    rw [hn] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    obtain ⟨q', ⟨h', L, R⟩⟩ := c
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rw [ListBlank.mk_toList, ListBlank.mk_toList]

theorem seed_run : nSteps m50 454 init = some seedCfg := chk_sound 454 qD 1 _ _ seed_chk

/-- The start-up: 454 steps from the blank tape to the test of `6`. -/
theorem seed : nSteps m50 454 init = some (TestCfg 5 0 [2] [2, 2]) := seedCfg_eq ▸ seed_run

end ConjectureMachines.HardyLittlewood2
