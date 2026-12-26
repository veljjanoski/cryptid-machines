/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Gilbreath.Test

/-!
# The start-up

From the blank tape the final machine `m36` reaches, after `seedSteps` steps, the test of the number `6`
with the true tape: `M` has 6 cells, the gap block is empty, and the blocks are those of the list `2, 1`
(the first entry `2` has one cell, the entry `1` has two). The steps are checked by computation in the
kernel.
-/
namespace ConjectureMachines.Gilbreath

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The configuration of `m36` that corresponds to a configuration of `m39`: the state is mapped, the tape
is kept. -/
def mapC (c : Cfg ND 2) : Cfg NF 2 := ⟨fmap c.state, c.tape⟩

/-- The checker: after `k` steps from the blank tape `m36` has the given state, head cell and cells. -/
def chk (k : ℕ) (q : Fin NF) (h : Fin 2) (l r : List (Fin 2)) : Bool :=
  match nSteps m36 k init with
  | some c => decide (c.state = q) && decide (c.tape.head = h) && decide (c.tape.left.toList = l) &&
      decide (c.tape.right.toList = r)
  | none => false

set_option maxRecDepth 100000 in
theorem seed_chk : chk seedSteps (fmap qD) 1 seedL seedR = true := by
  decide +kernel

/-- The test of the number `6`, with the cells written out. -/
def seedCfg : Cfg NF 2 := ⟨fmap qD, ⟨1, ListBlank.mk seedL, ListBlank.mk seedR⟩⟩

theorem seedCfg_eq : seedCfg = mapC (TS 5 0 [0, 1]) := rfl

/-- The checker is sound. -/
theorem chk_sound (k : ℕ) (q : Fin NF) (h : Fin 2) (l r : List (Fin 2)) (hc : chk k q h l r = true) :
    nSteps m36 k init = some ⟨q, ⟨h, ListBlank.mk l, ListBlank.mk r⟩⟩ := by
  unfold chk at hc
  cases hn : nSteps m36 k init with
  | none => rw [hn] at hc; cases hc
  | some c =>
    rw [hn] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    obtain ⟨q', ⟨h', L, R⟩⟩ := c
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rw [ListBlank.mk_toList, ListBlank.mk_toList]

theorem seed_run : nSteps m36 seedSteps init = some seedCfg := chk_sound seedSteps (fmap qD) 1 _ _ seed_chk

/-- The start-up: from the blank tape to the test of `6`. -/
theorem seed : nSteps m36 seedSteps init = some (mapC (TS 5 0 [0, 1])) := seedCfg_eq ▸ seed_run

end ConjectureMachines.Gilbreath
