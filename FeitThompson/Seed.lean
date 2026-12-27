/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.Order

/-!
# The start-up

From the blank tape the final machine `m73` reaches, after `seedSteps` steps, the first test of the true
run: the `y` phase with the candidate `5` (`D` on the last cell of a block of five ones, then a zero, the
post, a zero and the cell). The steps are checked by computation in the kernel.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The configuration of `m73` that corresponds to a configuration of `m97`: the state is mapped, the tape
is kept. -/
def mapC (c : Cfg ND 2) : Cfg NF 2 := ⟨fmap c.state, c.tape⟩

/-- The checker: after `k` steps from the blank tape `m73` has the given state, head cell and cells. -/
def chk (k : ℕ) (q : Fin NF) (h : Fin 2) (l r : List (Fin 2)) : Bool :=
  match nSteps m73 k init with
  | some c => decide (c.state = q) && decide (c.tape.head = h) && decide (c.tape.left.toList = l) &&
      decide (c.tape.right.toList = r)
  | none => false

set_option maxRecDepth 100000 in
theorem seed_chk : chk seedSteps (fmap qD) 1 seedL seedR = true := by
  decide +kernel

/-- The first test, with the cells written out. -/
def seedCfg : Cfg NF 2 := ⟨fmap qD, ⟨1, ListBlank.mk seedL, ListBlank.mk seedR⟩⟩

theorem seedCfg_eq : seedCfg = mapC (ycfg 3) := rfl

/-- The checker is sound. -/
theorem chk_sound (k : ℕ) (q : Fin NF) (h : Fin 2) (l r : List (Fin 2)) (hc : chk k q h l r = true) :
    nSteps m73 k init = some ⟨q, ⟨h, ListBlank.mk l, ListBlank.mk r⟩⟩ := by
  unfold chk at hc
  cases hn : nSteps m73 k init with
  | none => rw [hn] at hc; cases hc
  | some c =>
    rw [hn] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    obtain ⟨q', ⟨h', L, R⟩⟩ := c
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rw [ListBlank.mk_toList, ListBlank.mk_toList]

theorem seed_run : nSteps m73 seedSteps init = some seedCfg := chk_sound seedSteps (fmap qD) 1 _ _ seed_chk

/-- The start-up: from the blank tape to the first test of the true run. -/
theorem seed : nSteps m73 seedSteps init = some (mapC (ycfg 3)) := seedCfg_eq ▸ seed_run

end ConjectureMachines.FeitThompson
