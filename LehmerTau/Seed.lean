/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.Sums

/-!
# The start-up

From the blank tape the final machine `m133` reaches, after `seedSteps` steps, the start of the round of `n = 4`:
`z0` on the wall's `0`, `X = 1^23 H 1^12`, the frame of `3` and the frame of `1`, the pairs `(3, 1)`, the pile
one cell. The steps are checked by computation in the kernel.
-/
namespace ConjectureMachines.LehmerTau

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The configuration of `m133` that corresponds to a configuration of `m128`: the state is mapped, the tape
is kept. -/
def mapC (c : Cfg ND 2) : Cfg NF 2 := ⟨fmap c.state, c.tape⟩

/-- The checker: after `k` steps from the blank tape `m133` has the given state, head cell and cells. -/
def chk (k : ℕ) (q : Fin NF) (h : Fin 2) (l r : List (Fin 2)) : Bool :=
  match nSteps m133 k init with
  | some c => decide (c.state = q) && decide (c.tape.head = h) && decide (c.tape.left.toList = l) &&
      decide (c.tape.right.toList = r)
  | none => false

set_option maxRecDepth 100000 in
theorem seed_chk : chk seedSteps (fmap qz0) seedH seedL seedR = true := by
  decide +kernel

/-- The start of the first round, with the cells written out. -/
def seedCfg : Cfg NF 2 := ⟨fmap qz0, ⟨seedH, ListBlank.mk seedL, ListBlank.mk seedR⟩⟩

theorem seedCfg_eq : seedCfg = mapC (startCfg 9 2) := rfl

/-- The checker is sound. -/
theorem chk_sound (k : ℕ) (q : Fin NF) (h : Fin 2) (l r : List (Fin 2)) (hc : chk k q h l r = true) :
    nSteps m133 k init = some ⟨q, ⟨h, ListBlank.mk l, ListBlank.mk r⟩⟩ := by
  unfold chk at hc
  cases hn : nSteps m133 k init with
  | none => rw [hn] at hc; cases hc
  | some c =>
    rw [hn] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    obtain ⟨q', ⟨h', L, R⟩⟩ := c
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rw [ListBlank.mk_toList, ListBlank.mk_toList]

/-- The start-up: from the blank tape to the start of the round of `n = 4`. -/
theorem seed : nSteps m133 seedSteps init = some (mapC (startCfg 9 2)) :=
  seedCfg_eq ▸ chk_sound seedSteps (fmap qz0) seedH _ _ seed_chk

end ConjectureMachines.LehmerTau
