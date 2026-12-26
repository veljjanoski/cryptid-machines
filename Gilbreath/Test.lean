/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Gilbreath.Update

/-!
# The test of a number

The machine tests the number `k + 1` with the 12-state primality core (`TS k c bs`: `M` has `k + 1`
cells, the gap block has `c` cells, the stored blocks are `bs`).

* composite: `M` and the gap block get one more cell each, and the next number is tested (`comp_step'`);
* prime: `M` gets one more cell and moves one cell to the left, the gap block is the first carry, and the
  update of `Update.lean` follows (`prime_step`).
-/
namespace ConjectureMachines.Gilbreath

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- A test, with any right part `X` behind the gap block. -/
def TC (k c : ℕ) (X : ListBlank (Fin 2)) : Cfg ND 2 := ⟨qD, ⟨1, rep 1 k B0, (rep 1 c X).cons 0⟩⟩

/-- A test is a test entry of the core. -/
theorem TC_entry (b c : ℕ) (X : ListBlank (Fin 2)) : TC (b + 1) c X = core.roundCfg 0 b 0 B0 (rep 1 c X) := by
  rw [Core.roundCfg_entry, B0_cons_zero, B0_cons_zero]
  rfl

/-- After a composite: `K` fills the hole, `V` reads the `1` on its left, `LL` runs to the left end and
adds a cell, `RR` runs to the right end and fills the separator, `E1` opens the new separator one cell to
the left. -/
theorem comp_exit (j s : ℕ) (R : ListBlank (Fin 2)) :
    Run1 m39 (core.exitCfg (j + 1) s B0 R) ⟨qD, ⟨1, rep 1 (j + s + 2) B0, (R.cons 1).cons 0⟩⟩ := by
  unfold Core.exitCfg
  rw [B0_cons_zero]
  refine Run1.of_step (sK_0 _ _) ?_
  rw [rep_succ 1 j B0, mkL_cons]
  refine Run.step (sV_1 _ _) ?_
  show Run m39 ⟨qLL, mkL (rep 1 j B0) (rep 1 (s + 1 + 1 + 1) (R.cons 0))⟩ _
  refine Run.sweep (LL_ones j _ _) ?_
  rw [← rep_add 1 j (s + 1 + 1 + 1) (R.cons 0), mkL_B0]
  refine Run.step (sLL_0 _ _) ?_
  refine Run.sweep (RR_ones (j + (s + 1 + 1 + 1)) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sRR_0 _ _) ?_
  have e : j + (s + 1 + 1 + 1) = j + s + 2 + 1 := by omega
  rw [← rep_succ' 1 (j + (s + 1 + 1 + 1)) B0, rep_succ 1 (j + (s + 1 + 1 + 1)) B0, mkL_cons]
  refine Run.step (sE1_1 _ _) ?_
  rw [e, rep_succ 1 (j + s + 2) B0, mkL_cons]
  exact Run.refl _

/-- A composite number: the next number is tested, with one more cell in the gap block. -/
theorem comp_step (b c : ℕ) (X : ListBlank (Fin 2)) (hnp : ¬ (b + 2).Prime) :
    Run1 m39 (TC (b + 1) c X) (TC (b + 2) (c + 1) X) := by
  obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hnp B0 (rep 1 c X)
  rw [TC_entry]
  refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) (Run.eq ?_))
  have e : j + s + 2 = b + 2 := by omega
  rw [e]
  rfl

/-- After a prime: `K` and `V` add two cells on the left, `PR` runs to the separator, `p1` clears the
last cell of `M`, and `c`, `xt` make the gap block the first carry. -/
theorem prime_exit (b w : ℕ) (X : ListBlank (Fin 2)) :
    Run1 m39 (core.exitCfg 0 (b + 1) B0 (rep 1 (w + 1) X))
      ⟨qc, Tape.mk' ((((rep 1 (b + 1 + 1 + 1) B0).cons 0).cons 0).cons 1) (rep 1 w X)⟩ := by
  unfold Core.exitCfg
  rw [rep_zero 1 (B0.cons 0), B0_cons_zero]
  refine Run1.of_step (sK_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (sV_0 _ _) ?_
  show Run m39 ⟨qPR, Tape.mk' (B0.cons 1) (rep 1 (b + 1 + 1 + 1) ((rep 1 (w + 1) X).cons 0))⟩ _
  refine Run.sweep (PR_ones (b + 1 + 1 + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sPR_0 _ _) ?_
  rw [← rep_succ' 1 (b + 1 + 1 + 1) B0, rep_succ 1 (b + 1 + 1 + 1) B0, mkL_cons]
  refine Run.step (sp1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sc_0 _ _) ?_
  rw [rep_succ 1 w X, mk'_cons]
  refine Run.step (sxt_1 _ _) ?_
  exact Run.refl _

/-- The test of the number `k + 1`: the gap block has `c` cells, the stored blocks are `bs`. -/
def TS (k c : ℕ) (bs : List ℕ) : Cfg ND 2 := TC k c ((BW bs B0).cons 0)

theorem comp_step' (k c : ℕ) (bs : List ℕ) (hk : 1 ≤ k) (hnp : ¬ (k + 1).Prime) :
    Run1 m39 (TS k c bs) (TS (k + 1) (c + 1) bs) := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  exact comp_step b c _ hnp

/-- A prime number `b + 2`, with `w + 1` cells in the gap block: the new list is `ext w bs`. If its last
entry is `1` the next number is tested; if it is `2` or more the machine halts. -/
theorem prime_step (b w : ℕ) (bs : List ℕ) (hp : (b + 2).Prime) :
    ((ext w bs).getLast? = some 1 → Run1 m39 (TS (b + 1) (w + 1) bs) (TS (b + 2) 0 (ext w bs))) ∧
    ((∃ v, (ext w bs).getLast? = some (v + 2)) → HaltFrom (TS (b + 1) (w + 1) bs)) := by
  have hstart : Run1 m39 (TS (b + 1) (w + 1) bs)
      (CC ((BW [] ((rep 1 (b + 1 + 1 + 1) B0).cons 0)).cons 0) 1 w (BW bs B0)) := by
    unfold TS
    rw [TC_entry]
    exact Run.trans_run1 (core.test_prime b hp B0 _) (Run1.trans_run (prime_exit b w _) (Run.refl _))
  obtain ⟨h1, h2⟩ := update bs w [] (rep 1 (b + 1 + 1 + 1) B0)
  constructor
  · intro h
    refine Run1.trans_run hstart (Run.trans (h1 h) (Run.eq ?_))
    unfold TS TC
    rw [List.reverse_nil, List.nil_append, rep_succ 1 (b + 1 + 1) B0, mkL_cons, rep_zero]
  · intro h
    obtain ⟨c, hc, hs, hh⟩ := h2 h
    exact ⟨c, Run.trans hstart.run hc, hs, hh⟩

end ConjectureMachines.Gilbreath
