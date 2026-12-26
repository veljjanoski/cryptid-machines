/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import HardyLittlewood2.Check

/-!
# The test of a number

The machine tests the number `k + 1` with the 12-state primality core (`TestCfg k c tops bots`).

* composite: `M` and `C` get one more cell each, and the next number is tested (`comp_step`);
* prime: `M` gets one more cell, the block `1 0 1^c` of the new gap is cut off, and the check starts:
  the first trip writes the first cell of the counter, the bottom cursor leaves the block `101`, and
  the rounds of `Check.lean` follow (`prime_check`).
-/
namespace ConjectureMachines.HardyLittlewood2

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- A test, with any right part `X` behind `C`. -/
def TC (k c : ℕ) (X : ListBlank (Fin 2)) : Cfg 50 2 := ⟨qD, ⟨1, rep 1 k B0, (rep 1 c X).cons 0⟩⟩

theorem TestCfg_eq (k c : ℕ) (tops bots : List ℕ) :
    TestCfg k c tops bots = TC k c (((RW tops (MB 0 (RW bots B0))).cons 0).cons 0) := rfl

/-- A test is a test entry of the core. -/
theorem TC_entry (b c : ℕ) (X : ListBlank (Fin 2)) : TC (b + 1) c X = core.roundCfg 0 b 0 B0 (rep 1 c X) := by
  rw [Core.roundCfg_entry, B0_cons_zero, B0_cons_zero]
  rfl

/-- After a composite: `K` fills the hole, `LL` runs to the left end and adds a cell, `RR` runs to the
right end and fills the separator, `E1` opens the new separator one cell to the left. -/
theorem comp_exit (j s : ℕ) (R : ListBlank (Fin 2)) :
    Run1 m50 (core.exitCfg (j + 1) s B0 R) ⟨qD, ⟨1, rep 1 (j + s + 2) B0, (R.cons 1).cons 0⟩⟩ := by
  unfold Core.exitCfg
  rw [B0_cons_zero]
  refine Run1.of_step (sK_0 _ _) ?_
  rw [rep_succ 1 j B0, mkL_cons]
  refine Run.step (sV_1 _ _) ?_
  show Run m50 ⟨qLL, mkL (rep 1 j B0) (rep 1 (s + 1 + 1 + 1) (R.cons 0))⟩ _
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

/-- A composite number: the next number is tested, with one more cell in `C`. -/
theorem comp_step (b c : ℕ) (X : ListBlank (Fin 2)) (hnp : ¬ (b + 2).Prime) :
    Run1 m50 (TC (b + 1) c X) (TC (b + 2) (c + 1) X) := by
  obtain ⟨j, s, hjs, hrun⟩ := core.test_composite b hnp B0 (rep 1 c X)
  rw [TC_entry]
  refine Run.trans_run1 hrun (Run1.trans_run (comp_exit j s _) (Run.eq ?_))
  have e : j + s + 2 = b + 2 := by omega
  rw [e]
  rfl

/-- After a prime: `K`, `V`, `D`, `E`, `W` add five cells on the left, `PR` runs to the right end,
`p1` to `p4` cut three cells off, and the walker of kind `s` starts on the first cell of the new block. -/
theorem prime_exit (b : ℕ) (R : ListBlank (Fin 2)) :
    Run1 m50 (core.exitCfg 0 (b + 1) B0 R) ⟨qH3s, Tape.mk' (XM (b + 2)) ((R.cons 0).cons 1)⟩ := by
  unfold Core.exitCfg XM
  rw [rep_zero 1 (B0.cons 0), B0_cons_zero]
  refine Run1.of_step (sK_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (sV_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (sD_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (sE_0 _ _) ?_
  rw [mkL_B0]
  refine Run.step (sW_0 _ _) ?_
  show Run m50 ⟨qPR, Tape.mk' (B0.cons 1) (rep 1 (b + 1 + 1 + 1 + 1 + 1 + 1) (R.cons 0))⟩ _
  refine Run.sweep (PR_ones (b + 1 + 1 + 1 + 1 + 1 + 1) _ _) ?_
  rw [mk'_cons]
  refine Run.step (sPR_0 _ _) ?_
  rw [← rep_succ' 1 (b + 1 + 1 + 1 + 1 + 1 + 1) B0, rep_succ 1 (b + 1 + 1 + 1 + 1 + 1 + 1) B0, mkL_cons]
  refine Run.step (sp1_1 _ _) ?_
  rw [rep_succ 1 (b + 1 + 1 + 1 + 1 + 1) B0, mkL_cons]
  refine Run.step (sp2_1 _ _) ?_
  rw [rep_succ 1 (b + 1 + 1 + 1 + 1) B0, mkL_cons]
  refine Run.step (sp3_1 _ _) ?_
  rw [rep_succ 1 (b + 1 + 1 + 1) B0, mkL_cons]
  refine Run.step (sp4_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH1s_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sH2s_0 _ _) ?_
  exact Run.refl _

/-- The cursor of the block `101` makes its first move, a crossing, from `Tf` (the first trip came back
through `AQ`): the same as `bot_x`. -/
theorem first_x (LT : ListBlank (Fin 2)) (g : ℕ) (midr : List ℕ) (a g2 : ℕ) (rt : List ℕ) (e : ℕ) :
    Run m50 ⟨qTf, ⟨0, rep 1 (a + 1) (LW midr (MBL g LT)),
        rep 1 1 (((RW ((g2 + 2) :: rt) (ER (e + 1))).cons 0).cons 0)⟩⟩
      (TopCfg LT 1 (g + 1) (midr.reverse ++ [a + 2]) g2 rt (e + 1 + 1)) := by
  unfold TopCfg
  show Run m50 ⟨qTf, ⟨0, rep 1 (a + 1) (LW midr (MBL g LT)),
    (((rep 1 (g2 + 1 + 2) (((RW rt (ER (e + 1))).cons 0).cons 0)).cons 0).cons 0).cons 1⟩⟩ _
  refine Run.trans (Tf_x (a + 1) (g2 + 1) _ _) ?_
  refine Run.trans (H1a_block (g2 + 1) _ _) ?_
  show Run m50 ⟨qH3a, Tape.mk' (MBL g2 (LW ((a + 2) :: midr) (MBL g LT))) _⟩ _
  refine Run.trans (walkA rt _ _) ?_
  refine Run.trans (addEnd e _) ?_
  refine Run.trans (AR_back (e + 1) _ _) ?_
  refine Run.trans (searchAR rt.reverse _ _) ?_
  refine Run.trans (AR_mark g2 _ _ (LW_head _ _ (MBL_head _ _))) ?_
  refine Run.trans (searchAQ ((a + 2) :: midr) _ _) ?_
  refine Run.trans (AQ_top0 g LT _) (Run.eq ?_)
  rw [List.reverse_reverse, List.reverse_cons, ER_succ']

/-- The first trip of a check and the first move of the bottom cursor. -/
theorem first_trip (m c' : ℕ) (tops : List ℕ) (g2 : ℕ) (rt : List ℕ) (hrt : ∀ x ∈ (g2 + 2) :: rt, 1 ≤ x) :
    Run m50 ⟨qH3s, Tape.mk' (XM m) (MB c' (RW tops (MB 0 (RW ((g2 + 2) :: rt) B0))))⟩
      (TopCfg (XM m) 1 (c' + 1) (tops ++ [2]) g2 rt 2) := by
  rw [← ER_zero]
  refine Run.trans (passS_mark c' _ _) ?_
  refine Run.trans (walkA tops _ _) ?_
  refine Run.trans (passA_mark 0 _ _) ?_
  refine Run.trans (walkS ((g2 + 2) :: rt) hrt _ _) ?_
  refine Run.trans (firstEnd _) ?_
  refine Run.trans (AQ_back 0 _ _) ?_
  refine Run.trans (searchAQ ((g2 + 2) :: rt).reverse _ _) ?_
  refine Run.trans (AQ_top0 0 _ _) ?_
  rw [List.reverse_reverse]
  have h := first_x (XM m) c' tops.reverse 0 g2 rt 0
  rw [List.reverse_reverse] at h
  exact h

/-- A prime number `b + 2`, with the new gap `c' + 2`: the check. If `hb` holds the machine halts; if
not, the next number is tested and both lists of blocks have the new gap. -/
theorem prime_check (b c' : ℕ) (tops : List ℕ) (g2 : ℕ) (rt : List ℕ) (hp : (b + 2).Prime)
    (hlen : tops.length = rt.length) (htops : ∀ g ∈ tops, 2 ≤ g) (hrt : ∀ g ∈ rt, 2 ≤ g) :
    (hb (c' + 2) tops ((g2 + 2) :: rt) → HaltFrom (TestCfg (b + 1) (c' + 1) tops ((g2 + 2) :: rt))) ∧
    (¬ hb (c' + 2) tops ((g2 + 2) :: rt) → ∃ gn, gn + (g2 + 2) + rt.sum = c' + 2 + tops.sum + 2 ∧
      Run1 m50 (TestCfg (b + 1) (c' + 1) tops ((g2 + 2) :: rt))
        (TestCfg (b + 2) 0 ((c' + 2) :: tops) ((g2 + 2) :: rt ++ [gn]))) := by
  have hrt1 : ∀ x ∈ (g2 + 2) :: rt, 1 ≤ x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := hrt x hx; omega
  -- from the test to the first turn of the top cursor
  have hstart : Run1 m50 (TestCfg (b + 1) (c' + 1) tops ((g2 + 2) :: rt))
      (TopCfg (XM (b + 2)) 1 (c' + 1) (tops ++ [2]) g2 rt 2) := by
    rw [TestCfg_eq, TC_entry]
    refine Run.trans_run1 (core.test_prime b hp B0 _) (Run1.trans_run (prime_exit b _) ?_)
    exact first_trip (b + 2) c' tops g2 rt hrt1
  have hR := rounds (b + 2) rt tops [] [] 0 c' g2 0 hlen htops (by intro g hg; cases hg) hrt
  simp only [Nat.zero_add, List.reverse_nil, List.nil_append, LW_nil] at hR
  constructor
  · intro h
    obtain ⟨c, hc, h1, h2⟩ := hR.1 h
    exact ⟨c, Run.trans hstart.run hc, h1, h2⟩
  · intro h
    obtain ⟨gn, hsum, hrun⟩ := hR.2 h
    exact ⟨gn, hsum, Run1.trans_run hstart hrun⟩

end ConjectureMachines.HardyLittlewood2
