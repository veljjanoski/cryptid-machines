/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.PassN

/-!
# One round

A round for `n = j + 2`: pass P (pile 1), the boundary term and pass N (pile 2), then the comparison: one cell
of pile 1 against two cells of pile 2. The machine halts exactly if both piles end together, that is if
`2 (P1 - 1) = P2 - 1`. Otherwise both piles are erased, every block of `n - 1` ones grows by one, `X` by four
in all, and the next round starts.
-/
namespace ConjectureMachines.LehmerTau

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The tape left of the `0` that stands left of the lone `1` of `Q2`, at the comparison, nearest first
(`n = m + 4`, the right part of `X` has `y + 2` cells). -/
def tailL (y m : ℕ) : ListBlank (Fin 2) :=
  rep 1 (m + 3) (rep 0 1 (rep 1 3 (rep 0 1 (rep 1 (m + 3) (rep 0 1 (rep 1 1 (rep 0 1 (rep 1 (m + 3) (rep 0 1
    (rep 1 6 (rep 0 1 (rep 1 (m + 3) (rep 0 1 (rep 1 4 (rep 0 1 (rep 1 (m + 5) (rep 0 1 (rep 1 1 (rep 0 2
    (rep 1 (y + 2) (rep 0 1 (rep 1 23 (rep 0 1 (rep 1 1 (rep 0 1 (rep 1 2 (rep 0 1 (rep 1 2 (rep 0 1
    (rep 1 1 (B0)))))))))))))))))))))))))))))))

/-- The comparison: `w6` on the last cell of pile 1 (`a + 1` cells), `g` zeros, pile 2 (`b` cells). -/
def cmpCfg (L0 : ListBlank (Fin 2)) (a g b : ℕ) : Cfg ND 2 :=
  ⟨qw6, Tape.mk' (rep 1 a L0) (rep 1 1 (rep 0 g (rep 1 b B0)))⟩

/-- `k` rounds of the comparison. -/
theorem cmp_iter (L0 : ListBlank (Fin 2)) : ∀ k a g b,
    Run m128 (cmpCfg L0 (a + k) (g + 2) (b + 2 * k + 1)) (cmpCfg L0 a (g + 2 + 3 * k) (b + 1)) := by
  intro k
  induction k with
  | zero =>
    intro a g b
    exact Run.eq (by simp)
  | succ k ih =>
    intro a g b
    have h1 := cmp_step (a + k) g (b + 2 * k) L0
    have h2 := ih a (g + 3) b
    refine Run.trans (Run.trans (Run.eq ?_) h1) (Run.trans (Run.eq ?_) (Run.trans h2 (Run.eq ?_)))
    all_goals (unfold cmpCfg; exact cfg_pp (by lb) (by lb))

/-- Pile 1 at the end of pass P. -/
def P1 (j : ℕ) : ℕ := 1 + 2520 * totP j

/-- Pile 2 at the end of pass N. -/
def P2 (y j : ℕ) : ℕ :=
  1 + 6 * (y + 4) * (j + 2) ^ 4 * divSum (j + 2) (j + 1) + 216 * (j + 2) ^ 4 * totN j

/-- **From the start of the round to the comparison** (its first round is done). -/
theorem to_cmp (y m a u : ℕ) (ha : P1 (m + 2) = a + 2) (hu : P2 y (m + 2) = u + 3) :
    Run1 m128 (startCfg y (m + 2)) (cmpCfg (rep 0 2 (rep 1 1 (rep 0 1 (tailL (y + 2) m)))) a 5 (u + 1)) := by
  refine Run1.trans_run (passP y (m + 2) (by omega)) ?_
  rw [show 1 + 2520 * totP (m + 2) = a + 2 from ha]
  refine Run.trans (endP y (m + 2) a (by omega)) ?_
  refine opR tz0_1 _ _ rfl ?_
  obtain ⟨r, hr⟩ : ∃ r, divSum (m + 3 + 1) (m + 3) = m + 3 + 1 + r :=
    ⟨divSum (m + 3 + 1) (m + 3) - (m + 3 + 1), by have := divSum_ge (m + 3 + 1) (m + 3) (dvd_refl _); omega⟩
  refine Run.trans (Run.trans (Run.eq (cfg_pp (by tbN) (by tbN))) (boundary y (m + 3) (a + 1) r hr)) ?_
  refine Run.trans (reset y (m + 2) (m + 3) (a + 1) _ (by omega) rfl) ?_
  refine Run.trans (passN (y + 2) (m + 2) (m + 3) a _ rfl (by omega)) ?_
  have e : 1 + 6 * (y + 4) * (m + 3 + 1) ^ 4 * (m + 3 + 1 + r) + 216 * (m + 3 + 1) ^ 4 * totN (m + 2) = u + 3 := by
    rw [← hu, ← hr]
    rfl
  rw [e]
  refine Run.trans (Run.trans (Run.eq (cfg_lp 0 (by tbN) (by tbN))) (pendN_g (y + 2) (m + 2) a u)) ?_
  unfold cmpCfg tailL
  exact Run.eq (cfg_pp (by lb) rfl)

theorem P1_ge (j : ℕ) : 2 ≤ P1 j := by
  have := totP_pos j
  unfold P1
  omega

theorem P2_odd (y j : ℕ) : ∃ C, P2 y j = 2 * C + 3 := by
  have h1 := divSum_ge (j + 2) (j + 1) (dvd_refl _)
  have h2 : 1 ≤ (y + 4) * (j + 2) ^ 4 * divSum (j + 2) (j + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) (by omega)
  refine ⟨3 * ((y + 4) * (j + 2) ^ 4 * divSum (j + 2) (j + 1)) + 108 * ((j + 2) ^ 4 * totN j) - 1, ?_⟩
  unfold P2
  have e1 : 6 * (y + 4) * (j + 2) ^ 4 * divSum (j + 2) (j + 1)
      = 6 * ((y + 4) * (j + 2) ^ 4 * divSum (j + 2) (j + 1)) := by ring
  have e2 : 216 * (j + 2) ^ 4 * totN j = 216 * ((j + 2) ^ 4 * totN j) := by ring
  rw [e1, e2]
  omega

/-- **The round halts** if both piles end together. -/
theorem round_halt (y m : ℕ) (h : 2 * (P1 (m + 2) - 1) = P2 y (m + 2) - 1) :
    ∃ c, Run m128 (startCfg y (m + 2)) c ∧ c.state = qx6 ∧ c.tape.head = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, P1 (m + 2) = a + 2 := ⟨P1 (m + 2) - 2, by have := P1_ge (m + 2); omega⟩
  obtain ⟨C, hC⟩ := P2_odd y (m + 2)
  have hCa : C = a := by omega
  subst hCa
  have h1 := (to_cmp y m C (2 * C) ha hC).run
  have h2 := cmp_iter (rep 0 2 (rep 1 1 (rep 0 1 (tailL (y + 2) m)))) C 0 3 0
  have h3 := cmp_halt (3 + 3 * C) (rep 0 1 (rep 1 1 (rep 0 1 (tailL (y + 2) m))))
  refine ⟨_, Run.trans h1 (Run.trans (Run.trans (Run.eq ?_) h2) (Run.trans (Run.eq ?_) h3)), rfl, ?_⟩
  · unfold cmpCfg
    exact cfg_pp (by lb) (by lb)
  · unfold cmpCfg
    exact cfg_pp (by lb) (by lb)
  · show (ListBlank.cons 0 (rep 0 0 _)).head = 0
    exact ListBlank.head_cons _ _

/-- **The next round** starts if the piles do not end together. -/
theorem round_next (y m : ℕ) (h : 2 * (P1 (m + 2) - 1) ≠ P2 y (m + 2) - 1) :
    Run1 m128 (startCfg y (m + 2)) (startCfg (y + 4) (m + 3)) := by
  obtain ⟨a, ha⟩ : ∃ a, P1 (m + 2) = a + 2 := ⟨P1 (m + 2) - 2, by have := P1_ge (m + 2); omega⟩
  obtain ⟨C, hC⟩ := P2_odd y (m + 2)
  have h1 := to_cmp y m a (2 * C) ha hC
  refine Run1.trans_run h1 ?_
  have ht := tailN (y + 2) m
  have hend : Run m128 ⟨qsc0, mkL (rep 0 1 (tailL (y + 2) m)) (rep 1 1 B0)⟩ (startCfg (y + 4) (m + 3)) := by
    refine Run.trans (Run.trans (Run.eq (cfg_lp 0 ?_ ?_)) ht) (Run.eq ?_)
    · unfold tailL
      lb
    · lb
    · unfold startCfg
      exact cfg_pp rfl (by tbN)
  rcases Nat.lt_or_ge C a with hlt | hge
  · -- pile 2 ends first
    obtain ⟨d, hd⟩ : ∃ d, a = d + 1 + C := ⟨a - 1 - C, by omega⟩
    have h2 := cmp_iter (rep 0 2 (rep 1 1 (rep 0 1 (tailL (y + 2) m)))) C (d + 1) 3 0
    have h3 := cmp_lt d (3 + 3 * C) (rep 0 1 (tailL (y + 2) m))
    refine Run.trans (Run.trans (Run.eq ?_) h2) (Run.trans (Run.trans (Run.eq ?_) h3) hend)
    · unfold cmpCfg
      exact cfg_pp (by lb) (by lb)
    · unfold cmpCfg
      exact cfg_pp (by lb) (by lb)
  · -- pile 1 ends first
    have hne : C ≠ a := by
      intro hCa
      apply h
      omega
    obtain ⟨d, hd⟩ : ∃ d, C = a + d + 1 := ⟨C - a - 1, by omega⟩
    have h2 := cmp_iter (rep 0 2 (rep 1 1 (rep 0 1 (tailL (y + 2) m)))) a 0 3 (2 * d + 2)
    have h3 := cmp_gt (3 + 3 * a) (2 * d) (rep 0 1 (tailL (y + 2) m))
    refine Run.trans (Run.trans (Run.eq ?_) h2) (Run.trans (Run.trans (Run.eq ?_) h3) hend)
    · unfold cmpCfg
      exact cfg_pp (by lb) (by lb)
    · unfold cmpCfg
      exact cfg_pp (by lb) (by lb)

end ConjectureMachines.LehmerTau
