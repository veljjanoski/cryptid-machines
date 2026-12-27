/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import FeitThompson.PairTest
import FeitThompson.Test

/-!
# The order of the tests

The machine works in two phases.

* `y` phase (`ycfg b`): the candidate block has `b + 2` cells and is tested by the core. A composite
  candidate grows by one cell. A prime candidate `y` starts the `x` phase.
* `x` phase (`IsX b t`): the block `L` has `b + 2` cells and the block `Rt` has `t + 1`; their sum is `y`.
  `L` is tested by the core. If it is composite, or prime and the pair test of `(L, y)` does not halt, a
  cell goes from `Rt` to `L`; when `Rt` is used up the `y` phase goes on with `y + 1`.

`Loop` collects what the glue around the core, the pair test and the cleanup must do. From it this file
proves: with a hit the machine reaches its halting cell; without one it runs for ever.
-/
namespace ConjectureMachines.FeitThompson

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The cells right of the candidate block: a zero, the post, a zero, the cell. -/
def tailR : ListBlank (Fin 2) := (BW [0, 0] B0).cons 0

/-- `y` phase: `D` on the last cell of the candidate block (`b + 2` cells). -/
def ycfg (b : ℕ) : Cfg ND 2 := ⟨qD, ⟨1, rep 1 (b + 1) B0, tailR⟩⟩

/-- `x` phase: the test of `L` (`b + 2` cells) from one of its two entries; `Rt` has `t + 1` cells. -/
def IsX (b t : ℕ) (c : Cfg ND 2) : Prop := IsT b (rep 1 (t + 1) B0) (BW [0, 0] B0) c

/-- The end of a pair test without a hit (see `pair_miss`). -/
def missCfg (k r i s m : ℕ) : Cfg ND 2 :=
  ⟨qq1, Tape.mk' (((rep 1 (s + 1) ((rep 1 i (rep 0 (m + 1) (patL k r B0))).cons 0)).cons 0).cons 1)
    (rep 1 k B0)⟩

/-- What the loop around the core, the pair test and the cleanup do. -/
structure Loop : Prop where
  ystep : ∀ b, ¬ (b + 2).Prime → Run1 m97 (ycfg b) (ycfg (b + 1))
  ysplit : ∀ t, (t + 4).Prime → ∃ c, IsX 1 t c ∧ Run1 m97 (ycfg (t + 2)) c
  xcomp : ∀ b t c, IsX b (t + 1) c → ¬ (b + 2).Prime → ∃ c', IsX (b + 1) t c' ∧ Run1 m97 c c'
  xlast : ∀ b c, IsX b 0 c → ¬ (b + 2).Prime → Run1 m97 c (ycfg (b + 2))
  xprime : ∀ k r c, IsX (k + 1) (r + 1) c → (k + 3).Prime → Run1 m97 c (pairCfg k r B0)
  clean : ∀ k r i s m, 2 ≤ m → ∃ c, IsX (k + 2) r c ∧ Run m97 (missCfg k r i s m) c

/-- The pair `(x, y)` is a hit. -/
def HitAt (x y : ℕ) : Prop := x.Prime ∧ y.Prime ∧ 3 ≤ x ∧ x < y ∧ gsum y x ∣ gsum x y

theorem hit_iff : Hit ↔ ∃ y x, HitAt x y := by
  constructor
  · rintro ⟨x, y, h3, hxy, hx, hy, hd⟩
    exact ⟨y, x, hx, hy, h3, hxy, hd⟩
  · rintro ⟨y, x, hx, hy, h3, hxy, hd⟩
    exact ⟨x, y, h3, hxy, hx, hy, hd⟩

theorem not_prime_pred {y : ℕ} (hy : y.Prime) (h5 : 5 ≤ y) : ¬ (y - 1).Prime := by
  intro hp
  rcases hy.eq_two_or_odd with h2 | hodd
  · omega
  · have he : (y - 1) % 2 = 0 := by omega
    rcases hp.eq_two_or_odd with h2 | hodd2
    · omega
    · omega

variable (lp : Loop)
include lp

/-- The `x` phase of the prime `y` reaches the test of `j + 3`, if no smaller `x` gives a hit. -/
theorem xreach (y : ℕ) (hy : y.Prime) : ∀ j u, j + u + 4 = y →
    (∀ x, x < j + 3 → ¬ HitAt x y) → ∃ c, IsX (j + 1) u c ∧ Run1 m97 (ycfg (y - 2)) c := by
  intro j
  induction j with
  | zero =>
    intro u hu _
    obtain ⟨c, hc, h⟩ := lp.ysplit u (by rw [show u + 4 = y by omega]; exact hy)
    rw [show u + 2 = y - 2 by omega] at h
    exact ⟨c, hc, h⟩
  | succ j ih =>
    intro u hu hno
    obtain ⟨c1, hc1, h1⟩ := ih (u + 1) (by omega) (fun x hx => hno x (by omega))
    by_cases hp : (j + 3).Prime
    · have hmiss : ¬ gsum (j + u + 5) (j + 3) ∣ gsum (j + 3) (j + u + 5) := by
        intro hd
        refine hno (j + 3) (by omega) ⟨hp, hy, by omega, by omega, ?_⟩
        rw [show y = j + u + 5 by omega]
        exact hd
      obtain ⟨i, s, m, hm, hrun⟩ := pair_miss j u B0 hmiss
      obtain ⟨c2, hc2, h2⟩ := lp.clean j u i s m hm
      exact ⟨c2, hc2, Run1.trans_run h1 (Run.trans (lp.xprime j u c1 hc1 hp).run (Run.trans hrun h2))⟩
    · obtain ⟨c2, hc2, h2⟩ := lp.xcomp (j + 1) u c1 hc1 hp
      exact ⟨c2, hc2, Run1.trans_run h1 h2.run⟩

/-- The `x` phase of a prime `y` without a hit: the `y` phase goes on with `y + 1`. -/
theorem xdone (y : ℕ) (hy : y.Prime) (h5 : 5 ≤ y) (hno : ∀ x, ¬ HitAt x y) :
    Run1 m97 (ycfg (y - 2)) (ycfg (y - 1)) := by
  obtain ⟨c1, hc1, h1⟩ := xreach lp y hy (y - 4) 0 (by omega) (fun x _ => hno x)
  have h2 := lp.xlast (y - 4 + 1) c1 hc1 (by
    rw [show y - 4 + 1 + 2 = y - 1 by omega]
    exact not_prime_pred hy h5)
  rw [show y - 4 + 1 + 2 = y - 1 by omega] at h2
  exact Run1.trans_run h1 h2.run

/-- A hit `(x, y)` with no hit `(x', y)` for `x' < x`: the machine reaches its halting cell. -/
theorem xhit (x y : ℕ) (h : HitAt x y) (hno : ∀ x', x' < x → ¬ HitAt x' y) :
    ∃ c, Run m97 (ycfg (y - 2)) c ∧ c.state = qP ∧ c.tape.head = 1 := by
  obtain ⟨hx, hy, h3, hxy, hd⟩ := h
  have hne : y ≠ x + 1 := by
    rintro rfl
    rcases hx.eq_two_or_odd with h2 | hodd
    · omega
    · rcases hy.eq_two_or_odd with h2 | hodd2
      · omega
      · omega
  obtain ⟨j, rfl⟩ : ∃ j, x = j + 3 := ⟨x - 3, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, y = j + u + 5 := ⟨y - j - 5, by omega⟩
  obtain ⟨c1, hc1, h1⟩ := xreach lp (j + u + 5) hy j (u + 1) (by omega) hno
  obtain ⟨c, hc, hs, hh⟩ := pair_hit j u B0 hd
  exact ⟨c, Run.trans h1.run (Run.trans (lp.xprime j u c1 hc1 hx).run hc), hs, hh⟩

/-- As long as there is no hit the machine reaches the `y` phase of every number, and it takes at least
`c - 5` steps to reach that of `c`. -/
theorem yreach : ∀ c, 5 ≤ c → (∀ y x, y < c → ¬ HitAt x y) →
    ∃ s, c ≤ s + 5 ∧ nSteps m97 s (ycfg 3) = some (ycfg (c - 2)) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base =>
    intro _
    exact ⟨0, by omega, rfl⟩
  | succ c hc ih =>
    intro hno
    obtain ⟨s, hs, hr⟩ := ih (fun y x hy => hno y x (by omega))
    have hstep : Run1 m97 (ycfg (c - 2)) (ycfg (c + 1 - 2)) := by
      rw [show c + 1 - 2 = c - 1 by omega]
      by_cases hp : c.Prime
      · exact xdone lp c hp hc (fun x => hno c x (by omega))
      · have h := lp.ystep (c - 2) (by rw [show c - 2 + 2 = c by omega]; exact hp)
        rw [show c - 2 + 1 = c - 1 by omega] at h
        exact h
    obtain ⟨k2, hk2, hr2⟩ := hstep
    exact ⟨s + k2, by omega, nSteps_bind_eq hr hr2⟩

/-- With a hit, `m97` reaches its halting cell. -/
theorem halts97 (hq : ∃ y x, HitAt x y) :
    ∃ s c, nSteps m97 s (ycfg 3) = some c ∧ c.state = qP ∧ c.tape.head = 1 := by
  classical
  obtain ⟨y, hy, hymin⟩ : ∃ y, (∃ x, HitAt x y) ∧ ∀ y' < y, ¬ ∃ x, HitAt x y' :=
    ⟨Nat.find hq, Nat.find_spec hq, fun y' hy' => Nat.find_min hq hy'⟩
  obtain ⟨x, hx, hxmin⟩ : ∃ x, HitAt x y ∧ ∀ x' < x, ¬ HitAt x' y :=
    ⟨Nat.find hy, Nat.find_spec hy, fun x' hx' => Nat.find_min hy hx'⟩
  have h5 : 5 ≤ y := by
    obtain ⟨hxp, hyp, h3, hxy, -⟩ := hx
    by_contra hlt
    have h4 : y = 4 := by omega
    subst h4
    exact absurd hyp (by decide)
  obtain ⟨s, -, hr⟩ := yreach lp y h5 (fun y' x' hy' hh => hymin y' hy' ⟨x', hh⟩)
  obtain ⟨c, ⟨k2, hk2⟩, hs, hh⟩ := xhit lp x y hx hxmin
  exact ⟨s + k2, c, nSteps_bind_eq hr hk2, hs, hh⟩

/-- Without a hit, `m97` runs for ever. -/
theorem runs97 (hq : ¬ ∃ y x, HitAt x y) (n : ℕ) : ∃ s, n ≤ s ∧ ∃ c, nSteps m97 s (ycfg 3) = some c := by
  obtain ⟨s, hs, hr⟩ := yreach lp (n + 5) (by omega) (fun y x _ hh => hq ⟨y, x, hh⟩)
  exact ⟨s, by omega, _, hr⟩

end ConjectureMachines.FeitThompson
