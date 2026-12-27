/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.Cycle
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Frames: the list of the divisors

A *frame* of `N` is a block of `N + 1` cells, all ones but a hole on cell `a`, where `a + 1` divides `N`
(`Core12`'s exit). After the work for the divisor `a + 1` is done, the hole is filled and `gl` (or `gl1`) on
cell `a - 1` starts the search for the next lower divisor. `div_loop` adds up the work over all divisors.
-/
namespace ConjectureMachines.LehmerTau

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The frame with its hole on cell `a` and `s + 1` ones right of it; `K` reads the hole. -/
def exitK (a s : ℕ) (Lc R : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qK, ⟨0, rep 1 a (Lc.cons 0), rep 1 (s + 1) (R.cons 0)⟩⟩

theorem exitK_eq (a s : ℕ) (Lc R : ListBlank (Fin 2)) : exitK a s Lc R = core.exitCfg a s Lc R := rfl

/-- The next divisor. `q` (`gl` or `gl1`) stands on cell `a` of a full frame of `a + s + 2` (cells `0 .. a + s + 2`);
it reaches `K` on the hole of the largest divisor that is at most `a + 1`. -/
theorem next_div (q : Fin ND) (hq : m128.transition q 1 = some (0, Dir.right, qK)) (a s : ℕ)
    (Lc R : ListBlank (Fin 2)) :
    ∃ j, j ≤ a ∧ (j + 1) ∣ (a + s + 2) ∧ (∀ i, j < i → i ≤ a → ¬ (i + 1) ∣ (a + s + 2)) ∧
      Run m128 ⟨q, mkL (rep 1 (a + 1) (Lc.cons 0)) (rep 1 (s + 2) (R.cons 0))⟩ (exitK j (a + s + 1 - j) Lc R) := by
  obtain ⟨j, hj, hjd, hmax, hrun⟩ := core.rounds a a 0 s Lc R (Nat.add_zero a)
  refine ⟨j, hj, hjd, hmax, ?_⟩
  rw [exitK_eq]
  refine Run.trans ?_ hrun
  have e1 : (⟨q, mkL (rep 1 (a + 1) (Lc.cons 0)) (rep 1 (s + 2) (R.cons 0))⟩ : Cfg ND 2)
      = ⟨q, ⟨1, rep 1 a (Lc.cons 0), rep 1 (s + 2) (R.cons 0)⟩⟩ := by
    rw [rep_succ, mkL_cons]
  rw [e1]
  refine Run.step (stepR hq _ _) ?_
  rw [rep_succ 1 (s + 1), mk'_cons]
  refine Run.step (sK_1 _ _) ?_
  rw [rep_succ 1 s, mk'_cons]
  exact Run.eq rfl

/-- The sum of the divisors `i + 1` of `N` with `i ≤ a`. -/
def divSum (N : ℕ) : ℕ → ℕ
  | 0 => if 1 ∣ N then 1 else 0
  | a + 1 => (if (a + 2) ∣ N then a + 2 else 0) + divSum N a

theorem divSum_zero (N : ℕ) : divSum N 0 = 1 := by simp [divSum]

theorem divSum_skip (N : ℕ) (j : ℕ) : ∀ a, j ≤ a → (∀ i, j < i → i ≤ a → ¬ (i + 1) ∣ N) →
    divSum N a = divSum N j := by
  intro a
  induction a with
  | zero =>
    intro h _
    have : j = 0 := by omega
    rw [this]
  | succ a ih =>
    intro h hno
    rcases Nat.eq_or_lt_of_le h with h1 | h1
    · rw [h1]
    · have hna : ¬ (a + 2) ∣ N := hno (a + 1) h1 le_rfl
      rw [divSum, if_neg hna, Nat.zero_add]
      exact ih (by omega) fun i h2 h3 => hno i h2 (by omega)

theorem divSum_eq_sum (N : ℕ) : ∀ a, divSum N a = ∑ i ∈ Finset.range (a + 1), if (i + 1) ∣ N then i + 1 else 0 := by
  intro a
  induction a with
  | zero => simp [divSum]
  | succ a ih =>
    rw [divSum, ih, Finset.sum_range_succ _ (a + 1)]
    ring

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
/-- The whole list: the sum of the divisors. -/
theorem divSum_sigma (N : ℕ) (hN : 1 ≤ N) : divSum N (N - 1) = σ 1 N := by
  rw [divSum_eq_sum, sigma_one_apply, Nat.sub_add_cancel hN]
  rw [← Finset.sum_filter]
  have h : (Finset.range N).filter (fun i => (i + 1) ∣ N) = (Nat.divisors N).image (fun d => d - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h2⟩
      exact ⟨i + 1, ⟨h2, by omega⟩, rfl⟩
    · rintro ⟨d, ⟨h1, h2⟩, rfl⟩
      have hd : 1 ≤ d := Nat.pos_of_dvd_of_pos h1 (by omega)
      have hle : d ≤ N := Nat.le_of_dvd (by omega) h1
      exact ⟨by omega, by rwa [Nat.sub_add_cancel hd]⟩
  rw [h, Finset.sum_image]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    omega
  · intro x hx y hy hxy
    have hx1 : 1 ≤ x := Nat.pos_of_mem_divisors hx
    have hy1 : 1 ≤ y := Nat.pos_of_mem_divisors hy
    simp only at hxy
    omega

/-- **The loop over the divisors.** `E a t` is the machine at the exit `a + 1` with pile `t`, `G a t` the machine
after the work for that exit (hole filled, ready for the next divisor). If the work of an exit adds
`w * (a + 1)` cells, and from `G` with `a ≥ 1` the machine goes to the next lower divisor, then from the exit
`a + 1` the machine reaches `G 0` with `w * divSum N a` more cells. -/
theorem div_loop {M : Machine ND 2} (N w : ℕ) (E G : ℕ → ℕ → Cfg ND 2)
    (hwork : ∀ a t, (a + 1) ∣ N → 1 ≤ t → Run M (E a t) (G a (t + w * (a + 1))))
    (hnext : ∀ a t, (a + 2) ∣ N → ∃ j, j ≤ a ∧ (j + 1) ∣ N ∧ (∀ i, j < i → i ≤ a → ¬ (i + 1) ∣ N) ∧
      Run M (G (a + 1) t) (E j t)) :
    ∀ a t, (a + 1) ∣ N → 1 ≤ t → Run M (E a t) (G 0 (t + w * divSum N a)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro t hd ht
    refine Run.trans (hwork a t hd ht) ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [divSum_zero]
      exact Run.refl _
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨j, hj, hjd, hmax, hrun⟩ := hnext a' (t + w * (a' + 1 + 1)) hd
      refine Run.trans hrun ?_
      have h := ih j (by omega) (t + w * (a' + 1 + 1)) hjd (by omega)
      have e : t + w * divSum N (a' + 1) = t + w * (a' + 1 + 1) + w * divSum N j := by
        rw [divSum, if_pos (show a' + 2 ∣ N from hd), divSum_skip N j a' hj hmax]
        ring
      rw [e]
      exact h

theorem divSum_ge (N : ℕ) : ∀ a, (a + 1) ∣ N → a + 1 ≤ divSum N a := by
  intro a h
  cases a with
  | zero => rw [divSum_zero]
  | succ a => rw [divSum, if_pos (show a + 2 ∣ N from h)]; omega

/-- **The list of a frame.** The frame of `N` lies between `Lc` and `R t` (`t` the pile). If the work of the
exit `a + 1` takes the machine from `K` on the hole to `q` left of the filled hole with `w * (a + 1)` more
cells, then from `q` after the exit `a + 1` the machine goes through all lower divisors and ends with `q` on
the cell left of the full frame; the pile has grown by `w` times the sum of the lower divisors. -/
theorem frame_loop (q : Fin ND) (hq : m128.transition q 1 = some (0, Dir.right, qK)) (N w : ℕ)
    (Lc : ListBlank (Fin 2)) (R : ℕ → ListBlank (Fin 2))
    (hwork : ∀ a s t, a + s + 1 = N → (a + 1) ∣ N → 1 ≤ t →
      Run m128 (exitK a s Lc (R t))
        ⟨q, mkL (rep 1 a (Lc.cons 0)) (rep 1 (s + 2) ((R (t + w * (a + 1))).cons 0))⟩) :
    ∀ a s t r, a + s + 1 = N → (a + 1) ∣ N → 1 ≤ t → divSum N a = a + 1 + r →
      Run m128 ⟨q, mkL (rep 1 a (Lc.cons 0)) (rep 1 (s + 2) ((R t).cons 0))⟩
        ⟨q, mkL (Lc.cons 0) (rep 1 (N + 1) ((R (t + w * r)).cons 0))⟩ := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro s t r hN hd ht hr
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [divSum_zero] at hr
      have hr0 : r = 0 := by omega
      have hs : s + 2 = N + 1 := by omega
      subst hr0
      rw [hs]
      exact Run.refl _
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨j, hj, hjd, hmax, hrun⟩ := next_div q hq a' s Lc (R t)
      have hN' : a' + s + 2 = N := by omega
      rw [hN'] at hjd hmax
      refine Run.trans hrun ?_
      refine Run.trans (hwork j (a' + s + 1 - j) t (by omega) hjd ht) ?_
      have hge := divSum_ge N j hjd
      have hsk := divSum_skip N j a' hj hmax
      have hr' : divSum N j = j + 1 + (r - (j + 1)) := by
        rw [divSum, if_pos (show a' + 2 ∣ N from hd)] at hr
        omega
      have hrr : r = (j + 1) + (r - (j + 1)) := by
        rw [divSum, if_pos (show a' + 2 ∣ N from hd)] at hr
        omega
      have h := ih j (by omega) (a' + s + 1 - j) (t + w * (j + 1)) (r - (j + 1)) (by omega) hjd (by omega) hr'
      have e : t + w * r = t + w * (j + 1) + w * (r - (j + 1)) := by
        conv_lhs => rw [hrr]
        rw [Nat.mul_add, Nat.add_assoc]
      rw [e]
      exact h

end ConjectureMachines.LehmerTau
