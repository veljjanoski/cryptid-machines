/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Wieferich.Grow

namespace ConjectureMachines.Wieferich

open Turing (Dir)
open StateTransition

/-! ## The odometer bits -/

/-- The `k` bits of `n`, most significant first (the last bit sits next to `K0`). -/
def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => bits k (n / 2) ++ [decide (n % 2 = 1)]

theorem bits_zero (k : ℕ) : bits k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bits, ih, List.replicate_succ']

theorem bits_top (k : ℕ) : bits k (2 ^ k - 1) = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have := Nat.one_le_two_pow (n := k)
      omega
    have h2 : (2 ^ (k + 1) - 1) % 2 = 1 := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      have := Nat.one_le_two_pow (n := k)
      omega
    simp [bits, h1, h2, ih, List.replicate_succ']

/-- The increment of the odometer. -/
theorem bits_succ (k n : ℕ) (h : n + 1 < 2 ^ k) :
    ∃ pre j, bits k n = pre ++ false :: List.replicate j true ∧
      bits k (n + 1) = pre ++ true :: List.replicate j false := by
  induction k generalizing n with
  | zero => simp at h
  | succ k ih =>
    by_cases hp : n % 2 = 0
    · refine ⟨bits k (n / 2), 0, ?_, ?_⟩
      · simp [bits, hp]
      · have h1 : (n + 1) / 2 = n / 2 := by omega
        have h2 : (n + 1) % 2 = 1 := by omega
        simp [bits, h1, h2]
    · have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
      have h2 : (n + 1) % 2 = 0 := by omega
      have h3 : n / 2 + 1 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      obtain ⟨pre, j, e1, e2⟩ := ih (n / 2) h3
      refine ⟨pre, j + 1, ?_, ?_⟩
      · have hp1 : n % 2 = 1 := by omega
        simp [bits, e1, hp1, List.replicate_succ']
      · simp [bits, h1, h2, e2, List.replicate_succ']

/-! ## The counter -/

/-- The counter step on a tuple `(a, b, c, d)`. -/
def cstepT (x : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := cstep x.1 x.2.1 x.2.2.1 x.2.2.2

/-- The counter after `n` ticks of a round with `k` bits (`m = k + 1`). -/
def cc (k n : ℕ) : ℕ × ℕ × ℕ × ℕ := cstepT^[n] (0, k, 0, k)

/-- The counter is `(L, H)` with `L + m H = n mod m²`. -/
def Inv (k n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) : Prop :=
  x.1 ≤ k ∧ x.2.2.1 ≤ k ∧ x.2.1 = k - x.1 ∧ x.2.2.2 = k - x.2.2.1 ∧
    x.1 + (k + 1) * x.2.2.1 = n % ((k + 1) * (k + 1))

theorem mod_succ_lt (n M : ℕ) (h : n % M + 1 < M) : (n + 1) % M = n % M + 1 := by
  have h1 : 1 < M := lt_of_le_of_lt (Nat.le_add_left 1 _) h
  rw [Nat.add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h]

theorem mod_succ_eq (n M : ℕ) (h : n % M + 1 = M) : (n + 1) % M = 0 := by
  by_cases h1 : 1 < M
  · rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
    rw [h]; exact Nat.mod_self M
  · have : M = 0 ∨ M = 1 := by omega
    rcases this with rfl | rfl
    · simp at h
    · exact Nat.mod_one _

theorem Inv_zero (k : ℕ) : Inv k 0 (0, k, 0, k) := by
  simp [Inv]

theorem Inv_step (k n : ℕ) (x : ℕ × ℕ × ℕ × ℕ) (h : Inv k n x) : Inv k (n + 1) (cstepT x) := by
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨ha, hc, hb, hd, hn⟩ := h
  simp only at ha hc hb hd hn
  have hM : (k + 1) * c ≤ (k + 1) * k := Nat.mul_le_mul_left _ hc
  have hMM : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by rw [Nat.mul_add, Nat.mul_one]
  cases b with
  | succ b =>
    have hlt : n % ((k + 1) * (k + 1)) + 1 < (k + 1) * (k + 1) := by omega
    simp only [cstepT, cstep, Inv]
    refine ⟨by omega, hc, by omega, hd, ?_⟩
    rw [mod_succ_lt n _ hlt]; omega
  | zero =>
    have hak : a = k := by omega
    subst hak
    cases d with
    | succ d =>
      have hlt : n % ((a + 1) * (a + 1)) + 1 < (a + 1) * (a + 1) := by
        have h1 : (a + 1) * (c + 1) ≤ (a + 1) * a := Nat.mul_le_mul_left _ (by omega)
        have e1 : (a + 1) * (c + 1) = (a + 1) * c + (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have e2 : (a + 1) * (a + 1) = (a + 1) * a + (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      simp only [cstepT, cstep, Inv]
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [mod_succ_lt n _ hlt, Nat.mul_add]; omega
    | zero =>
      have hck : c = a := by omega
      subst hck
      have heq : n % ((c + 1) * (c + 1)) + 1 = (c + 1) * (c + 1) := by omega
      simp only [cstepT, cstep, Inv]
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rw [mod_succ_eq n _ heq]; omega

theorem Inv_cc (k n : ℕ) : Inv k n (cc k n) := by
  induction n with
  | zero => exact Inv_zero k
  | succ n ih =>
    have : cc k (n + 1) = cstepT (cc k n) := Function.iterate_succ_apply' _ _ _
    rw [this]; exact Inv_step k n _ ih

/-! ## One round -/

/-- `RS` with the counter given as a tuple. -/
def RSc (bs : List Bool) (x : ℕ × ℕ × ℕ × ℕ) (T : ListBlank (Fin 2)) : Cfg 68 2 :=
  RS bs x.1 x.2.1 x.2.2.1 x.2.2.2 T

/-- All the ticks of a round. -/
theorem iter (k : ℕ) (T : ListBlank (Fin 2)) :
    ∀ n, n + 1 ≤ 2 ^ k →
      Run m68 (RSc (bits k 0) (0, k, 0, k) T) (RSc (bits k n) (cc k n) T) := by
  intro n
  induction n with
  | zero => intro _; exact Run.refl _
  | succ n ih =>
    intro hn
    obtain ⟨pre, j, e1, e2⟩ := bits_succ k n (by omega)
    have h1 := ih (by omega)
    have h2 := tick pre j (cc k n).1 (cc k n).2.1 (cc k n).2.2.1 (cc k n).2.2.2 T
    have hc : cc k (n + 1) = cstepT (cc k n) := Function.iterate_succ_apply' _ _ _
    refine h1.trans ?_
    rw [e1, e2, hc]
    exact h2

/-- The overflow: the carry runs through all bits. -/
theorem toOvf (k a b c d : ℕ) (T : ListBlank (Fin 2)) :
    Run m68 (RS (List.replicate k true) a b c d T) (Ovf k a b c d T) := by
  have h := carry_all k (Rt a b c d T)
  refine Run.trans (Run.eq ?_) h
  unfold RS Bn
  simp only [List.reverse_replicate, mkL_cons, app_cons, app_append, List.flatMap_replicate, bc, app_nil]
  simp

/-- The start of the round with `k` bits (`m = k + 1`). -/
def RStart (k : ℕ) (T : ListBlank (Fin 2)) : Cfg 68 2 :=
  RS (List.replicate k false) 0 k 0 k T

theorem Bn_false (j : ℕ) : app (Bn (List.replicate j false)) B0 = rep 1 (2 * j + 1) B0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : Bn (List.replicate (j + 1) false) = [1, 1] ++ Bn (List.replicate j false) := by
      simp [Bn, List.replicate_succ', List.reverse_replicate, bc, List.flatMap_replicate]
    rw [e, app_append, ih, show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by omega, rep_add 1 2 (2 * j + 1) B0]
    rfl

theorem Rnd_eq (k : ℕ) (T : ListBlank (Fin 2)) : Rnd k T = RStart (k + 1) T := by
  unfold Rnd RStart RS
  rw [Bn_false, show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
  rfl

/-- A round that is not a hit: the tally does not change. -/
theorem end_nohit (k a b c d t : ℕ) (ha : a ≤ k) (hc : c ≤ k) (hb : b = k - a) (hd : d = k - c)
    (hne : a ≠ 0 ∨ c ≠ 0) :
    Run m68 (Ovf k a b c d (rep 1 t B0)) (RStart (k + 1) (rep 1 t B0)) := by
  rw [← Rnd_eq]
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · rcases Nat.eq_zero_or_pos c with rfl | hc0
    · simp at hne
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have hb' : b = k := by omega
      subst hb'
      exact endBs b c' d t (by omega)
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · have hk : k = a' + b + 1 := by omega
      subst hk
      have hd' : d = a' + b + 1 := by omega
      exact endA0 a' b d t hd'
    · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      exact endAs k a' b c' d t (by omega) (by omega)

/-- A hit with a mark left. -/
theorem end_hit (k t : ℕ) :
    Run m68 (Ovf k 0 k 0 k (rep 1 (t + 1) B0)) (RStart (k + 1) (rep 1 t B0)) := by
  rw [← Rnd_eq]; exact endHit k t

/-- The round with `k` bits is a hit when `(k + 1)² ∣ 2^k - 1`. -/
def Hit (k : ℕ) : Prop := (k + 1) * (k + 1) ∣ 2 ^ k - 1

/-- From the start of a round to its overflow, with the counter in closed form. -/
theorem to_overflow (k : ℕ) (T : ListBlank (Fin 2)) :
    Run m68 (RStart k T) (Ovf k (cc k (2 ^ k - 1)).1 (cc k (2 ^ k - 1)).2.1 (cc k (2 ^ k - 1)).2.2.1
      (cc k (2 ^ k - 1)).2.2.2 T) := by
  have h := iter k T (2 ^ k - 1) (by have := Nat.one_le_two_pow (n := k); omega)
  rw [bits_zero, bits_top] at h
  exact Run.trans h (toOvf k _ _ _ _ T)

theorem hit_iff (k : ℕ) : Hit k ↔ (cc k (2 ^ k - 1)).1 = 0 ∧ (cc k (2 ^ k - 1)).2.2.1 = 0 := by
  obtain ⟨ha, hc, hb, hd, hn⟩ := Inv_cc k (2 ^ k - 1)
  unfold Hit
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    rw [h] at hn
    have h1 : (k + 1) * (cc k (2 ^ k - 1)).2.2.1 = 0 := by omega
    have h2 : (cc k (2 ^ k - 1)).2.2.1 = 0 := by
      rcases Nat.mul_eq_zero.mp h1 with h | h
      · omega
      · exact h
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    rw [← hn, h1, h2]; simp

/-- A round that is not a hit. -/
theorem round_nohit (k t : ℕ) (h : ¬ Hit k) :
    Run m68 (RStart k (rep 1 t B0)) (RStart (k + 1) (rep 1 t B0)) := by
  refine (to_overflow k _).trans ?_
  obtain ⟨ha, hc, hb, hd, hn⟩ := Inv_cc k (2 ^ k - 1)
  refine end_nohit k _ _ _ _ t ha hc hb hd ?_
  by_contra hne
  exact h ((hit_iff k).2 ⟨not_not.mp (not_or.mp hne).1, not_not.mp (not_or.mp hne).2⟩)

/-- A hit with a mark left in the tally. -/
theorem round_hit (k t : ℕ) (h : Hit k) :
    Run m68 (RStart k (rep 1 (t + 1) B0)) (RStart (k + 1) (rep 1 t B0)) := by
  refine (to_overflow k _).trans ?_
  obtain ⟨ha, hc, hb, hd, hn⟩ := Inv_cc k (2 ^ k - 1)
  obtain ⟨h1, h2⟩ := (hit_iff k).1 h
  have hb' : (cc k (2 ^ k - 1)).2.1 = k := by rw [hb, h1]; simp
  have hd' : (cc k (2 ^ k - 1)).2.2.2 = k := by rw [hd, h2]; simp
  rw [h1, h2, hb', hd']
  exact end_hit k t

/-- A hit with no mark left: the machine reaches the undefined cell of `DH4`. -/
theorem round_halt (k : ℕ) (h : Hit k) :
    ∃ L, Run m68 (RStart k B0) ⟨qDH4, ⟨0, L, B0⟩⟩ := by
  obtain ⟨ha, hc, hb, hd, hn⟩ := Inv_cc k (2 ^ k - 1)
  obtain ⟨h1, h2⟩ := (hit_iff k).1 h
  have hb' : (cc k (2 ^ k - 1)).2.1 = k := by rw [hb, h1]; simp
  have hd' : (cc k (2 ^ k - 1)).2.2.2 = k := by rw [hd, h2]; simp
  have h0 := to_overflow k B0
  rw [h1, h2, hb', hd'] at h0
  obtain ⟨L, hL⟩ := endHalt k
  exact ⟨L, h0.trans hL⟩

end ConjectureMachines.Wieferich
