/-
Copyright (c) 2026 Daniel Veljjanoski. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Daniel Veljjanoski
-/
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Order.Interval.Finset.Nat

/-!
# Brocard's conjecture on prime squares: the arithmetic

Nothing in this file is about a Turing machine.

* `BrocardConjecture`: for every `n ≥ 1` there are at least four primes strictly between the squares
  of the `n`-th and the `(n + 1)`-th prime (`Nat.nth Nat.Prime 0 = 2`, so `n ≥ 1` means `p ≥ 3`).
* `cnt a m`: the number of primes strictly between `a` and `m`, with its step rules.
* `P n`: the `n`-th prime; between `P n ^ 2` and `P (n + 1) ^ 2` there is no square of a prime.
* `BrocardConsecutive`, `brocard_iff_consecutive`: the same conjecture stated for two consecutive primes
  `3 ≤ p < q`.
* `not_prime_pred`, `not_prime_pred_sq`: the number before a prime `≥ 4`, and before the square of a
  prime `≥ 3`, is not a prime.
* `second_zero_iff`: a number whose largest proper divisor `d` is not `1` is the square of a prime
  exactly if it has no divisor from `2` to `d - 1`.
-/

namespace ConjectureMachines.BrocardPrimes

/-- **Brocard's conjecture**: for every `n ≥ 1`, at least four primes lie strictly between the squares
of the `n`-th and the `(n + 1)`-th prime (counting from `Nat.nth Nat.Prime 0 = 2`). -/
def BrocardConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    4 ≤ ((Finset.Ioo ((Nat.nth Nat.Prime n) ^ 2) ((Nat.nth Nat.Prime (n + 1)) ^ 2)).filter
      Nat.Prime).card

/-- The number of primes strictly between `a` and `m`. -/
def cnt (a m : ℕ) : ℕ := ((Finset.Ioo a m).filter Nat.Prime).card

theorem cnt_succ_self (a : ℕ) : cnt a (a + 1) = 0 := by
  unfold cnt
  have h : Finset.Ioo a (a + 1) = ∅ := by
    ext x
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
    omega
  rw [h]
  rfl

theorem Ioo_succ (a m : ℕ) (h : a < m) : Finset.Ioo a (m + 1) = insert m (Finset.Ioo a m) := by
  ext x
  simp only [Finset.mem_Ioo, Finset.mem_insert]
  omega

theorem cnt_succ_prime {a m : ℕ} (h : a < m) (hp : m.Prime) : cnt a (m + 1) = cnt a m + 1 := by
  unfold cnt
  rw [Ioo_succ a m h, Finset.filter_insert]
  simp only [hp, ↓reduceIte]
  rw [Finset.card_insert_of_notMem]
  simp

theorem cnt_succ_not_prime {a m : ℕ} (h : a < m) (hp : ¬ m.Prime) : cnt a (m + 1) = cnt a m := by
  unfold cnt
  rw [Ioo_succ a m h, Finset.filter_insert]
  simp only [hp, ↓reduceIte]

/-- The `n`-th prime, `P 0 = 2`. -/
noncomputable def P (n : ℕ) : ℕ := Nat.nth Nat.Prime n

theorem P_prime (n : ℕ) : (P n).Prime := Nat.prime_nth_prime n

theorem P_one : P 1 = 3 := Nat.nth_prime_one_eq_three

theorem P_lt_succ (n : ℕ) : P n < P (n + 1) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)

theorem P_mono {a b : ℕ} (h : a ≤ b) : P a ≤ P b :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h

theorem three_le_P {n : ℕ} (hn : 1 ≤ n) : 3 ≤ P n := by
  have h := P_mono hn
  rw [P_one] at h
  exact h

/-- No prime lies strictly between two consecutive primes. -/
theorem P_succ_le {n r : ℕ} (hr : r.Prime) (h : P n < r) : P (n + 1) ≤ r := by
  have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
  have h2 : n < Nat.count Nat.Prime r := by
    have h3 : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (Nat.count Nat.Prime r) := by
      rw [h1]
      exact h
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 h3
  have h4 := P_mono (Nat.succ_le_of_lt h2)
  unfold P at h4
  rw [h1] at h4
  exact h4

/-- The number before a prime `m ≥ 4` is not a prime. -/
theorem not_prime_pred {m : ℕ} (hp : m.Prime) (h4 : 4 ≤ m) : ¬ (m - 1).Prime := by
  intro h
  rcases hp.eq_two_or_odd with h2 | h2
  · omega
  · rcases h.eq_two_or_odd with h3 | h3 <;> omega

/-- The number before the square of a prime, from `9` on, is not a prime. -/
theorem not_prime_pred_sq {m : ℕ} (h9 : 9 ≤ m) (hs : ∃ p : ℕ, p.Prime ∧ m = p * p) : ¬ (m - 1).Prime := by
  obtain ⟨p, -, rfl⟩ := hs
  have h3 : 3 ≤ p := by
    by_contra hlt
    have h2 : p ≤ 2 := by omega
    have : p * p ≤ 2 * 2 := Nat.mul_le_mul h2 h2
    omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have e : (q + 1) * (q + 1) - 1 = q * (q + 2) := by
    have : (q + 1) * (q + 1) = q * (q + 2) + 1 := by ring
    omega
  rw [e]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- Brocard's conjecture in terms of two consecutive primes: if `3 ≤ p < q` are primes with no prime
between them, at least four primes lie strictly between `p ^ 2` and `q ^ 2`. -/
def BrocardConsecutive : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q → (∀ r, p < r → r < q → ¬ r.Prime) →
    4 ≤ ((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card

/-- The two forms of the conjecture say the same. -/
theorem brocard_iff_consecutive : BrocardConjecture ↔ BrocardConsecutive := by
  constructor
  · intro h p q hp hq h3 hpq hno
    obtain ⟨n, hn⟩ : ∃ n, P n = p := ⟨Nat.count Nat.Prime p, Nat.nth_count hp⟩
    have hn1 : 1 ≤ n := by
      by_contra h0
      have h00 : n = 0 := by omega
      have h2 : P 0 = 2 := Nat.nth_prime_zero_eq_two
      rw [h00, h2] at hn
      omega
    have hq' : P (n + 1) = q := by
      have h1 : P (n + 1) ≤ q := P_succ_le hq (by rw [hn]; exact hpq)
      have h2 : ¬ P (n + 1) < q := fun hlt =>
        hno (P (n + 1)) (by rw [← hn]; exact P_lt_succ n) hlt (P_prime _)
      omega
    have h4 := h n hn1
    have e1 : Nat.nth Nat.Prime n = p := hn
    have e2 : Nat.nth Nat.Prime (n + 1) = q := hq'
    rw [e1, e2] at h4
    exact h4
  · intro h n hn
    exact h (P n) (P (n + 1)) (P_prime n) (P_prime _) (three_le_P hn) (P_lt_succ n)
      (fun r h1 h2 hr => by
        have h3 := P_succ_le hr h1
        omega)

/-- Strictly between the squares of two consecutive primes there is no square of a prime. -/
theorem not_sq_between {n m : ℕ} (h1 : P n * P n < m) (h2 : m < P (n + 1) * P (n + 1)) :
    ¬ ∃ r : ℕ, r.Prime ∧ m = r * r := by
  rintro ⟨r, hr, rfl⟩
  have h3 : P n < r := Nat.mul_self_lt_mul_self_iff.1 h1
  have h4 : r < P (n + 1) := Nat.mul_self_lt_mul_self_iff.1 h2
  have h5 := P_succ_le hr h3
  omega

theorem not_prime_mul_self (r : ℕ) : ¬ (r * r).Prime := by
  intro h
  rcases Nat.lt_or_ge r 2 with h2 | h2
  · have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · exact Nat.not_prime_zero h
    · exact Nat.not_prime_one h
  · exact Nat.not_prime_mul (by omega) (by omega) h

/-- The exits of the divisor search. Let `j + 1 ≥ 2` be the largest proper divisor of `N` and `j' + 1`
the largest divisor of `N` that is at most `j`. Then `j' = 0` exactly if `N` is the square of a
prime. -/
theorem second_zero_iff (N j j' : ℕ) (hj : 1 ≤ j) (hjN : j + 2 ≤ N) (hd : (j + 1) ∣ N)
    (hmax : ∀ i, j < i → i + 2 ≤ N → ¬ (i + 1) ∣ N) (hj' : j' + 1 ≤ j) (hd' : (j' + 1) ∣ N)
    (hmax' : ∀ i, j' < i → i + 1 ≤ j → ¬ (i + 1) ∣ N) :
    j' = 0 ↔ ∃ p : ℕ, p.Prime ∧ N = p * p := by
  constructor
  · intro h0
    subst h0
    have hsmall : ∀ k, 2 ≤ k → k ≤ j → ¬ k ∣ N := by
      intro k hk1 hk2 hkd
      have hk : k - 1 + 1 = k := by omega
      exact hmax' (k - 1) (by omega) (by omega) (by rw [hk]; exact hkd)
    obtain ⟨c, hc⟩ := hd
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h
        omega
      · exact h
    have hcd : c ∣ N := ⟨j + 1, by rw [hc]; exact Nat.mul_comm _ _⟩
    have hc2 : 2 ≤ c := by
      rcases Nat.lt_or_ge c 2 with h | h
      · have h1 : c = 1 := by omega
        subst h1
        omega
      · exact h
    have hcN : c + 1 ≤ N := by
      have : c * 2 ≤ c * (j + 1) := Nat.mul_le_mul_left c (by omega)
      have h3 : (j + 1) * c = c * (j + 1) := Nat.mul_comm _ _
      omega
    have hcle : c ≤ j + 1 := by
      by_contra hgt
      have hk : c - 1 + 1 = c := by omega
      exact hmax (c - 1) (by omega) (by omega) (by rw [hk]; exact hcd)
    have hcge : j + 1 ≤ c := by
      by_contra hlt
      exact hsmall c hc2 (by omega) hcd
    have hceq : c = j + 1 := by omega
    subst hceq
    refine ⟨j + 1, ?_, hc⟩
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun k hk hkd => ?_⟩
    by_contra hk1
    have hk0 : k ≠ 0 := by
      rintro rfl
      have := Nat.eq_zero_of_zero_dvd hkd
      omega
    exact hsmall k (by omega) (by omega) (hkd.trans ⟨j + 1, hc⟩)
  · rintro ⟨p, hp, rfl⟩
    have hp2 := hp.two_le
    have hpow : p * p = p ^ 2 := (Nat.pow_two p).symm
    have key : ∀ d, d ∣ p * p → d = 1 ∨ d = p ∨ d = p * p := by
      intro d hdd
      rw [hpow, Nat.dvd_prime_pow hp] at hdd
      obtain ⟨k, hk, rfl⟩ := hdd
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl (Nat.pow_zero p)
      · exact Or.inr (Or.inl (Nat.pow_one p))
      · exact Or.inr (Or.inr hpow.symm)
    have hjp : j + 1 = p := by
      rcases key (j + 1) hd with h | h | h
      · omega
      · exact h
      · omega
    rcases key (j' + 1) hd' with h | h | h
    · omega
    · omega
    · have : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
      omega

/-- A number with largest proper divisor `1` is prime; this is the form the divisor search gives. -/
theorem prime_of_first_zero (N : ℕ) (hN : 2 ≤ N) (hmax : ∀ i, 0 < i → i + 2 ≤ N → ¬ (i + 1) ∣ N) :
    N.Prime := by
  rw [Nat.prime_def_lt]
  refine ⟨hN, fun k hk hkd => ?_⟩
  by_contra hk1
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := Nat.eq_zero_of_zero_dvd hkd
    omega
  have hk' : k - 1 + 1 = k := by omega
  exact hmax (k - 1) (by omega) (by omega) (by rw [hk']; exact hkd)

end ConjectureMachines.BrocardPrimes
