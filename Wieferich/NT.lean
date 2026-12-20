/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree

namespace ConjectureMachines.Wieferich

/-- A prime `q` that does not divide `x` and whose power `q^e` divides `2^x - 1` already has `q^e ∣ 2^(q-1) - 1`. -/
theorem pow_dvd_of_coprime (q e x : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (he : 0 < e) (hx : ¬ q ∣ x)
    (h : q ^ e ∣ 2 ^ x - 1) : q ^ e ∣ 2 ^ (q - 1) - 1 := by
  have hcop : Nat.Coprime 2 (q ^ e) := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)
  have h1 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
  have hx1 : (2 : ZMod (q ^ e)) ^ x = 1 := by
    have := (Nat.modEq_iff_dvd' h1).2 h
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 this.symm
    simpa using this
  have htot : (2 : ZMod (q ^ e)) ^ Nat.totient (q ^ e) = 1 := by
    have := Nat.ModEq.pow_totient hcop
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 this
    simpa using this
  rw [Nat.totient_prime_pow hq he] at htot
  have hg := pow_gcd_eq_one.2 ⟨hx1, htot⟩
  have hcq : Nat.Coprime x (q ^ (e - 1)) := by
    apply Nat.Coprime.pow_right
    exact (Nat.Prime.coprime_iff_not_dvd hq).2 hx |>.symm
  have hgcd : Nat.gcd x (q ^ (e - 1) * (q - 1)) = Nat.gcd x (q - 1) := by
    exact Nat.Coprime.gcd_mul_left_cancel_right (q - 1) hcq.symm
  rw [hgcd] at hg
  have hd : Nat.gcd x (q - 1) ∣ q - 1 := Nat.gcd_dvd_right _ _
  obtain ⟨c, hc⟩ := hd
  have hfin : (2 : ZMod (q ^ e)) ^ (q - 1) = 1 := by
    rw [hc, pow_mul, hg, one_pow]
  have := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using hfin : ((2 ^ (q - 1) : ℕ) : ZMod (q ^ e)) = ((1 : ℕ) : ZMod (q ^ e)))
  exact (Nat.modEq_iff_dvd' h2).1 this.symm

/-! ## Facts about 1093 and 3511 -/

theorem p1093 : Nat.Prime 1093 := by norm_num
theorem p3511 : Nat.Prime 3511 := by norm_num

theorem w1093 : 1093 * 1093 ∣ 2 ^ 1092 - 1 := by decide +kernel
theorem w3511 : 3511 * 3511 ∣ 2 ^ 3510 - 1 := by decide +kernel
theorem nw1093 : ¬ 1093 ^ 3 ∣ 2 ^ 1092 - 1 := by decide +kernel
theorem nw3511 : ¬ 3511 ^ 3 ∣ 2 ^ 3510 - 1 := by decide +kernel
theorem nprod : ¬ (1093 * 3511) * (1093 * 3511) ∣ 2 ^ (1093 * 3511 - 1) - 1 := by
  intro h
  have h1 : 1093 ∣ 2 ^ (1093 * 3511 - 1) - 1 :=
    (dvd_mul_right 1093 3511).trans ((dvd_mul_right (1093 * 3511) (1093 * 3511)).trans h)
  revert h1
  decide +kernel

theorem nprod' (n : ℕ) (hn : n = 1093 * 3511) : ¬ n * n ∣ 2 ^ (n - 1) - 1 := by
  subst hn; exact nprod

/-! ## Prime factors of a hit -/

/-- A prime power `q^e ∣ n` of a hit `n` gives `q^(2e) ∣ 2^(q-1) - 1`; in particular `q` is odd. -/
theorem hit_prime (n q e : ℕ) (hn : 2 ≤ n) (hq : q.Prime) (he : 0 < e) (hqn : q ^ e ∣ n)
    (h : n * n ∣ 2 ^ (n - 1) - 1) : q ^ (2 * e) ∣ 2 ^ (q - 1) - 1 := by
  have hqd : q ∣ n := (dvd_pow_self q he.ne').trans hqn
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h4 : 2 ∣ 2 ^ (n - 1) - 1 := (dvd_mul_of_dvd_left hqd n).trans h
    have h5 : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
    have h6 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  have hx : ¬ q ∣ n - 1 := by
    intro hx
    have : q ∣ n - (n - 1) := Nat.dvd_sub hqd hx
    have h1 : n - (n - 1) = 1 := by omega
    rw [h1] at this
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  have h2 : q ^ (2 * e) ∣ n * n := by
    rw [two_mul, pow_add]
    exact mul_dvd_mul hqn hqn
  exact pow_dvd_of_coprime q (2 * e) (n - 1) hq hq2 (by omega) hx (h2.trans h)

/-- A hit other than `1`, `1093`, `3511` forces a Wieferich prime other than `1093`, `3511`. -/
theorem exists_wieferich (n : ℕ) (hn : 2 ≤ n) (h1 : n ≠ 1093) (h2 : n ≠ 3511)
    (h : n * n ∣ 2 ^ (n - 1) - 1) :
    ∃ p, p.Prime ∧ p * p ∣ 2 ^ (p - 1) - 1 ∧ p ≠ 1093 ∧ p ≠ 3511 := by
  by_contra H
  have hP : ∀ p, p.Prime → p ∣ n → p = 1093 ∨ p = 3511 := by
    intro p hp hpn
    have := hit_prime n p 1 hn hp (by omega) (by simpa using hpn) h
    have hw : p * p ∣ 2 ^ (p - 1) - 1 := by simpa [pow_two] using this
    by_contra hne
    push_neg at hne
    exact H ⟨p, hp, hw, hne.1, hne.2⟩
  have hsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hpn : p ∣ n := (Dvd.intro p rfl).trans hpp
    have h4 := hit_prime n p 2 hn hp (by omega) (by simpa [pow_two] using hpp) h
    rcases hP p hp hpn with rfl | rfl
    · have e : (1093 - 1 : ℕ) = 1092 := by norm_num
      rw [e] at h4
      have : 1093 ^ 3 ∣ 1093 ^ (2 * 2) := pow_dvd_pow _ (by omega)
      exact nw1093 (this.trans h4)
    · have e : (3511 - 1 : ℕ) = 3510 := by norm_num
      rw [e] at h4
      have : 3511 ^ 3 ∣ 3511 ^ (2 * 2) := pow_dvd_pow _ (by omega)
      exact nw3511 (this.trans h4)
  have hsub : n.primeFactors ⊆ {1093, 3511} := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    simpa using hP p hp.1 hp.2.1
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  by_cases a : 1093 ∈ n.primeFactors <;> by_cases b : 3511 ∈ n.primeFactors
  · have e : n.primeFactors = {1093, 3511} := by
      ext x
      constructor
      · intro hx; exact hsub hx
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    rw [e, Finset.prod_pair (by norm_num)] at hprod
    exact nprod' n hprod.symm h
  · have e : n.primeFactors = {1093} := by
      ext x
      constructor
      · intro hx
        have := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · rfl
        · exact absurd hx b
      · intro hx
        simp only [Finset.mem_singleton] at hx
        subst hx; exact a
    rw [e] at hprod
    simp at hprod
    exact h1 hprod.symm
  · have e : n.primeFactors = {3511} := by
      ext x
      constructor
      · intro hx
        have := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · exact absurd hx a
        · rfl
      · intro hx
        simp only [Finset.mem_singleton] at hx
        subst hx; exact b
    rw [e] at hprod
    simp at hprod
    exact h2 hprod.symm
  · have e : n.primeFactors = ∅ := by
      ext x
      constructor
      · intro hx
        have := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd hx a
        · exact absurd hx b
      · intro hx; simp at hx
    rw [e] at hprod
    simp at hprod
    omega

end ConjectureMachines.Wieferich
