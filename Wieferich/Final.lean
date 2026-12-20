/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Wieferich.Transfer
import Wieferich.NT

namespace ConjectureMachines.Wieferich

open Classical

theorem Q_of_card (s : Finset ℕ) (hs : s.card = 4) (hH : ∀ i ∈ s, Hit i) : Q := by
  by_contra hq
  have h3 := hc_le_three hq (s.sup id + 1)
  have hsub : s ⊆ (Finset.range (s.sup id + 1)).filter (fun i => Hit i) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hi), hH i hi⟩
  have := Finset.card_le_card hsub
  unfold hc at h3
  omega

theorem card_of_Q (hq : Q) : ∃ s : Finset ℕ, s.card = 4 ∧ ∀ i ∈ s, Hit i := by
  obtain ⟨j, hj, h3⟩ := hq
  refine ⟨insert j ((Finset.range j).filter (fun i => Hit i)), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp)]
    unfold hc at h3
    omega
  · intro i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact hj
    · exact (Finset.mem_filter.1 hi).2

/-- A Wieferich prime other than `1093` and `3511`. -/
def Extra : Prop := ∃ p, p.Prime ∧ p * p ∣ 2 ^ (p - 1) - 1 ∧ p ≠ 1093 ∧ p ≠ 3511

theorem Q_iff : Q ↔ Extra := by
  constructor
  · intro hq
    obtain ⟨s, hs, hH⟩ := card_of_Q hq
    have hlt : ({0, 1092, 3510} : Finset ℕ).card < s.card := by
      rw [hs]
      exact lt_of_le_of_lt (Finset.card_le_three) (by norm_num)
    obtain ⟨i, hi, hni⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
    have h := hH i hi
    unfold Hit at h
    have := exists_wieferich (i + 1) (by omega) (by omega) (by omega) (by simpa using h)
    exact this
  · rintro ⟨p, hp, hw, h1, h2⟩
    have hp2 := hp.two_le
    refine Q_of_card {0, 1092, 3510, p - 1} ?_ ?_
    · rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega)]
      rfl
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      unfold Hit
      rcases hi with rfl | rfl | rfl | rfl
      · simp
      · exact w1093
      · exact w3511
      · have e : p - 1 + 1 = p := by omega
        rw [e]; exact hw

/-- **Main theorem.** The 43-state machine `m43` halts on the blank tape if and only if there is a Wieferich prime
other than `1093` and `3511`. -/
theorem m43_halts_iff : ConjectureMachines.Halts m43 ↔
    ∃ p, p.Prime ∧ p * p ∣ 2 ^ (p - 1) - 1 ∧ p ≠ 1093 ∧ p ≠ 3511 :=
  halts43_iff.trans Q_iff

/-- info: 'ConjectureMachines.Wieferich.m43_halts_iff' depends on axioms: [propext, choice, Quot.sound] -/
#guard_msgs in
#print axioms m43_halts_iff

end ConjectureMachines.Wieferich
