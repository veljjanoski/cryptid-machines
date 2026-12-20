import Cubes114.Start

namespace Cubes114
open ConjectureMachines
open StateTransition

theorem pair_hit (p q s : ℕ) (h : Hit p q s) : ∃ r', RReach (415, 8, Rp p q) (512, 8, r') := by
  rcases h with h | h
  · obtain ⟨r', hr'⟩ := (phaseA p q).1 ⟨s, h⟩
    exact ⟨r', (ch1 _).trans' hr'⟩
  · by_cases hA : ∃ s, p ^ 3 + q ^ 3 = s ^ 3 + 114
    · obtain ⟨r', hr'⟩ := (phaseA p q).1 hA
      exact ⟨r', (ch1 _).trans' hr'⟩
    · obtain ⟨r', hr'⟩ := (phaseB p q).1 ⟨s, h⟩
      exact ⟨r', ((ch1 _).trans' ((phaseA p q).2 hA)).trans' hr'⟩

theorem pair_next' (p q : ℕ) (hq : q ≤ p) (h : ¬ ∃ s, Hit p q s) :
    RReach (316, 4, Rp p q) (415, 8, Rp (nxt p q).1 (nxt p q).2) := by
  have hA : ¬ ∃ s, p ^ 3 + q ^ 3 = s ^ 3 + 114 := fun ⟨s, hs⟩ => h ⟨s, Or.inl hs⟩
  have hB : ¬ ∃ s, s ^ 3 = p ^ 3 + q ^ 3 + 114 := fun ⟨s, hs⟩ => h ⟨s, Or.inr hs⟩
  have h1 := (phaseA p q).2 hA |>.trans' ((phaseB p q).2 hB)
  by_cases hlt : q < p
  · have := h1.trans' (nextA p q hlt)
    simpa [nxt, hlt] using this
  · have hqp : q = p := by omega
    subst hqp
    have := h1.trans' (nextB q)
    simpa [nxt] using this

theorem pair_next (p q : ℕ) (hq : q ≤ p) (h : ¬ ∃ s, Hit p q s) :
    RReach (415, 8, Rp p q) (415, 8, Rp (nxt p q).1 (nxt p q).2) :=
  (ch1 _).trans' (pair_next' p q hq h)

/-- the enumeration of the pairs `(p, q)` with `q ≤ p` -/
def pq : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => nxt (pq n).1 (pq n).2

theorem pq_le : ∀ n, (pq n).2 ≤ (pq n).1
  | 0 => le_refl _
  | n + 1 => by
    have := pq_le n
    simp only [pq, nxt]
    split_ifs <;> omega

/-- every pair `(p, q)` with `q ≤ p` is enumerated -/
theorem pq_onto (p q : ℕ) (hq : q ≤ p) : ∃ n, pq n = (p, q) := by
  induction p generalizing q with
  | zero =>
    have : q = 0 := by omega
    subst this
    exact ⟨0, rfl⟩
  | succ p ih =>
    -- row p+1 starts after the end of row p
    obtain ⟨n, hn⟩ := ih p le_rfl
    have hstart : pq (n + 1) = (p + 1, 0) := by simp [pq, hn, nxt]
    have row : ∀ k, k ≤ p + 1 → pq (n + 1 + k) = (p + 1, k) := by
      intro k
      induction k with
      | zero => intro _; simpa using hstart
      | succ k ihk =>
        intro hk
        have := ihk (by omega)
        have e : n + 1 + (k + 1) = (n + 1 + k) + 1 := by omega
        rw [e]
        simp only [pq, this, nxt]
        have hkp : k < p + 1 := by omega
        simp [hkp]
        omega
    exact ⟨n + 1 + q, row q hq⟩

/-- a solution makes the register machine reach `HIT` -/
theorem rm_hit (p q s : ℕ) (hq : q ≤ p) (hs : Hit p q s) :
    ∃ r', RReach (66, 11, R0) (512, 8, r') := by
  obtain ⟨n, hn⟩ := pq_onto p q hq
  have hex : ∃ m, ∃ s, Hit (pq m).1 (pq m).2 s := ⟨n, by rw [hn]; exact ⟨s, hs⟩⟩
  classical
  obtain ⟨m, hm⟩ := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, ¬ ∃ s, Hit (pq k).1 (pq k).2 s := fun k hk => Nat.find_min hex hk
  have reach : ∀ k ≤ Nat.find hex, RReach (66, 11, R0) (415, 8, Rp (pq k).1 (pq k).2) := by
    intro k
    induction k with
    | zero => intro _; exact start
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have h2 := pair_next _ _ (pq_le k) (hmin k (by omega))
      exact this.trans' h2
  obtain ⟨r', hr'⟩ := pair_hit _ _ _ hm
  exact ⟨r', (reach _ le_rfl).trans' hr'⟩

end Cubes114
