/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.Realize
import Mathlib.Tactic.Linarith

namespace ConjectureMachines.UC

open Finset Classical

/-- Pair two sets into one: the second is shifted up by `V`. -/
def comb (V : ℕ) (p : Finset ℕ × Finset ℕ) : Finset ℕ := p.1 ∪ p.2.image (· + V)

theorem mem_comb_lt {V z : ℕ} (hz : z < V) (p : Finset ℕ × Finset ℕ) : z ∈ comb V p ↔ z ∈ p.1 := by
  unfold comb
  simp only [mem_union, mem_image]
  constructor
  · rintro (h | ⟨b, _, hb⟩)
    · exact h
    · omega
  · exact Or.inl

theorem mem_comb_ge {V z : ℕ} (hz : V ≤ z) (p : Finset ℕ × Finset ℕ) (h1 : p.1 ⊆ range V) :
    z ∈ comb V p ↔ z - V ∈ p.2 := by
  unfold comb
  simp only [mem_union, mem_image]
  constructor
  · rintro (h | ⟨b, hb, rfl⟩)
    · have := mem_range.1 (h1 h); omega
    · simpa using hb
  · intro h
    exact Or.inr ⟨z - V, h, by omega⟩

theorem comb_injOn {V : ℕ} {S T : Finset (Finset ℕ)} (hS : ∀ A ∈ S, A ⊆ range V) (hT : ∀ A ∈ T, A ⊆ range V) :
    Set.InjOn (comb V) (↑(S ×ˢ T) : Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨A, B⟩ hp ⟨A', B'⟩ hq e
  simp only [Finset.coe_product, Set.mem_prod, mem_coe] at hp hq
  have hAs := hS A hp.1
  have hA's := hS A' hq.1
  have hBs := hT B hp.2
  have hB's := hT B' hq.2
  have eA : A = A' := by
    ext z
    by_cases hz : z < V
    · rw [← mem_comb_lt hz (A, B), ← mem_comb_lt hz (A', B'), e]
    · push_neg at hz
      constructor
      · intro h; exact absurd (mem_range.1 (hAs h)) (by omega)
      · intro h; exact absurd (mem_range.1 (hA's h)) (by omega)
  have eB : B = B' := by
    ext z
    have h1 := mem_comb_ge (V := V) (z := z + V) (by omega) (A, B) hAs
    have h2 := mem_comb_ge (V := V) (z := z + V) (by omega) (A', B') hA's
    simp only [Nat.add_sub_cancel] at h1 h2
    rw [← h1, ← h2, e]
  rw [eA, eB]

/-- The square of a family: all pairs, packed into one set each. -/
noncomputable def sqF (V : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := (F ×ˢ F).image (comb V)

/-- From a counterexample to a strong family. -/
theorem strong_of_counter {F : Finset (Finset ℕ)} (h : Counterexample F) : ∃ F' W, Strong F' W := by
  obtain ⟨hne, huc, ⟨A0, hA0, x0, hx0⟩, hcnt⟩ := h
  set U := F.sup id with hU
  set V := U.sup id + 1 with hV
  have hsub : ∀ A ∈ F, A ⊆ range V := by
    intro A hA a ha
    have h1 : a ∈ U := (Finset.le_sup (f := id) hA) ha
    have h2 : a ≤ U.sup id := Finset.le_sup (f := id) h1
    exact mem_range.2 (by omega)
  have hF3 : 3 ≤ F.card := by
    have h1 : 1 ≤ (F.filter (fun A => x0 ∈ A)).card :=
      Finset.card_pos.2 ⟨A0, mem_filter.2 ⟨hA0, hx0⟩⟩
    have h2 := hcnt x0
    omega
  have hcard : (sqF V F).card = F.card * F.card := by
    unfold sqF
    rw [Finset.card_image_of_injOn (comb_injOn hsub hsub), Finset.card_product]
  refine ⟨sqF V F, 2 * V, by omega, ?_, ?_, ?_⟩
  · intro q hq
    unfold sqF at hq
    obtain ⟨⟨A, B⟩, hp, rfl⟩ := mem_image.1 hq
    simp only [mem_product] at hp
    intro z hz
    unfold comb at hz
    simp only [mem_union, mem_image] at hz
    rw [mem_range]
    rcases hz with h | ⟨b, hb, rfl⟩
    · have := mem_range.1 (hsub A hp.1 h); omega
    · have := mem_range.1 (hsub B hp.2 hb); omega
  · intro q hq q' hq'
    unfold sqF at hq hq' ⊢
    obtain ⟨⟨A, B⟩, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨⟨A', B'⟩, hp', rfl⟩ := mem_image.1 hq'
    simp only [mem_product] at hp hp'
    refine mem_image.2 ⟨(A ∪ A', B ∪ B'), mem_product.2 ⟨huc A hp.1 A' hp'.1, huc B hp.2 B' hp'.2⟩, ?_⟩
    unfold comb
    simp only [Finset.image_union]
    ext z; simp only [mem_union]; tauto
  · intro x hx
    rw [hcard]
    have key : (∃ c, (sqF V F).filter (fun q => x ∈ q) = (c ×ˢ F).image (comb V) ∧ c ⊆ F ∧
        2 * c.card < F.card) ∨
        (∃ c, (sqF V F).filter (fun q => x ∈ q) = (F ×ˢ c).image (comb V) ∧ c ⊆ F ∧
        2 * c.card < F.card) := by
      by_cases hxV : x < V
      · left
        refine ⟨F.filter (fun A => x ∈ A), ?_, filter_subset _ _, hcnt x⟩
        ext q
        simp only [sqF, mem_filter, mem_image, mem_product]
        constructor
        · rintro ⟨⟨⟨A, B⟩, hp, rfl⟩, hq⟩
          exact ⟨(A, B), ⟨⟨hp.1, (mem_comb_lt hxV (A, B)).1 hq⟩, hp.2⟩, rfl⟩
        · rintro ⟨⟨A, B⟩, ⟨⟨hA, hxA⟩, hB⟩, rfl⟩
          exact ⟨⟨(A, B), ⟨hA, hB⟩, rfl⟩, (mem_comb_lt hxV (A, B)).2 hxA⟩
      · right
        push_neg at hxV
        refine ⟨F.filter (fun A => x - V ∈ A), ?_, filter_subset _ _, hcnt (x - V)⟩
        ext q
        simp only [sqF, mem_filter, mem_image, mem_product]
        constructor
        · rintro ⟨⟨⟨A, B⟩, hp, rfl⟩, hq⟩
          exact ⟨(A, B), ⟨hp.1, hp.2, (mem_comb_ge hxV (A, B) (hsub A hp.1)).1 hq⟩, rfl⟩
        · rintro ⟨⟨A, B⟩, ⟨hA, hB, hxB⟩, rfl⟩
          exact ⟨⟨(A, B), ⟨hA, hB⟩, rfl⟩, (mem_comb_ge hxV (A, B) (hsub A hA)).2 hxB⟩
    rcases key with ⟨c, hc, hcF, hlt⟩ | ⟨c, hc, hcF, hlt⟩
    · rw [hc, Finset.card_image_of_injOn (comb_injOn (fun A hA => hsub A (hcF hA)) hsub),
        Finset.card_product]
      nlinarith [Nat.mul_le_mul_right F.card (show 2 * c.card + 1 ≤ F.card by omega)]
    · rw [hc, Finset.card_image_of_injOn (comb_injOn hsub (fun A hA => hsub A (hcF hA))),
        Finset.card_product]
      nlinarith [Nat.mul_le_mul_right F.card (show 2 * c.card + 1 ≤ F.card by omega)]

/-- Completeness: a counterexample gives a passing test. -/
theorem complete {F : Finset (Finset ℕ)} (h : Counterexample F) : ∃ R W, Test R W := by
  obtain ⟨F', W, hS⟩ := strong_of_counter h
  exact ⟨_, _, realize hS⟩

theorem moore_iff : (∃ R W, Test R W) ↔ ∃ F, Counterexample F :=
  ⟨fun ⟨_, _, h⟩ => sound h, fun ⟨_, h⟩ => complete h⟩

theorem conj_iff_test : UnionClosedConjecture ↔ ¬ ∃ R W, Test R W := by
  rw [conj_iff, moore_iff]

end ConjectureMachines.UC
