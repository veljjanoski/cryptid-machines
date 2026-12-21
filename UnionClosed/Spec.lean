/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card

namespace ConjectureMachines.UC

/-- Frankl's union-closed sets conjecture: every finite union-closed family of finite sets, with at least
one nonempty member, has an element lying in at least half of its members. -/
def UnionClosedConjecture : Prop :=
  ∀ F : Finset (Finset ℕ), F.Nonempty → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A.Nonempty) →
    ∃ x : ℕ, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card

/-- A counterexample: a finite union-closed family with a nonempty member in which every element lies in
fewer than half of the members. -/
def Counterexample (F : Finset (Finset ℕ)) : Prop :=
  F.Nonempty ∧ (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧ (∃ A ∈ F, A.Nonempty) ∧
    ∀ x : ℕ, 2 * (F.filter (fun A => x ∈ A)).card < F.card

theorem conj_iff : UnionClosedConjecture ↔ ¬ ∃ F, Counterexample F := by
  unfold UnionClosedConjecture Counterexample
  constructor
  · rintro h ⟨F, h1, h2, h3, h4⟩
    obtain ⟨x, hx⟩ := h F h1 h2 h3
    exact absurd (h4 x) (by omega)
  · intro h F h1 h2 h3
    by_contra hc
    push_neg at hc
    exact h ⟨F, h1, h2, h3, hc⟩

end ConjectureMachines.UC
