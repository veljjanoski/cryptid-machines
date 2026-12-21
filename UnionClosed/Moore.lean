/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.Spec
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ConjectureMachines.UC

open Finset Classical

/-- A rule `(A, B)`: if `A ⊆ X` then `B ⊆ X`. -/
abbrev Rule := Finset ℕ × Finset ℕ

/-- `X` is closed under the rules `R`, as a subset of `{0..W-1}`. Elements `≥ W` are never in `X`. -/
def Closed (R : List Rule) (W : ℕ) (X : Finset ℕ) : Prop :=
  X ⊆ range W ∧ ∀ r ∈ R, r.1 ⊆ X → r.2 ⊆ X

noncomputable def closedSets (R : List Rule) (W : ℕ) : Finset (Finset ℕ) :=
  (range W).powerset.filter (Closed R W)

theorem mem_closedSets {R : List Rule} {W : ℕ} {X : Finset ℕ} :
    X ∈ closedSets R W ↔ Closed R W X := by
  unfold closedSets
  rw [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The column sum: `+1` for each closed set containing `k`, `-1` for each one not containing it. -/
noncomputable def Zsum (R : List Rule) (W k : ℕ) : ℤ :=
  ∑ X ∈ closedSets R W, if k ∈ X then (1 : ℤ) else -1

/-- The halting test of the machine: `W ≥ 1` and every column sum is at least 2. -/
def Test (R : List Rule) (W : ℕ) : Prop := 1 ≤ W ∧ ∀ k < W, 2 ≤ Zsum R W k

theorem Zsum_eq (M : Finset (Finset ℕ)) (k : ℕ) :
    (∑ X ∈ M, if k ∈ X then (1 : ℤ) else -1) =
      ((M.filter (fun X => k ∈ X)).card : ℤ) - ((M.filter (fun X => k ∉ X)).card : ℤ) := by
  have h : ∀ X : Finset ℕ, (if k ∈ X then (1 : ℤ) else -1) =
      (if k ∈ X then (1 : ℤ) else 0) - (if k ∉ X then (1 : ℤ) else 0) := by
    intro X; by_cases hk : k ∈ X <;> simp [hk]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_boole]

theorem card_in_out (M : Finset (Finset ℕ)) (k : ℕ) :
    (M.filter (fun X => k ∈ X)).card + (M.filter (fun X => k ∉ X)).card = M.card :=
  Finset.card_filter_add_card_filter_not _

/-- Closed sets are closed under intersection. -/
theorem closed_inter {R : List Rule} {W : ℕ} {X Y : Finset ℕ} (hX : Closed R W X) (hY : Closed R W Y) :
    Closed R W (X ∩ Y) := by
  refine ⟨fun x hx => hX.1 (mem_inter.1 hx).1, fun r hr hA => ?_⟩
  have h1 : r.1 ⊆ X := hA.trans inter_subset_left
  have h2 : r.1 ⊆ Y := hA.trans inter_subset_right
  exact subset_inter (hX.2 r hr h1) (hY.2 r hr h2)

/-- Complement inside `range W`. -/
def cmpl (W : ℕ) (X : Finset ℕ) : Finset ℕ := range W \ X

theorem cmpl_injOn (W : ℕ) : Set.InjOn (cmpl W) {X | X ⊆ range W} := by
  intro X hX Y hY h
  unfold cmpl at h
  have := congrArg (fun S => range W \ S) h
  simpa [sdiff_sdiff_eq_self hX, sdiff_sdiff_eq_self hY] using this

/-- Soundness: a passing test gives a counterexample. -/
theorem sound {R : List Rule} {W : ℕ} (h : Test R W) : ∃ F, Counterexample F := by
  obtain ⟨hW, hZ⟩ := h
  set M := closedSets R W with hM
  have hsub : ∀ X ∈ M, X ⊆ range W := fun X hX => (mem_closedSets.1 hX).1
  set F := M.image (cmpl W) with hF
  have hinj : Set.InjOn (cmpl W) (↑M : Set (Finset ℕ)) := fun X hX Y hY e =>
    cmpl_injOn W (hsub X hX) (hsub Y hY) e
  have hcard : F.card = M.card := Finset.card_image_of_injOn hinj
  -- counts
  have hcnt : ∀ x, (F.filter (fun A => x ∈ A)).card =
      (M.filter (fun X => x < W ∧ x ∉ X)).card := by
    intro x
    have : F.filter (fun A => x ∈ A) = (M.filter (fun X => x < W ∧ x ∉ X)).image (cmpl W) := by
      ext A
      simp only [hF, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨X, hX, rfl⟩, hx⟩
        exact ⟨X, ⟨hX, by simpa [cmpl] using hx⟩, rfl⟩
      · rintro ⟨X, ⟨hX, h⟩, rfl⟩
        exact ⟨⟨X, hX, rfl⟩, by simpa [cmpl] using h⟩
    rw [this]
    exact Finset.card_image_of_injOn (fun X hX Y hY e => hinj (mem_filter.1 hX).1 (mem_filter.1 hY).1 e)
  -- M has at least two members
  have hZ' : ∀ k < W, 2 ≤ ((M.filter (fun X => k ∈ X)).card : ℤ) - ((M.filter (fun X => k ∉ X)).card : ℤ) :=
    fun k hk => by have := hZ k hk; rw [Zsum, Zsum_eq] at this; exact this
  have hk0 := hZ' 0 (by omega)
  have hio := card_in_out M 0
  have hM2 : 2 ≤ M.card := by omega
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.card_pos, hcard]; omega
  · intro A hA B hB
    simp only [hF, mem_image] at hA hB ⊢
    obtain ⟨X, hX, rfl⟩ := hA
    obtain ⟨Y, hY, rfl⟩ := hB
    refine ⟨X ∩ Y, ?_, ?_⟩
    · exact mem_closedSets.2 (closed_inter (mem_closedSets.1 hX) (mem_closedSets.1 hY))
    · ext z; simp only [cmpl, mem_union, mem_sdiff, mem_inter]; tauto
  · by_contra hne
    push_neg at hne
    have hall : ∀ X ∈ M, X = range W := by
      intro X hX
      have : cmpl W X ∈ F := mem_image_of_mem _ hX
      have h0 := hne _ this
      unfold cmpl at h0
      exact (sdiff_eq_empty_iff_subset.1 h0 |> fun h => Finset.Subset.antisymm (hsub X hX) h)
    have : M.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [hall a ha, hall b hb]
    omega
  · intro x
    rw [hcnt, hcard]
    by_cases hx : x < W
    · have hz := hZ' x hx
      have hio' := card_in_out M x
      have : (M.filter (fun X => x < W ∧ x ∉ X)).card = (M.filter (fun X => x ∉ X)).card := by
        congr 1; ext X; simp [hx]
      rw [this]; omega
    · have : (M.filter (fun X => x < W ∧ x ∉ X)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro X _ h; exact hx h.1
      rw [this]; omega

end ConjectureMachines.UC
