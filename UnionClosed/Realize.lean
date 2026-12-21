/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.Moore

namespace ConjectureMachines.UC

open Finset Classical

/-- A family on `{0..W-1}` that is union-closed and in which every element lies in strictly fewer than
half of the members, with room to spare (`2c + 2 ≤ |F|`). -/
def Strong (F : Finset (Finset ℕ)) (W : ℕ) : Prop :=
  1 ≤ W ∧ (∀ A ∈ F, A ⊆ range W) ∧ (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
    ∀ x < W, 2 * (F.filter (fun A => x ∈ A)).card + 2 ≤ F.card

/-- Complements of the members of `F`, inside `range W`. -/
noncomputable def Mof (F : Finset (Finset ℕ)) (W : ℕ) : Finset (Finset ℕ) := F.image (cmpl W)

/-- One rule for each `A ⊆ {0..W-1}`: `A` implies everything that lies in every member of `Mof` above `A`
(and the impossible element `W` when there is no such member). -/
noncomputable def rulesOf (F : Finset (Finset ℕ)) (W : ℕ) : List Rule :=
  (range W).powerset.toList.map fun A =>
    (A, (range (W + 1)).filter (fun y => ∀ X ∈ Mof F W, A ⊆ X → y ∈ X))

theorem Mof_inter {F : Finset (Finset ℕ)} {W : ℕ} (hS : Strong F W) {X Y : Finset ℕ}
    (hX : X ∈ Mof F W) (hY : Y ∈ Mof F W) : X ∩ Y ∈ Mof F W := by
  obtain ⟨_, hsub, huc, _⟩ := hS
  simp only [Mof, mem_image] at hX hY ⊢
  obtain ⟨A, hA, rfl⟩ := hX
  obtain ⟨B, hB, rfl⟩ := hY
  refine ⟨A ∪ B, huc A hA B hB, ?_⟩
  ext z; simp only [cmpl, mem_sdiff, mem_inter, mem_union]; tauto

theorem Mof_sub {F : Finset (Finset ℕ)} {W : ℕ} {X : Finset ℕ} (hX : X ∈ Mof F W) : X ⊆ range W := by
  simp only [Mof, mem_image] at hX
  obtain ⟨A, _, rfl⟩ := hX
  exact sdiff_subset

theorem closed_iff {F : Finset (Finset ℕ)} {W : ℕ} (hS : Strong F W) {X : Finset ℕ} :
    Closed (rulesOf F W) W X ↔ X ∈ Mof F W := by
  constructor
  · rintro ⟨hXW, hcl⟩
    have hmem : X ∈ (range W).powerset := mem_powerset.2 hXW
    have hr : (X, (range (W + 1)).filter (fun y => ∀ Y ∈ Mof F W, X ⊆ Y → y ∈ Y)) ∈ rulesOf F W := by
      unfold rulesOf
      exact List.mem_map.2 ⟨X, Finset.mem_toList.2 hmem, rfl⟩
    have hB := hcl _ hr subset_rfl
    by_cases hex : ∃ Y ∈ Mof F W, X ⊆ Y
    · set S := (Mof F W).filter (fun Y => X ⊆ Y) with hSdef
      have hne : S.Nonempty := by
        obtain ⟨Y, hY, hXY⟩ := hex
        exact ⟨Y, mem_filter.2 ⟨hY, hXY⟩⟩
      have hmemS : S.inf' hne id ∈ Mof F W := by
        refine Finset.inf'_mem (↑(Mof F W) : Set (Finset ℕ)) (fun a ha b hb => ?_) S hne id
          (fun i hi => (mem_filter.1 hi).1)
        exact Mof_inter hS ha hb
      have heq : X = S.inf' hne id := by
        apply Finset.Subset.antisymm
        · exact Finset.le_inf' _ _ (fun Y hY => (mem_filter.1 hY).2)
        · intro y hy
          apply hB
          rw [mem_filter]
          have hyW : y ∈ range W := by
            obtain ⟨Y, hY⟩ := hne
            have := Finset.inf'_le id hY
            exact Mof_sub (mem_filter.1 hY).1 (this hy)
          refine ⟨mem_range.2 (Nat.lt_succ_of_lt (mem_range.1 hyW)), fun Y hY hXY => ?_⟩
          exact Finset.inf'_le id (mem_filter.2 ⟨hY, hXY⟩) hy
      rw [heq]; exact hmemS
    · exfalso
      push_neg at hex
      have hW : W ∈ (range (W + 1)).filter (fun y => ∀ Y ∈ Mof F W, X ⊆ Y → y ∈ Y) := by
        rw [mem_filter]
        exact ⟨mem_range.2 (Nat.lt_succ_self W), fun Y hY hXY => absurd hXY (hex Y hY)⟩
      have := hB hW
      exact absurd (mem_range.1 (hXW this)) (lt_irrefl W)
  · intro hX
    refine ⟨Mof_sub hX, fun r hr hA => ?_⟩
    unfold rulesOf at hr
    obtain ⟨A, _, rfl⟩ := List.mem_map.1 hr
    intro y hy
    rw [mem_filter] at hy
    exact hy.2 X hX hA

theorem closedSets_eq {F : Finset (Finset ℕ)} {W : ℕ} (hS : Strong F W) :
    closedSets (rulesOf F W) W = Mof F W := by
  ext X; rw [mem_closedSets, closed_iff hS]

theorem Mof_card {F : Finset (Finset ℕ)} {W : ℕ} (hS : Strong F W) : (Mof F W).card = F.card := by
  unfold Mof
  refine Finset.card_image_of_injOn (fun A hA B hB e => ?_)
  exact cmpl_injOn W (hS.2.1 A hA) (hS.2.1 B hB) e

theorem Mof_count {F : Finset (Finset ℕ)} {W : ℕ} (hS : Strong F W) {x : ℕ} (hx : x < W) :
    ((Mof F W).filter (fun X => x ∈ X)).card = F.card - (F.filter (fun A => x ∈ A)).card := by
  have h1 : (Mof F W).filter (fun X => x ∈ X) = (F.filter (fun A => x ∉ A)).image (cmpl W) := by
    ext X
    simp only [Mof, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hxA⟩
      exact ⟨A, ⟨hA, (by simpa [cmpl] using hxA : x < W ∧ x ∉ A).2⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hxA⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, by simp [cmpl, hx, hxA]⟩
  have h2 : ((F.filter (fun A => x ∉ A)).image (cmpl W)).card = (F.filter (fun A => x ∉ A)).card := by
    refine Finset.card_image_of_injOn (fun A hA B hB e => ?_)
    have hA' := (mem_filter.1 hA).1
    have hB' := (mem_filter.1 hB).1
    exact cmpl_injOn W (hS.2.1 A hA') (hS.2.1 B hB') e
  rw [h1, h2]
  have := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  omega

/-- A strong family gives a passing test. -/
theorem realize {F : Finset (Finset ℕ)} {W : ℕ} (hS : Strong F W) : Test (rulesOf F W) W := by
  refine ⟨hS.1, fun k hk => ?_⟩
  unfold Zsum
  rw [closedSets_eq hS, Zsum_eq]
  have h1 := Mof_count hS hk
  have h2 := card_in_out (Mof F W) k
  have h3 := Mof_card hS
  have h4 := hS.2.2.2 k hk
  omega

end ConjectureMachines.UC
