/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhPass

/-!
# The tape test is the closure test
-/
namespace ConjectureMachines.UC

open Finset Classical

/-- The set of positions below `W` of the set bits of `v`. -/
def Xv (W v : ℕ) : Finset ℕ := (range W).filter (fun i => v.testBit i)

theorem mem_Xv {W v i : ℕ} : i ∈ Xv W v ↔ i < W ∧ v.testBit i = true := by
  simp [Xv]

theorem bitsN_get (W v i : ℕ) : (bitsN W v)[i]? = if i < W then some (v.testBit i) else none := by
  unfold bitsN
  split_ifs with h
  · simp [List.getElem?_range h]
  · simp [List.getElem?_range, h]

theorem satFrom_iff (xs : List Bool) : ∀ (w : List Bool) (j : ℕ),
    satFrom xs j w ↔ ∀ i, w.getD i false = true → xs[j + i]? = some true := by
  intro w
  induction w with
  | nil => intro j; simp [satFrom]
  | cons b w ih =>
    intro j
    simp only [satFrom, ih]
    constructor
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => simpa using h0 (by simpa using hi)
      | succ i =>
        have := h1 i (by simpa using hi)
        rwa [show j + (i + 1) = j + 1 + i by omega]
    · intro h
      refine ⟨fun hb => by simpa using h 0 (by simpa using hb), fun i hi => ?_⟩
      have := h (i + 1) (by simpa using hi)
      rwa [show j + (i + 1) = j + 1 + i by omega] at this

theorem mem_setOf {w : List Bool} {i : ℕ} : i ∈ setOf w ↔ w.getD i false = true := by
  unfold setOf
  rw [mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    push_neg at hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc] at h
    simp at h

theorem satFrom_bitsN (W v : ℕ) (w : List Bool) : satFrom (bitsN W v) 0 w ↔ setOf w ⊆ Xv W v := by
  rw [satFrom_iff]
  simp only [zero_add, subset_iff, mem_setOf, mem_Xv, bitsN_get]
  constructor
  · intro h i hi
    have := h i hi
    split_ifs at this with hW
    exact ⟨hW, by simpa using this⟩
  · intro h i hi
    obtain ⟨hW, hb⟩ := h hi
    simp [hW, hb]

theorem holds_iff (W v : ℕ) : ∀ ws : List (List Bool),
    holds (bitsN W v) ws ↔ ∀ r ∈ pairRules ws, r.1 ⊆ Xv W v → r.2 ⊆ Xv W v
  | [] => by simp [holds, pairRules]
  | [a] => by simp [holds, pairRules]
  | a :: b :: rest => by
    simp only [holds, pairRules, List.mem_cons, forall_eq_or_imp, satFrom_bitsN]
    rw [holds_iff W v rest]

theorem holdsT_iff_closed (W v : ℕ) (s : Str) :
    holdsT (bitsN W v) s ↔ Closed (strRules s) W (Xv W v) := by
  unfold holdsT Closed strRules
  rw [holds_iff]
  exact ⟨fun h => ⟨filter_subset _ _, h⟩, fun h => h.2⟩

theorem Xv_injOn (W : ℕ) : Set.InjOn (Xv W) (Set.Iio (2 ^ W)) := by
  intro v hv v' hv' h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · have h1 : i ∈ Xv W v ↔ i ∈ Xv W v' := by rw [h]
    rw [mem_Xv, mem_Xv] at h1
    simpa [hi] using h1
  · have hi' : W ≤ i := by omega
    have p1 : 2 ^ W ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi'
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv p1), Nat.testBit_lt_two_pow (lt_of_lt_of_le hv' p1)]

theorem Xv_image (W : ℕ) : (range (2 ^ W)).image (Xv W) = (range W).powerset := by
  apply Finset.eq_of_subset_of_card_le
  · intro X hX
    obtain ⟨v, _, rfl⟩ := mem_image.1 hX
    exact mem_powerset.2 (filter_subset _ _)
  · rw [card_powerset, card_range, card_image_of_injOn, card_range]
    intro v hv v' hv' h
    exact Xv_injOn W (by simpa using hv) (by simpa using hv') h

theorem Xv_surj {W : ℕ} {X : Finset ℕ} (hX : X ⊆ range W) : ∃ v < 2 ^ W, Xv W v = X := by
  have : X ∈ (range (2 ^ W)).image (Xv W) := by rw [Xv_image]; exact mem_powerset.2 hX
  obtain ⟨v, hv, h⟩ := mem_image.1 this
  exact ⟨v, mem_range.1 hv, h⟩

/-- The signed contribution of the value `v` to column `k`. -/
noncomputable def esgn (s : Str) (W k v : ℕ) : ℤ :=
  if holdsT (bitsN W v) s then (if v.testBit k = true then 1 else -1) else 0

theorem ztok_count (s : Str) (W k v : ℕ) :
    ((ztok s W k v).count yzp : ℤ) - (ztok s W k v).count yzn = esgn s W k v := by
  unfold ztok esgn
  by_cases h1 : holdsT (bitsN W v) s <;> by_cases h2 : v.testBit k = true <;> simp [h1, h2, tokOf]

theorem ztoks_count (s : Str) (W k : ℕ) : ∀ (n v0 : ℕ),
    ((ztoks s W k v0 n).count yzp : ℤ) - (ztoks s W k v0 n).count yzn = ∑ i ∈ range n, esgn s W k (v0 + i) := by
  intro n
  induction n with
  | zero => intro v0; simp [ztoks_zero]
  | succ n ih =>
    intro v0
    rw [ztoks_succ, List.count_append, List.count_append, Finset.sum_range_succ']
    have := ih (v0 + 1)
    have h0 := ztok_count s W k v0
    push_cast
    have e : ∑ i ∈ range n, esgn s W k (v0 + (i + 1)) = ∑ i ∈ range n, esgn s W k (v0 + 1 + i) := by
      apply Finset.sum_congr rfl; intro i _; congr 1; omega
    rw [e, ← this]
    simp only [add_zero] at h0 ⊢
    linarith

theorem esgn_sum (s : Str) (W k : ℕ) (hk : k < W) :
    ∑ v ∈ range (2 ^ W), esgn s W k v = Zsum (strRules s) W k := by
  unfold Zsum
  have hc : closedSets (strRules s) W =
      ((range (2 ^ W)).filter (fun v => Closed (strRules s) W (Xv W v))).image (Xv W) := by
    ext X
    rw [mem_closedSets, mem_image]
    constructor
    · intro hX
      obtain ⟨v, hv, rfl⟩ := Xv_surj hX.1
      exact ⟨v, mem_filter.2 ⟨mem_range.2 hv, hX⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact (mem_filter.1 hv).2
  rw [hc, Finset.sum_image]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    unfold esgn
    rw [holdsT_iff_closed]
    by_cases h : Closed (strRules s) W (Xv W v)
    · simp [h, mem_Xv, hk]
    · simp [h]
  · intro v hv v' hv' h
    have := (mem_filter.1 hv).1
    have := (mem_filter.1 hv').1
    exact Xv_injOn W (by simpa using ‹v ∈ range (2 ^ W)›) (by simpa using ‹v' ∈ range (2 ^ W)›) h

/-- The signed count of the tokens of a column is the column sum. -/
theorem col_count (s : Str) (W k : ℕ) (hk : k < W) :
    ((ztoks s W k 0 (2 ^ W)).count yzp : ℤ) - (ztoks s W k 0 (2 ^ W)).count yzn = Zsum (strRules s) W k := by
  rw [ztoks_count, ← esgn_sum s W k hk]
  simp

end ConjectureMachines.UC
