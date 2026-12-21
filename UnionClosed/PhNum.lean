/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import UnionClosed.PhCol

/-!
# The values of `X` as numbers
-/
namespace ConjectureMachines.UC

/-- The `W` low bits of `v`, little endian. -/
def bitsN (W v : ℕ) : List Bool := (List.range W).map (fun i => v.testBit i)

theorem bitsN_length (W v : ℕ) : (bitsN W v).length = W := by simp [bitsN]

theorem bitsN_zero (v : ℕ) : bitsN 0 v = [] := rfl

theorem bitsN_succ (W v : ℕ) : bitsN (W + 1) v = v.testBit 0 :: bitsN W (v / 2) := by
  unfold bitsN
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.testBit_succ]

theorem bitsN_getD (W v k : ℕ) (hk : k < W) : (bitsN W v).getD k false = v.testBit k := by
  simp [bitsN, List.getD_eq_getElem?_getD, hk]

theorem incBits_bitsN : ∀ (W v : ℕ), v + 1 ≤ 2 ^ W →
    (v + 1 < 2 ^ W → incBits (bitsN W v) = (bitsN W (v + 1), false)) ∧
    (v + 1 = 2 ^ W → incBits (bitsN W v) = (bitsN W 0, true)) := by
  intro W
  induction W with
  | zero =>
    intro v hv
    have : v = 0 := by simp at hv; omega
    subst this
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    simp [bitsN_zero, incBits]
  | succ W ih =>
    intro v hv
    rw [pow_succ] at hv ⊢
    rw [bitsN_succ]
    rcases Nat.even_or_odd' v with ⟨m, rfl | rfl⟩
    · -- v = 2 m
      have h0 : (2 * m).testBit 0 = false := by simp [Nat.testBit_zero]
      have hd : 2 * m / 2 = m := by omega
      have h1 : (2 * m + 1).testBit 0 = true := by simp [Nat.testBit_zero]
      have hd1 : (2 * m + 1) / 2 = m := by omega
      refine ⟨fun h => ?_, fun h => by omega⟩
      rw [bitsN_succ (W) (2 * m + 1), h0, hd, h1, hd1]
      simp [incBits]
    · -- v = 2 m + 1
      have h0 : (2 * m + 1).testBit 0 = true := by simp [Nat.testBit_zero]
      have hd : (2 * m + 1) / 2 = m := by omega
      have h1 : (2 * m + 1 + 1).testBit 0 = false := by simp [Nat.testBit_zero]; omega
      have hd1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have hm : m + 1 ≤ 2 ^ W := by omega
      obtain ⟨ih1, ih2⟩ := ih m hm
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [bitsN_succ W (2 * m + 1 + 1), h1, hd1, h0, hd]
        simp [incBits, ih1 (by omega)]
      · rw [bitsN_succ W 0, h0, hd]
        simp [incBits, ih2 (by omega)] <;> omega

end ConjectureMachines.UC
