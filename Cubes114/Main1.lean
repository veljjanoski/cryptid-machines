import Mathlib.Tactic
import Cubes114.MacroAdd
import Cubes114.MacroMore

/-! # The main loop, part 1: the straight chains and the s-loop -/

namespace Cubes114
open ConjectureMachines
open StateTransition

section chains

theorem ch1 (r : R12) : RReach (415, 8, r) (316, 4, r) := by
  apply runR_sound (n := 1)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

theorem ch2 (r : R12) : RReach (254, 5, r) (160, 7, r) := by
  apply runR_sound (n := 2)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

theorem ch3a (r : R12) (h : r.F = 0) : RReach (160, 7, r) (261, 7, r) := by
  apply runR_sound (n := 1)
  simp [runR, rstepF, Site.next, R12.get, R12.set, h]

theorem ch3b (r : R12) (h : r.F ≠ 0) : RReach (160, 7, r) (256, 7, r) := by
  apply runR_sound (n := 1)
  simp [runR, rstepF, Site.next, R12.get, R12.set, h]

theorem ch4 (r : R12) : RReach (306, 10, r) (504, 9, r) := by
  apply runR_sound (n := 2)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

theorem ch5 (r : R12) : RReach (171, 10, r) (504, 9, r) := by
  apply runR_sound (n := 1)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

theorem ch6 (r : R12) : RReach (504, 9, r) (161, 8, { r with V := r.V + 1, E := r.E + 1 }) := by
  apply runR_sound (n := 5)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

theorem ch7a (r : R12) (h : r.D = 0) : RReach (161, 8, r) (512, 8, r) := by
  apply runR_sound (n := 1)
  simp [runR, rstepF, Site.next, R12.get, R12.set, h]

theorem ch7b (r : R12) (h : r.D ≠ 0) : RReach (161, 8, r) (267, 8, r) := by
  apply runR_sound (n := 1)
  simp [runR, rstepF, Site.next, R12.get, R12.set, h]

theorem ch8 (r : R12) : RReach (275, 5, r) (161, 8, { r with E := r.E + 1 }) := by
  apply runR_sound (n := 4)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

theorem ch9a (r : R12) (h : r.F = 0) : RReach (279, 6, r) (59, 7, r) := by
  apply runR_sound (n := 2)
  simp [runR, rstepF, Site.next, R12.get, R12.set, h]

theorem ch9b (r : R12) (h : r.F ≠ 0) : RReach (279, 6, r) (175, 7, { r with F := r.F - 1 }) := by
  apply runR_sound (n := 2)
  simp [runR, rstepF, Site.next, R12.get, R12.set, h]

theorem ch10a (r : R12) (h : r.QL ≠ 0) :
    RReach (175, 7, r) (281, 0, { r with QL := r.QL - 1, QE := r.QE + 1 }) := by
  apply runR_sound (n := 2)
  simp [runR, rstepF, Site.next, R12.get, R12.set, h]

theorem ch10b (r : R12) (h : r.QL = 0) : RReach (175, 7, r) (289, 0, r) := by
  apply runR_sound (n := 2)
  simp [runR, rstepF, Site.next, R12.get, R12.set, h]

theorem ch11 (r : R12) : RReach (307, 2, r) (415, 8, r) := by
  apply runR_sound (n := 7)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

theorem ch12 (r : R12) : RReach (177, 1, r) (296, 0, { r with QL := r.QL + 1 }) := by
  apply runR_sound (n := 2)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

theorem ch13 (r : R12) : RReach (57, 3, r) (415, 8, { r with QV := r.QV + 1 }) := by
  apply runR_sound (n := 6)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

theorem ch14 (r : R12) : RReach (59, 7, r) (316, 4, { r with F := r.F + 1 }) := by
  apply runR_sound (n := 2)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

theorem ch15 (r : R12) : RReach (376, 11, r) (296, 0, r) := by
  apply runR_sound (n := 1)
  simp [runR, rstepF, Site.next, R12.get, R12.set]

end chains

/-- the s-loop, entered at the test `D = 0`: `D = T - s³`, `V = (s+1)³ - s³`, `E = s + 1` -/
theorem loop_inv : ∀ (n : ℕ) (T s : ℕ) (r : R12), r.D = n → r.D + s ^ 3 = T → r.V = 3 * s ^ 2 + 3 * s + 1 →
    r.E = s + 1 → r.Tb = 0 → r.Tc = 0 →
    ((∃ s', s ≤ s' ∧ s' ^ 3 = T) → ∃ r', RReach (161, 8, r) (512, 8, r')) ∧
    ((¬ ∃ s', s ≤ s' ∧ s' ^ 3 = T) → ∃ V' E', RReach (161, 8, r) (278, 8, { r with D := 0, V := V', E := E' })) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T s r hn hD hV hE hTb hTc
    by_cases h0 : r.D = 0
    · have h1 := ch7a r h0
      refine ⟨fun _ => ⟨r, h1⟩, fun hne => ?_⟩
      exact absurd ⟨s, le_refl _, by omega⟩ hne
    · have h1 := ch7b r h0
      have hs3 : s ^ 3 < T := by omega
      by_cases hle : r.V ≤ r.D
      · have h2 := sub_267_ge r hTc hle
        have h3 := add_182 { r with D := r.D - r.V } hTb
        have h4 := ch8 { r with D := r.D - r.V, V := r.V + 6 * r.E }
        have hall : RReach (161, 8, r) (161, 8,
            { r with D := r.D - r.V, V := r.V + 6 * r.E, E := r.E + 1 }) :=
          ((h1.trans' h2).trans' h3).trans' h4
        have cube : (s + 1) ^ 3 = s ^ 3 + (3 * s ^ 2 + 3 * s + 1) := by ring
        have hV1 : 1 ≤ r.V := by omega
        obtain ⟨c1, c2⟩ := ih (r.D - r.V) (by omega) T (s + 1)
          { r with D := r.D - r.V, V := r.V + 6 * r.E, E := r.E + 1 } rfl
          (by (try dsimp only); rw [cube]; omega)
          (by (try dsimp only); rw [hV, hE]; ring)
          (by (try dsimp only); omega) hTb hTc
        refine ⟨fun hex => ?_, fun hne => ?_⟩
        · obtain ⟨s', hs', hs'3⟩ := hex
          have hne : s' ≠ s := by
            intro heq; subst heq; omega
          obtain ⟨r', hr'⟩ := c1 ⟨s', by omega, hs'3⟩
          exact ⟨r', hall.trans' hr'⟩
        · obtain ⟨V', E', hr'⟩ := c2 (fun ⟨s', hs', hs'3⟩ => hne ⟨s', by omega, hs'3⟩)
          exact ⟨V', E', by
            have := hall.trans' hr'
            convert this using 3⟩
      · have hlt : r.D < r.V := by omega
        have h2 := sub_267_lt r hTc hlt
        have cube : (s + 1) ^ 3 = s ^ 3 + (3 * s ^ 2 + 3 * s + 1) := by ring
        refine ⟨fun hex => ?_, fun _ => ⟨r.V, r.E, ?_⟩⟩
        · exfalso
          obtain ⟨s', hs', hs'3⟩ := hex
          rcases Nat.eq_or_lt_of_le hs' with heq | hlt'
          · subst heq; omega
          · have : (s + 1) ^ 3 ≤ s' ^ 3 := Nat.pow_le_pow_left hlt' 3
            omega
        · have := h1.trans' h2
          convert this using 3

/-- the s-loop from its entry `SL`: `D = T`, `V = E = 0` -/
theorem sloop (T : ℕ) (r : R12) (hD : r.D = T) (hV : r.V = 0) (hE : r.E = 0) (hTb : r.Tb = 0) (hTc : r.Tc = 0) :
    ((∃ s, s ^ 3 = T) → ∃ r', RReach (504, 9, r) (512, 8, r')) ∧
    ((¬ ∃ s, s ^ 3 = T) → ∃ V' E', RReach (504, 9, r) (278, 8, { r with D := 0, V := V', E := E' })) := by
  have h6 := ch6 r
  obtain ⟨c1, c2⟩ := loop_inv r.D T 0 { r with V := r.V + 1, E := r.E + 1 } rfl
    (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) hTb hTc
  refine ⟨fun ⟨s, hs⟩ => ?_, fun hne => ?_⟩
  · obtain ⟨r', hr'⟩ := c1 ⟨s, Nat.zero_le _, hs⟩
    exact ⟨r', h6.trans' hr'⟩
  · obtain ⟨V', E', hr'⟩ := c2 (fun ⟨s, _, hs⟩ => hne ⟨s, hs⟩)
    exact ⟨V', E', by
      have := h6.trans' hr'
      convert this using 3⟩

end Cubes114
