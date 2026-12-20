import Cubes114.Main1
import Cubes114.Reduction

/-! # The main loop, part 2: one pair (p, q) and the step to the next pair -/

namespace Cubes114
open ConjectureMachines
open StateTransition

/-- the registers when the machine is at `PAIR` for the pair `(p, q)`, `q ≤ p` -/
def Rp (p q : ℕ) : R12 :=
  { QL := p - q, QE := q, Ta := 0, QV := 3 * q ^ 2 + 3 * q + 1, PT := p ^ 3 + q ^ 3, Tb := 0, E := 0, F := 0,
    D := 0, V := 0, Tc := 0, J := 114 }

/-- the next pair of the enumeration -/
def nxt (p q : ℕ) : ℕ × ℕ := if q < p then (p, q + 1) else (p + 1, 0)

/-- phase A, from `PB` with `F = 0`: either the machine reaches `HIT`, or it ends at `SETB` with the registers unchanged -/
theorem phaseA (p q : ℕ) :
    ((∃ s, p ^ 3 + q ^ 3 = s ^ 3 + 114) → ∃ r', RReach (316, 4, Rp p q) (512, 8, r')) ∧
    ((¬ ∃ s, p ^ 3 + q ^ 3 = s ^ 3 + 114) → RReach (316, 4, Rp p q) (59, 7, Rp p q)) := by
  by_cases hge : 114 ≤ p ^ 3 + q ^ 3
  · obtain ⟨r1, hr1, e1⟩ : ∃ r1, RReach (316, 4, Rp p q) (504, 9, r1) ∧
        r1 = { Rp p q with D := p ^ 3 + q ^ 3 - 114 } :=
      ⟨_, (add_316 _ (by simp [Rp])).trans' ((ch2 _).trans' ((ch3a _ (by simp [Rp])).trans'
        ((sub_261_ge _ (by simp [Rp]) (by simp [Rp]; omega)).trans' (ch5 _)))), by simp [Rp]⟩
    subst e1
    obtain ⟨c1, c2⟩ := sloop (p ^ 3 + q ^ 3 - 114) { Rp p q with D := p ^ 3 + q ^ 3 - 114 }
      rfl rfl rfl rfl rfl
    refine ⟨fun ⟨s, hs⟩ => ?_, fun hne => ?_⟩
    · obtain ⟨r', hr'⟩ := c1 ⟨s, by omega⟩
      exact ⟨r', hr1.trans' hr'⟩
    · obtain ⟨V', E', hr'⟩ := c2 (fun ⟨s, hs⟩ => hne ⟨s, by omega⟩)
      obtain ⟨r2, hr2, e2⟩ : ∃ r2, RReach (278, 8, { { Rp p q with D := p ^ 3 + q ^ 3 - 114 } with D := 0, V := V', E := E' })
          (59, 7, r2) ∧ r2 = Rp p q :=
        ⟨_, (clr_278 _).trans' ((clr_174 _).trans' (ch9a _ (by simp [Rp]))), by simp [Rp]⟩
      subst e2
      exact (hr1.trans' hr').trans' hr2
  · have hlt : p ^ 3 + q ^ 3 < 114 := by omega
    refine ⟨fun ⟨s, hs⟩ => absurd hge (by omega), fun _ => ?_⟩
    obtain ⟨r2, hr2, e2⟩ : ∃ r2, RReach (316, 4, Rp p q) (59, 7, r2) ∧ r2 = Rp p q :=
      ⟨_, (add_316 _ (by simp [Rp])).trans' ((ch2 _).trans' ((ch3a _ (by simp [Rp])).trans'
        (sub_261_lt _ (by simp [Rp]) (by simp [Rp]; omega)))), by simp [Rp]⟩
    subst e2
    exact hr2

/-- phase B, from `SETB` (`F = 0`): either `HIT`, or the machine ends at the pair step with the registers unchanged -/
theorem phaseB (p q : ℕ) :
    ((∃ s, s ^ 3 = p ^ 3 + q ^ 3 + 114) → ∃ r', RReach (59, 7, Rp p q) (512, 8, r')) ∧
    ((¬ ∃ s, s ^ 3 = p ^ 3 + q ^ 3 + 114) → RReach (59, 7, Rp p q) (175, 7, Rp p q)) := by
  obtain ⟨r1, hr1, e1⟩ : ∃ r1, RReach (59, 7, Rp p q) (504, 9, r1) ∧
      r1 = { Rp p q with F := 1, D := p ^ 3 + q ^ 3 + 114 } :=
    ⟨_, (ch14 _).trans' ((add_316 _ (by simp [Rp])).trans' ((ch2 _).trans' ((ch3b _ (by simp [Rp])).trans'
      ((add_256 _ (by simp [Rp])).trans' (ch4 _))))), by simp [Rp]⟩
  subst e1
  obtain ⟨c1, c2⟩ := sloop (p ^ 3 + q ^ 3 + 114) { Rp p q with F := 1, D := p ^ 3 + q ^ 3 + 114 }
    rfl rfl rfl rfl rfl
  refine ⟨fun ⟨s, hs⟩ => ?_, fun hne => ?_⟩
  · obtain ⟨r', hr'⟩ := c1 ⟨s, hs⟩
    exact ⟨r', hr1.trans' hr'⟩
  · obtain ⟨V', E', hr'⟩ := c2 (fun ⟨s, hs⟩ => hne ⟨s, hs⟩)
    obtain ⟨r2, hr2, e2⟩ : ∃ r2, RReach (278, 8, { { Rp p q with F := 1, D := p ^ 3 + q ^ 3 + 114 } with D := 0, V := V', E := E' })
        (175, 7, r2) ∧ r2 = Rp p q :=
      ⟨_, (clr_278 _).trans' ((clr_174 _).trans' (ch9b _ (by simp [Rp]))), by simp [Rp]⟩
    subst e2
    exact (hr1.trans' hr').trans' hr2

/-- the step to the next pair, inside a row -/
theorem nextA (p q : ℕ) (hq : q < p) : RReach (175, 7, Rp p q) (415, 8, Rp p (q + 1)) := by
  obtain ⟨r2, hr2, e2⟩ : ∃ r2, RReach (175, 7, Rp p q) (415, 8, r2) ∧ r2 = Rp p (q + 1) :=
    ⟨_, (ch10a _ (by simp [Rp]; omega)).trans' ((add_281 _ (by simp [Rp])).trans'
      ((add_239 _ (by simp [Rp])).trans' (ch11 _))), by
        simp only [Rp, R12.mk.injEq]
        and_intros <;> first | trivial | rfl | omega | ring⟩
  subst e2
  exact hr2

/-- the step to the next row -/
theorem nextB (p : ℕ) : RReach (175, 7, Rp p p) (415, 8, Rp (p + 1) 0) := by
  obtain ⟨r2, hr2, e2⟩ : ∃ r2, RReach (175, 7, Rp p p) (415, 8, r2) ∧ r2 = Rp (p + 1) 0 :=
    ⟨_, (ch10b _ (by simp [Rp])).trans' ((halve_289 _ (by simp [Rp])).trans'
      ((add_114 _ (by simp [Rp])).trans' ((move_176 _).trans' ((ch12 _).trans' ((clr_296 _).trans' (ch13 _)))))), by
        simp only [Rp, R12.mk.injEq]
        have e : (p ^ 3 + p ^ 3) / 2 = p ^ 3 := by omega
        rw [e]
        and_intros <;> first | trivial | rfl | omega | ring⟩
  subst e2
  exact hr2

end Cubes114
