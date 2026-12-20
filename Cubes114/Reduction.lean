import Mathlib.Tactic

/-! The reduction: the sum of three integer cubes equals 114 iff the natural-number
search pattern the machine looks for has a hit. Pure mathematics, no machine. -/

namespace Cubes114

/-- What the machine searches: `p^3+q^3 = s^3+114` (phase A) or `s^3 = p^3+q^3+114` (phase B). -/
def Hit (p q s : ℕ) : Prop := p ^ 3 + q ^ 3 = s ^ 3 + 114 ∨ s ^ 3 = p ^ 3 + q ^ 3 + 114

private lemma not_all_nonneg (x y z : ℕ) : (x : ℤ) ^ 3 + y ^ 3 + z ^ 3 ≠ 114 := by
  intro h
  have hx : x ≤ 4 := by
    by_contra hc
    have : 5 ≤ x := by omega
    have : (125 : ℤ) ≤ (x : ℤ) ^ 3 := by
      have : (5 : ℤ) ≤ x := by exact_mod_cast this
      nlinarith [sq_nonneg (x : ℤ)]
    have := pow_nonneg (Int.natCast_nonneg y) 3
    have := pow_nonneg (Int.natCast_nonneg z) 3
    linarith
  have hy : y ≤ 4 := by
    by_contra hc
    have : 5 ≤ y := by omega
    have : (125 : ℤ) ≤ (y : ℤ) ^ 3 := by
      have : (5 : ℤ) ≤ y := by exact_mod_cast this
      nlinarith [sq_nonneg (y : ℤ)]
    have := pow_nonneg (Int.natCast_nonneg x) 3
    have := pow_nonneg (Int.natCast_nonneg z) 3
    linarith
  have hz : z ≤ 4 := by
    by_contra hc
    have : 5 ≤ z := by omega
    have : (125 : ℤ) ≤ (z : ℤ) ^ 3 := by
      have : (5 : ℤ) ≤ z := by exact_mod_cast this
      nlinarith [sq_nonneg (z : ℤ)]
    have := pow_nonneg (Int.natCast_nonneg x) 3
    have := pow_nonneg (Int.natCast_nonneg y) 3
    linarith
  interval_cases x <;> interval_cases y <;> interval_cases z <;> omega

private lemma caseA (x y c : ℕ) (h : (x : ℤ) ^ 3 + y ^ 3 + (-(c : ℤ)) ^ 3 = 114) : Hit x y c := by
  left
  have : (x : ℤ) ^ 3 + y ^ 3 = c ^ 3 + 114 := by
    have : (-(c : ℤ)) ^ 3 = -((c : ℤ) ^ 3) := by ring
    linarith
  exact_mod_cast this

private lemma caseB (a b c : ℕ) (h : (a : ℤ) ^ 3 + (-(b : ℤ)) ^ 3 + (-(c : ℤ)) ^ 3 = 114) : Hit b c a := by
  right
  have : (a : ℤ) ^ 3 = b ^ 3 + c ^ 3 + 114 := by
    have h1 : (-(b : ℤ)) ^ 3 = -((b : ℤ) ^ 3) := by ring
    have h2 : (-(c : ℤ)) ^ 3 = -((c : ℤ) ^ 3) := by ring
    linarith
  exact_mod_cast this

private lemma neg_cube_neg (x : ℤ) (h : x < 0) : x ^ 3 < 0 := by
  have : 0 < -x := by omega
  have : 0 < (-x) ^ 3 := pow_pos this 3
  have e : (-x) ^ 3 = -(x ^ 3) := by ring
  linarith

/-- A natural-number view of an integer that is either `≥ 0` or `< 0`. -/
private lemma sign_cases (x : ℤ) : (∃ n : ℕ, x = n) ∨ (∃ n : ℕ, x = -(n : ℤ) ∧ x < 0) := by
  rcases le_or_gt 0 x with h | h
  · left; exact ⟨x.toNat, by omega⟩
  · right; exact ⟨(-x).toNat, by omega, h⟩

theorem three_cubes_iff :
    (∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = 114) ↔ ∃ p q s : ℕ, Hit p q s := by
  constructor
  · rintro ⟨x, y, z, h⟩
    rcases sign_cases x with ⟨a, rfl⟩ | ⟨a, rfl, hx⟩ <;>
    rcases sign_cases y with ⟨b, rfl⟩ | ⟨b, rfl, hy⟩ <;>
    rcases sign_cases z with ⟨c, rfl⟩ | ⟨c, rfl, hz⟩
    · exact absurd h (not_all_nonneg a b c)
    · -- x, y ≥ 0, z < 0
      exact ⟨a, b, c, caseA a b c h⟩
    · -- x, z ≥ 0, y < 0 : x^3 + z^3 = y'^3 + 114
      refine ⟨a, c, b, caseA a c b ?_⟩; linarith
    · -- x ≥ 0, y, z < 0
      exact ⟨b, c, a, caseB a b c h⟩
    · -- y, z ≥ 0, x < 0
      refine ⟨b, c, a, caseA b c a ?_⟩; linarith
    · -- y ≥ 0, x, z < 0
      refine ⟨a, c, b, caseB b a c ?_⟩; linarith
    · -- z ≥ 0, x, y < 0
      refine ⟨a, b, c, caseB c a b ?_⟩; linarith
    · -- all negative
      have := neg_cube_neg _ hx; have := neg_cube_neg _ hy; have := neg_cube_neg _ hz; linarith
  · rintro ⟨p, q, s, h | h⟩
    · refine ⟨p, q, -(s : ℤ), ?_⟩
      have : (-(s : ℤ)) ^ 3 = -((s : ℤ) ^ 3) := by ring
      have h' : (p : ℤ) ^ 3 + q ^ 3 = s ^ 3 + 114 := by exact_mod_cast h
      linarith
    · refine ⟨s, -(p : ℤ), -(q : ℤ), ?_⟩
      have h1 : (-(p : ℤ)) ^ 3 = -((p : ℤ) ^ 3) := by ring
      have h2 : (-(q : ℤ)) ^ 3 = -((q : ℤ) ^ 3) := by ring
      have h' : (s : ℤ) ^ 3 = p ^ 3 + q ^ 3 + 114 := by exact_mod_cast h
      linarith

end Cubes114
