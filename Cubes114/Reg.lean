import Cubes114.Tape5

/-! # The register layer: twelve registers, a cursor, and the gadget sites -/

namespace Cubes114
open ConjectureMachines
open StateTransition

/-- the twelve registers, in tape order -/
structure R12 where
  QL : ℕ
  QE : ℕ
  Ta : ℕ
  QV : ℕ
  PT : ℕ
  Tb : ℕ
  E : ℕ
  F : ℕ
  D : ℕ
  V : ℕ
  Tc : ℕ
  J : ℕ

namespace R12

def toList (r : R12) : List ℕ := [r.QL, r.QE, r.Ta, r.QV, r.PT, r.Tb, r.E, r.F, r.D, r.V, r.Tc, r.J]

def get (r : R12) : ℕ → ℕ
  | 0 => r.QL | 1 => r.QE | 2 => r.Ta | 3 => r.QV | 4 => r.PT | 5 => r.Tb
  | 6 => r.E | 7 => r.F | 8 => r.D | 9 => r.V | 10 => r.Tc | 11 => r.J | _ => 0

def set (r : R12) : ℕ → ℕ → R12
  | 0, a => { r with QL := a } | 1, a => { r with QE := a } | 2, a => { r with Ta := a }
  | 3, a => { r with QV := a } | 4, a => { r with PT := a } | 5, a => { r with Tb := a }
  | 6, a => { r with E := a } | 7, a => { r with F := a } | 8, a => { r with D := a }
  | 9, a => { r with V := a } | 10, a => { r with Tc := a } | 11, a => { r with J := a }
  | _, _ => r

end R12

theorem c12 {c : ℕ} (h : c < 12) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 := by
  omega

/-- split a cursor below 12 into its twelve values -/
macro "cases12 " h:ident : tactic =>
  `(tactic| (rcases c12 $h with e | e | e | e | e | e | e | e | e | e | e | e <;> subst_vars))

/-- the tape for cursor `c` over the register list `l` -/
def layAt (c : ℕ) (l : List ℕ) : Tape (Fin 2) := lay (l.take c).reverse (l.drop c)

section bridge
open R12

theorem lay_get (r : R12) {c : ℕ} (hc : c < 12) :
    layAt c r.toList = lay (r.toList.take c).reverse (r.get c :: r.toList.drop (c + 1)) := by
  unfold layAt
  cases12 hc <;> rfl

theorem lay_succ (r : R12) {c : ℕ} (hc : c < 12) :
    layAt (c + 1) r.toList = lay (r.get c :: (r.toList.take c).reverse) (r.toList.drop (c + 1)) := by
  unfold layAt
  cases12 hc <;> rfl

theorem take_set (r : R12) {c : ℕ} (hc : c < 12) (a : ℕ) :
    (r.set c a).toList.take c = r.toList.take c := by
  cases12 hc <;> rfl

theorem drop_set (r : R12) {c : ℕ} (hc : c < 12) (a : ℕ) :
    (r.set c a).toList.drop (c + 1) = r.toList.drop (c + 1) := by
  cases12 hc <;> rfl

theorem lay_set (r : R12) {c : ℕ} (hc : c < 12) (a : ℕ) :
    layAt c (r.set c a).toList = lay (r.toList.take c).reverse (a :: r.toList.drop (c + 1)) := by
  rw [lay_get _ hc, take_set _ hc, drop_set _ hc]
  have : (r.set c a).get c = a := by cases12 hc <;> rfl
  rw [this]

theorem lay_get2 (r : R12) {c : ℕ} (hc : c + 1 < 12) :
    layAt c r.toList = lay (r.toList.take c).reverse (r.get c :: r.get (c + 1) :: r.toList.drop (c + 2)) := by
  unfold layAt
  have : c < 12 := by omega
  cases12 this <;> first | rfl | omega

theorem lay_set2 (r : R12) {c : ℕ} (hc : c + 1 < 12) (a b : ℕ) :
    layAt c ((r.set c a).set (c + 1) b).toList =
      lay (r.toList.take c).reverse (a :: b :: r.toList.drop (c + 2)) := by
  unfold layAt
  have : c < 12 := by omega
  cases12 this <;> first | rfl | omega

/-- the cursor one register to the right of `c`, for a transfer to the left -/
theorem lay_get2L (r : R12) {c : ℕ} (hc : c + 1 < 12) :
    layAt (c + 1) r.toList =
      lay (r.get c :: (r.toList.take c).reverse) (r.get (c + 1) :: r.toList.drop (c + 2)) := by
  unfold layAt
  have : c < 12 := by omega
  cases12 this <;> first | rfl | omega

theorem lay_set2L (r : R12) {c : ℕ} (hc : c + 1 < 12) (a b : ℕ) :
    layAt (c + 1) ((r.set c a).set (c + 1) b).toList =
      lay (a :: (r.toList.take c).reverse) (b :: r.toList.drop (c + 2)) := by
  unfold layAt
  have : c < 12 := by omega
  cases12 this <;> first | rfl | omega

theorem lay_hopL (r : R12) {c k : ℕ} (hk : k ≤ c) (hc : c < 12) :
    layAt c r.toList =
      lay (((r.toList.take c).reverse.take k) ++ (r.toList.take (c - k)).reverse) (r.toList.drop c) ∧
    layAt (c - k) r.toList =
      lay (r.toList.take (c - k)).reverse (((r.toList.take c).reverse.take k).reverse ++ r.toList.drop c) := by
  unfold layAt
  have hk12 : k < 12 := by omega
  cases12 hc <;> (cases12 hk12) <;> first | omega | exact ⟨rfl, rfl⟩

end bridge

end Cubes114
