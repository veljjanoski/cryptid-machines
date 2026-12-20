import Cubes114.Seed

namespace Cubes114
open ConjectureMachines
open StateTransition

theorem R12.toList_inj {a b : R12} (h : a.toList = b.toList) : a = b := by
  cases a; cases b
  simp [R12.toList] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  subst_vars; rfl

theorem loader : RReach (66, 11, R0) (376, 11, { R0 with J := 114 }) := by
  have h : (runR 158 (66, 11, R0)).map (fun x => (x.1.val, x.2.1, x.2.2.toList)) =
      some (376, 11, ({ R0 with J := 114 } : R12).toList) := by decide +kernel
  apply runR_sound (n := 158)
  cases e : runR 158 (66, 11, R0) with
  | none => simp [e] at h
  | some x =>
    obtain ⟨a, b, c⟩ := x
    simp [e] at h
    obtain ⟨h1, h2, h3⟩ := h
    have : a = 376 := Fin.ext (by simpa using h1)
    subst this; subst h2
    rw [R12.toList_inj h3]

theorem start : RReach (66, 11, R0) (415, 8, Rp 0 0) := by
  obtain ⟨r2, hr2, e2⟩ : ∃ r2, RReach (66, 11, R0) (415, 8, r2) ∧ r2 = Rp 0 0 :=
    ⟨_, loader.trans' ((ch15 _).trans' ((clr_296 _).trans' (ch13 _))), by simp [Rp, R0]⟩
  subst e2
  exact hr2

end Cubes114
