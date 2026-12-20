import Cubes114.Main2

namespace Cubes114
open ConjectureMachines
open StateTransition

/-- all registers zero -/
def R0 : R12 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem view_inj {c c' : Cfg 513 2} (h : view c = view c') : c = c' := by
  obtain ⟨s, ⟨h0, L, R⟩⟩ := c
  obtain ⟨s', ⟨h0', L', R'⟩⟩ := c'
  simp only [view, Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4⟩ := h
  have inj : ∀ {a b : List (Fin 2)}, a.map Fin.val = b.map Fin.val → a = b :=
    fun {a b} h => List.map_injective_iff.mpr Fin.val_injective h
  have := Fin.ext e1
  have := Fin.ext e2
  have := ListBlank.ext (inj e3)
  have := ListBlank.ext (inj e4)
  subst_vars
  rfl

theorem seed : run M 37 = some (RCfg.cfg (66, 11, R0)) := by
  have h : (run M 37).map view = some (view (RCfg.cfg (66, 11, R0))) := by decide +kernel
  cases e : run M 37 with
  | none => simp [e] at h
  | some c =>
    simp [e] at h
    rw [view_inj h]

end Cubes114
