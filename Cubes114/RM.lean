import Cubes114.Sites

/-! # The register machine of the 512-state table and its simulation by the table -/

namespace Cubes114
open ConjectureMachines
open StateTransition

/-- a register-machine configuration: the state, the cursor register, the twelve registers -/
abbrev RCfg := Fin 513 × ℕ × R12

/-- one gadget of the machine, as a register-machine step -/
def RStep (a b : RCfg) : Prop := ∃ σ, siteOf a.1 = some σ ∧ σ.next a.2.1 a.2.2 = some b

/-- the tape of a register-machine configuration -/
def RCfg.cfg (a : RCfg) : Cfg 513 2 := ⟨a.1, layAt a.2.1 a.2.2.toList⟩

theorem siteOf_ok {s : Fin 513} {σ : Site 513} (h : siteOf s = some σ) : σ.ok M s :=
  sites_ok s σ (by simp [h])

/-- every register-machine step is carried out by the table -/
theorem rstep_sim {a b : RCfg} (h : RStep a b) : Reaches (step M) a.cfg b.cfg := by
  obtain ⟨σ, hσ, hn⟩ := h
  exact Site.sim M a.1 σ a.2.1 a.2.2 b.1 b.2.1 b.2.2 (siteOf_ok hσ) hn

/-- many register-machine steps -/
theorem rreach_sim {a b : RCfg} (h : Relation.ReflTransGen RStep a b) : Reaches (step M) a.cfg b.cfg := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Reaches.trans' ih (rstep_sim hs)

end Cubes114
