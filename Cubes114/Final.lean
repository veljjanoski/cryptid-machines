import Cubes114.Enum

namespace Cubes114
open ConjectureMachines
open StateTransition

theorem Hit.symm {p q s : ℕ} (h : Hit p q s) : Hit q p s := by
  unfold Hit at *
  rcases h with h | h
  · left; omega
  · right; omega

theorem run_reaches : ∀ (n : ℕ) (c : Cfg 513 2), run M n = some c → Reaches (step M) init c := by
  intro n
  induction n with
  | zero =>
    intro c h
    simp only [run, Function.iterate_zero, id, Option.some.injEq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro c h
    have e : run M (n + 1) = (run M n).bind (step M) := by
      simp only [run, Function.iterate_succ_apply']
    rw [e] at h
    cases hn : run M n with
    | none => simp [hn] at h
    | some c0 =>
      rw [hn] at h
      exact Relation.ReflTransGen.tail (ih c0 hn) (by simpa using h)

theorem hit_stuck (r : R12) : step M (RCfg.cfg (512, 8, r)) = none := by
  have : ∀ a : Fin 2, M.transition 512 a = none := by decide +kernel
  simp [step, RCfg.cfg, this]

/-- a solution makes the machine halt -/
theorem halts_of_sol (h : ∃ p q s : ℕ, Hit p q s) : Halts M := by
  obtain ⟨p, q, s, hs⟩ := h
  have : ∃ p q s : ℕ, q ≤ p ∧ Hit p q s := by
    by_cases hq : q ≤ p
    · exact ⟨p, q, s, hq, hs⟩
    · exact ⟨q, p, s, by omega, hs.symm⟩
  obtain ⟨p, q, s, hq, hs⟩ := this
  obtain ⟨r', hr'⟩ := rm_hit p q s hq hs
  have h1 := run_reaches 37 _ seed
  have h2 := rreach_sim hr'
  have hh : (StateTransition.eval (step M) init).Dom := by
    apply Part.dom_iff_mem.2
    refine ⟨RCfg.cfg (512, 8, r'), mem_eval'.2 ⟨?_, hit_stuck r'⟩⟩
    exact Relation.ReflTransGen.trans h1 (rreach_sim hr')
  exact hh

end Cubes114
