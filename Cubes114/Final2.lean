import Cubes114.Final

namespace Cubes114
open ConjectureMachines
open StateTransition

/-- the register-machine configurations at `PAIR`, as machine configurations -/
def Acfg (n : ℕ) : Cfg 513 2 := RCfg.cfg (415, 8, Rp (pq n).1 (pq n).2)

theorem first_step (hno : ¬ ∃ p q s : ℕ, Hit p q s) (n : ℕ) :
    ∃ c', step M (Acfg n) = some c' ∧ Reaches (step M) c' (Acfg (n + 1)) := by
  have hn : ¬ ∃ s, Hit (pq n).1 (pq n).2 s := fun ⟨s, hs⟩ => hno ⟨_, _, s, hs⟩
  have h1 := rreach_sim (ch1 (Rp (pq n).1 (pq n).2))
  have h2 := rreach_sim (pair_next' _ _ (pq_le n) hn)
  have hne : Acfg n ≠ RCfg.cfg (316, 4, Rp (pq n).1 (pq n).2) := by
    intro h
    have := congrArg (fun c : Cfg 513 2 => c.state.val) h
    simp [Acfg, RCfg.cfg] at this
  rcases Relation.ReflTransGen.cases_head h1 with h | ⟨c, hc, hr⟩
  · exact absurd h hne
  · refine ⟨c, ?_, ?_⟩
    · simpa [Acfg] using hc
    · have e : (RCfg.cfg (415, 8, Rp (nxt (pq n).1 (pq n).2).1 (nxt (pq n).1 (pq n).2).2)) = Acfg (n + 1) := by
        simp [Acfg, pq]
      rw [← e]
      exact Relation.ReflTransGen.trans hr h2

theorem reaches_A0 : Reaches (step M) init (Acfg 0) := by
  have h1 := run_reaches 37 _ seed
  have h2 := rreach_sim start
  exact Relation.ReflTransGen.trans h1 h2

/-- no solution: the machine does not halt -/
theorem not_halts_of_no_sol (hno : ¬ ∃ p q s : ℕ, Hit p q s) : ¬ Halts M := by
  intro hh
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 hh
  have key : ∀ c, b ∈ StateTransition.eval (step M) c → ∀ n, ¬ Reaches (step M) c (Acfg n) := by
    intro c hc
    refine evalInduction' (C := fun c => ∀ n, ¬ Reaches (step M) c (Acfg n)) hc ?_
    intro a _ IH n hr
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c', hc', hr'⟩
    · -- a = Acfg n
      obtain ⟨c'', hs, hr''⟩ := first_step hno n
      subst h
      exact IH c'' hs (n + 1) hr''
    · exact IH c' (by simpa using hc') n hr'
  exact key init hb 0 reaches_A0

end Cubes114
