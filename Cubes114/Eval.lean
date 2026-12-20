import Cubes114.RM

/-! # Evaluating the register machine, and counted loops -/

namespace Cubes114
open ConjectureMachines
open StateTransition

/-- many register-machine steps (reflexive-transitive) -/
abbrev RReach (a b : RCfg) : Prop := Relation.ReflTransGen RStep a b

/-- one step as a function -/
def rstepF (a : RCfg) : Option RCfg := (siteOf a.1).bind (fun σ => σ.next a.2.1 a.2.2)

theorem rstepF_sound {a b : RCfg} (h : rstepF a = some b) : RStep a b := by
  unfold rstepF at h
  obtain ⟨σ, hσ, hn⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨σ, hσ, hn⟩

/-- `n` steps as a function -/
def runR : ℕ → RCfg → Option RCfg
  | 0, a => some a
  | n + 1, a => (rstepF a).bind (runR n)

theorem runR_sound : ∀ {n : ℕ} {a b : RCfg}, runR n a = some b → RReach a b
  | 0, a, b, h => by
    simp only [runR, Option.some.injEq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | n + 1, a, b, h => by
    simp only [runR] at h
    obtain ⟨c, hc, hr⟩ := Option.bind_eq_some_iff.mp h
    exact Relation.ReflTransGen.head (rstepF_sound hc) (runR_sound hr)

theorem RReach.trans' {a b c : RCfg} (h1 : RReach a b) (h2 : RReach b c) : RReach a c :=
  Relation.ReflTransGen.trans h1 h2

/-- a counted loop: while the counter is not zero, one pass of the loop applies `g` and lowers the counter by one -/
theorem rloop (l z : Fin 513) (c c' : ℕ) (g : R12 → R12) (cnt : R12 → ℕ)
    (hz : ∀ r, cnt r = 0 → RReach (l, c, r) (z, c', r))
    (hs : ∀ r, cnt r ≠ 0 → RReach (l, c, r) (l, c, g r))
    (hd : ∀ r, cnt r ≠ 0 → cnt (g r) + 1 = cnt r) :
    ∀ (k : ℕ) (r : R12), cnt r = k → RReach (l, c, r) (z, c', g^[k] r) := by
  intro k
  induction k with
  | zero => intro r h; exact hz r h
  | succ k ih =>
    intro r h
    have hne : cnt r ≠ 0 := by omega
    have h1 := hs r hne
    have h2 := ih (g r) (by have := hd r hne; omega)
    rw [Function.iterate_succ_apply]
    exact h1.trans' h2

/-- a counted loop with an invariant `Q` and an exit that changes the registers by `h` -/
theorem rloopQ (l z : Fin 513) (c c' : ℕ) (g h : R12 → R12) (cnt : R12 → ℕ) (Q : R12 → Prop)
    (hz : ∀ r, Q r → cnt r = 0 → RReach (l, c, r) (z, c', h r))
    (hs : ∀ r, Q r → cnt r ≠ 0 → RReach (l, c, r) (l, c, g r))
    (hq : ∀ r, Q r → cnt r ≠ 0 → Q (g r))
    (hd : ∀ r, Q r → cnt r ≠ 0 → cnt (g r) + 1 = cnt r) :
    ∀ (k : ℕ) (r : R12), Q r → cnt r = k → RReach (l, c, r) (z, c', h (g^[k] r)) := by
  intro k
  induction k with
  | zero => intro r hq h0; exact hz r hq h0
  | succ k ih =>
    intro r hqr h
    have hne : cnt r ≠ 0 := by omega
    have h1 := hs r hqr hne
    have h2 := ih (g r) (hq r hqr hne) (by have := hd r hqr hne; omega)
    rw [Function.iterate_succ_apply]
    exact h1.trans' h2

end Cubes114
