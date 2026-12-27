/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.Odometer

/-!
# One run of the engine

A *run* starts in `z0` somewhere inside the chain, all digits full: `z0` goes to the far right, the pile gets one
cell, and the odometer counts down from the full state. In total the pile grows by the product of the radices,
and the carry leaves the chain on the left with all digits full again (`cycle`).
-/
namespace ConjectureMachines.LehmerTau

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The full digit of a shape: left part `s.1`, right part `s.2 + 1`. -/
def fd (s : ℕ × ℕ) : Digit := ⟨0, s.1, s.2⟩

/-- The shapes the engine can handle. -/
def okS (s : ℕ × ℕ) : Prop := s.2 = 0 ∨ 2 ≤ s.2 ∨ (s.2 = 1 ∧ s.1 = 0)

/-- The product of the radices of a list of shapes. -/
def prodS : List (ℕ × ℕ) → ℕ
  | [] => 1
  | s :: ss => (s.1 + 1) * prodS ss

theorem fd_ok {s : ℕ × ℕ} (h : okS s) : (fd s).ok := by
  rcases h with h | h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h1, rfl, h2⟩)

theorem fd_shape (s : ℕ × ℕ) : (fd s).shape = s := by simp [fd, Digit.shape]

theorem map_fd_shape (ss : List (ℕ × ℕ)) : (ss.map fd).map Digit.shape = ss := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ss]
  exact List.map_congr_left fun s _ => fd_shape s

theorem val_fd (ss : List (ℕ × ℕ)) : val (ss.map fd) + 1 = prodS ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, val, prodS, fd, Digit.radix]
    rw [← ih]
    ring

theorem prodS_append (l₁ l₂ : List (ℕ × ℕ)) : prodS (l₁ ++ l₂) = prodS l₁ * prodS l₂ := by
  induction l₁ with
  | nil => simp [prodS]
  | cons s l ih => simp only [List.cons_append, prodS, ih]; ring

theorem fullR_append (l₁ l₂ : List (ℕ × ℕ)) (R : ListBlank (Fin 2)) :
    fullR (l₁ ++ l₂) R = fullR l₂ (fullR l₁ R) := by
  induction l₁ generalizing R with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, fullR, ih]

/-- `z0` goes from inside the chain to the far right; the pile gets a cell; the carry comes in. -/
theorem trip (ss : List (ℕ × ℕ)) (Y : ListBlank (Fin 2)) (t : ℕ) (ht : 1 ≤ t)
    (hY : ∃ Z, chainL (ss.map fd) Y = rep 1 1 Z) :
    Run m128 ⟨qz0, Tape.mk' Y (fullR ss (bot t))⟩ ⟨qc, mkL (chainL (ss.map fd) Y) (bot (t + 1))⟩ := by
  refine Run.trans (crosses ss Y (bot t)) ?_
  obtain ⟨Z, hZ⟩ := hY
  have e : (ss.map fun s => (⟨0, s.1, s.2⟩ : Digit)) = ss.map fd := rfl
  rw [e, hZ]
  exact bottom t ht Z

/-- **One run.** `ss` are the digits right of `z0`, `us` the digits left of it (all full). -/
theorem cycle (ss us : List (ℕ × ℕ)) (hok : ∀ s ∈ ss ++ us, okS s) (t : ℕ) (ht : 1 ≤ t)
    (X : ListBlank (Fin 2)) :
    Run m128 ⟨qz0, Tape.mk' (chainL (us.map fd) (rep 1 1 X)) (fullR ss (bot t))⟩
      ⟨qc, mkL (rep 1 1 X) (fullR (ss ++ us) (bot (t + prodS (ss ++ us))))⟩ := by
  have hc : chainL (ss.map fd) (chainL (us.map fd) (rep 1 1 X)) = chainL ((ss ++ us).map fd) (rep 1 1 X) := by
    rw [List.map_append, chainL_append]
  refine Run.trans (trip ss _ t ht ?_) ?_
  · rw [hc]
    exact chainL_head _ X
  · rw [hc]
    have hv := val_fd (ss ++ us)
    have h := odometer (prodS (ss ++ us) - 1) ((ss ++ us).map fd) (t + 1) (by omega)
      (fun z hz => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
        exact fd_ok (hok s hs)) (by omega) X
    rw [map_fd_shape, show t + 1 + (prodS (ss ++ us) - 1) = t + prodS (ss ++ us) by omega] at h
    exact h

end ConjectureMachines.LehmerTau
