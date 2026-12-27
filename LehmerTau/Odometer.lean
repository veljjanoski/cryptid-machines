/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import LehmerTau.GenEngine
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The odometer

A *digit* is a block `0 | 0^e 1^p | 0 | 1^(c+1)` (separator, left part with `e` erased cells and `p` cells left,
hole, right part). A chain of digits stands left of the two zeros and the pile. The engine counts: a carry that
comes into the lowest digit (state `c` on its last cell) refills the empty digits it meets, takes one cell from
the first digit that has one, goes to the far right, adds a cell to the pile and comes back. When every digit is
empty, the carry refills them all and leaves the chain on the left.

`odometer`: from the carry-in with pile `t`, the carry leaves the chain with all digits full and the pile at
`t + val ds`, where `val` is the mixed-radix value of the cells left.
-/
namespace ConjectureMachines.LehmerTau

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- A digit: `e` erased cells and `p` cells left in the left part, `c + 1` cells in the right part. -/
structure Digit where
  e : ℕ
  p : ℕ
  c : ℕ

namespace Digit

/-- The shapes the engine can handle: a right part of one cell, of at least three cells, or of two cells when
the left part is empty. -/
def ok (d : Digit) : Prop := d.c = 0 ∨ 2 ≤ d.c ∨ (d.c = 1 ∧ d.e = 0 ∧ d.p = 0)

def radix (d : Digit) : ℕ := d.e + d.p + 1

/-- The digit with its left part refilled. -/
def full (d : Digit) : Digit := ⟨0, d.e + d.p, d.c⟩

/-- Size of the left part and of the right part minus one. -/
def shape (d : Digit) : ℕ × ℕ := (d.e + d.p, d.c)

theorem full_ok {d : Digit} (h : d.ok) : d.full.ok := by
  rcases h with h | h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h1, rfl, by simp [full, h2, h3]⟩)

theorem full_shape (d : Digit) : d.full.shape = d.shape := by simp [full, shape]

theorem full_radix (d : Digit) : d.full.radix = d.radix := by simp [full, radix]

end Digit

/-- The chain seen from its right end, nearest cell first, in front of `X`. -/
def chainL : List Digit → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], X => X
  | d :: ds, X => rep 1 (d.c + 1) (rep 0 1 (rep 1 d.p (rep 0 (d.e + 1) (chainL ds X))))

/-- A full digit to the right of the head: separator, left part, hole, right part. -/
def blockR (s : ℕ × ℕ) (R : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  rep 0 1 (rep 1 s.1 (rep 0 1 (rep 1 (s.2 + 1) R)))

/-- Full digits to the right of the head; the first of the list is the farthest. -/
def fullR : List (ℕ × ℕ) → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], R => R
  | s :: ss, R => fullR ss (blockR s R)

/-- The mixed-radix value of the cells left in the chain. -/
def val : List Digit → ℕ
  | [] => 0
  | d :: ds => d.p + d.radix * val ds

/-- The product of the radices. -/
def prodR : List Digit → ℕ
  | [] => 1
  | d :: ds => d.radix * prodR ds

/-- The two zeros and the pile at the far right. -/
def bot (t : ℕ) : ListBlank (Fin 2) := rep 0 2 (rep 1 t B0)

theorem chainL_append (l₁ l₂ : List Digit) (X : ListBlank (Fin 2)) :
    chainL (l₁ ++ l₂) X = chainL l₁ (chainL l₂ X) := by
  induction l₁ with
  | nil => rfl
  | cons d l ih => simp only [List.cons_append, chainL, ih]

theorem chainL_head (ds : List Digit) (X : ListBlank (Fin 2)) :
    ∃ Z, chainL ds (rep 1 1 X) = rep 1 1 Z := by
  cases ds with
  | nil => exact ⟨X, rfl⟩
  | cons d ds => exact ⟨rep 1 d.c _, by simp only [chainL]; lb⟩

/-! ## The pieces -/

/-- An empty digit is refilled and the carry goes on. -/
theorem wrapD (d : Digit) (hd : d.ok) (hp : d.p = 0) (Z R : ListBlank (Fin 2)) :
    Run m128 ⟨qc, mkL (chainL [d] (rep 1 1 Z)) R⟩ ⟨qc, mkL (rep 1 1 Z) (blockR d.shape R)⟩ := by
  obtain ⟨e, p, c⟩ := d
  simp only at hp
  subst hp
  simp only [chainL, blockR, Digit.shape]
  rcases hd with h | h | ⟨h1, h2, _⟩
  · simp only at h
    subst h
    exact Run.trans (Run.eq (cfg_lp 1 (by lb) (by lb)))
      (Run.trans (wrap1 e Z R) (Run.eq (cfg_pl 1 (by lb) (by lb))))
  · simp only at h
    obtain ⟨b, rfl⟩ : ∃ b, c = b + 2 := ⟨c - 2, by omega⟩
    exact Run.trans (Run.eq (cfg_lp 1 (by lb) (by lb)))
      (Run.trans (wrap3 e b Z R) (Run.eq (cfg_pl 1 (by lb) (by lb))))
  · simp only at h1 h2
    subst h1 h2
    exact Run.trans (Run.eq (cfg_lp 1 (by lb) (by lb)))
      (Run.trans (wrap2 Z R) (Run.eq (cfg_pl 1 (by lb) (by lb))))

/-- A digit with a cell left loses it; `z0` leaves the digit on the right. -/
theorem decD (e u c : ℕ) (hd : (Digit.mk e (u + 1) c).ok) (Y R : ListBlank (Fin 2)) :
    Run m128 ⟨qc, mkL (chainL [⟨e, u + 1, c⟩] Y) R⟩ ⟨qz0, Tape.mk' (chainL [⟨e + 1, u, c⟩] Y) R⟩ := by
  simp only [chainL]
  rcases hd with h | h | ⟨_, _, h3⟩
  · simp only at h
    subst h
    exact Run.trans (Run.eq (cfg_lp 1 (by lb) (by lb)))
      (Run.trans (dec1 e u Y R) (Run.eq (cfg_pp (by lb) (by lb))))
  · simp only at h
    obtain ⟨b, rfl⟩ : ∃ b, c = b + 2 := ⟨c - 2, by omega⟩
    exact Run.trans (Run.eq (cfg_lp 1 (by lb) (by lb)))
      (Run.trans (dec3 e u b Y R) (Run.eq (cfg_pp (by lb) (by lb))))
  · simp only at h3
    omega

/-- `z0` crosses a full digit. -/
theorem crossD (s : ℕ × ℕ) (Y R : ListBlank (Fin 2)) :
    Run m128 ⟨qz0, Tape.mk' Y (blockR s R)⟩ ⟨qz0, Tape.mk' (chainL [⟨0, s.1, s.2⟩] Y) R⟩ := by
  obtain ⟨a, c⟩ := s
  simp only [chainL, blockR]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Run.trans (Run.eq (cfg_pp (by lb) (by lb)))
      (Run.trans (zc0 c Y R) (Run.eq (cfg_pp (by lb) (by lb))))
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    exact Run.trans (Run.eq (cfg_pp (by lb) (by lb)))
      (Run.trans (zcp a' c Y R) (Run.eq (cfg_pp (by lb) (by lb))))

/-- The far right end: one more cell on the pile, and the carry comes in again. -/
theorem bottom (t : ℕ) (ht : 1 ≤ t) (Z : ListBlank (Fin 2)) :
    Run m128 ⟨qz0, Tape.mk' (rep 1 1 Z) (bot t)⟩ ⟨qc, mkL (rep 1 1 Z) (bot (t + 1))⟩ := by
  simp only [bot]
  obtain rfl | rfl | ⟨t', rfl⟩ : t = 1 ∨ t = 2 ∨ ∃ t', t = t' + 3 := by
    rcases Nat.lt_or_ge t 3 with h | h
    · omega
    · exact Or.inr (Or.inr ⟨t - 3, by omega⟩)
  · exact Run.trans (bottom1 Z) (Run.eq (cfg_pl 1 (by lb) (by lb)))
  · exact Run.trans (bottom2 Z) (Run.eq (cfg_pl 1 (by lb) (by lb)))
  · exact Run.trans (bottom3 t' Z) (Run.eq (cfg_pl 1 (by lb) (by lb)))

/-! ## Several digits -/

/-- The carry refills a row of empty digits. -/
theorem wraps (zs : List Digit) (hok : ∀ z ∈ zs, z.ok) (hz : ∀ z ∈ zs, z.p = 0) (ds : List Digit)
    (X R : ListBlank (Fin 2)) :
    Run m128 ⟨qc, mkL (chainL (zs ++ ds) (rep 1 1 X)) R⟩
      ⟨qc, mkL (chainL ds (rep 1 1 X)) (fullR (zs.map Digit.shape) R)⟩ := by
  induction zs generalizing R with
  | nil => exact Run.refl _
  | cons z zs ih =>
    obtain ⟨Z, hZ⟩ := chainL_head (zs ++ ds) X
    have h1 := wrapD z (hok z (by simp)) (hz z (by simp)) Z R
    have e1 : chainL (z :: zs ++ ds) (rep 1 1 X) = chainL [z] (rep 1 1 Z) := by
      simp only [List.cons_append, chainL, hZ]
    rw [e1]
    refine Run.trans h1 ?_
    rw [← hZ]
    exact ih (fun z' h => hok z' (by simp [h])) (fun z' h => hz z' (by simp [h])) (blockR z.shape R)

/-- `z0` crosses a row of full digits. -/
theorem crosses (ss : List (ℕ × ℕ)) (Y R : ListBlank (Fin 2)) :
    Run m128 ⟨qz0, Tape.mk' Y (fullR ss R)⟩
      ⟨qz0, Tape.mk' (chainL (ss.map fun s => ⟨0, s.1, s.2⟩) Y) R⟩ := by
  induction ss generalizing R with
  | nil => exact Run.refl _
  | cons s ss ih =>
    refine Run.trans (ih (blockR s R)) ?_
    exact crossD s _ R

/-! ## The value -/

theorem val_zeros (zs : List Digit) (hz : ∀ z ∈ zs, z.p = 0) (l : List Digit) :
    val (zs ++ l) = prodR zs * val l := by
  induction zs with
  | nil => simp [prodR]
  | cons z zs ih =>
    have h0 := hz z (by simp)
    simp only [List.cons_append, val, prodR, ih (fun z' h => hz z' (by simp [h])), h0]
    ring

theorem val_fulls (zs : List Digit) (l : List Digit) :
    val (zs.map Digit.full ++ l) + 1 = prodR zs * (val l + 1) := by
  induction zs with
  | nil => simp [prodR]
  | cons z zs ih =>
    simp only [List.map_cons, List.cons_append, val, prodR, Digit.full_radix]
    have : (z.full).p + 1 = z.radix := by simp [Digit.full, Digit.radix]
    calc (z.full).p + z.radix * val (zs.map Digit.full ++ l) + 1
        = z.radix * (val (zs.map Digit.full ++ l) + 1) := by rw [Nat.mul_add, ← this]; ring
      _ = z.radix * prodR zs * (val l + 1) := by rw [ih]; ring

theorem val_all_zero (ds : List Digit) (hz : ∀ z ∈ ds, z.p = 0) : val ds = 0 := by
  have := val_zeros ds hz []
  simpa [val] using this

/-- Either every digit is empty, or there is a first digit with a cell left. -/
theorem split_zeros (ds : List Digit) :
    (∀ z ∈ ds, z.p = 0) ∨ ∃ zs e u c rest, ds = zs ++ ⟨e, u + 1, c⟩ :: rest ∧ ∀ z ∈ zs, z.p = 0 := by
  induction ds with
  | nil => exact Or.inl (by simp)
  | cons d ds ih =>
    obtain ⟨e, p, c⟩ := d
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rcases ih with h | ⟨zs, e', u, c', rest, rfl, hz⟩
      · exact Or.inl (by simpa using h)
      · exact Or.inr ⟨⟨e, 0, c⟩ :: zs, e', u, c', rest, rfl, by simpa using hz⟩
    · obtain ⟨u, rfl⟩ : ∃ u, p = u + 1 := ⟨p - 1, by omega⟩
      exact Or.inr ⟨[], e, u, c, ds, rfl, by simp⟩

/-! ## One tick and the whole count -/

/-- One tick: the first digit with a cell left loses it, the digits before it are full again, the pile has one
more cell. -/
theorem tick (zs : List Digit) (e u c : ℕ) (rest : List Digit) (hok : ∀ z ∈ zs ++ ⟨e, u + 1, c⟩ :: rest, z.ok)
    (hz : ∀ z ∈ zs, z.p = 0) (X : ListBlank (Fin 2)) (t : ℕ) (ht : 1 ≤ t) :
    Run m128 ⟨qc, mkL (chainL (zs ++ ⟨e, u + 1, c⟩ :: rest) (rep 1 1 X)) (bot t)⟩
      ⟨qc, mkL (chainL (zs.map Digit.full ++ ⟨e + 1, u, c⟩ :: rest) (rep 1 1 X)) (bot (t + 1))⟩ := by
  refine Run.trans (wraps zs (fun z h => hok z (by simp [h])) hz _ X (bot t)) ?_
  have hd : (Digit.mk e (u + 1) c).ok := hok _ (by simp)
  have h2 := decD e u c hd (chainL rest (rep 1 1 X)) (fullR (zs.map Digit.shape) (bot t))
  refine Run.trans h2 ?_
  have h3 := crosses (zs.map Digit.shape) (chainL (⟨e + 1, u, c⟩ :: rest) (rep 1 1 X)) (bot t)
  refine Run.trans h3 ?_
  have e3 : chainL ((zs.map Digit.shape).map fun s => (⟨0, s.1, s.2⟩ : Digit))
      (chainL (⟨e + 1, u, c⟩ :: rest) (rep 1 1 X))
      = chainL (zs.map Digit.full ++ ⟨e + 1, u, c⟩ :: rest) (rep 1 1 X) := by
    rw [chainL_append, List.map_map]
    rfl
  rw [e3]
  obtain ⟨Z, hZ⟩ := chainL_head (zs.map Digit.full ++ ⟨e + 1, u, c⟩ :: rest) X
  rw [hZ]
  exact bottom t ht Z

/-- **The odometer.** From the carry-in, the engine adds `val ds` cells to the pile; then the carry leaves the
chain on the left and every digit is full. -/
theorem odometer (N : ℕ) : ∀ (ds : List Digit) (t : ℕ), val ds = N → (∀ z ∈ ds, z.ok) → 1 ≤ t →
    ∀ X : ListBlank (Fin 2),
    Run m128 ⟨qc, mkL (chainL ds (rep 1 1 X)) (bot t)⟩
      ⟨qc, mkL (rep 1 1 X) (fullR (ds.map Digit.shape) (bot (t + N)))⟩ := by
  induction N with
  | zero =>
    intro ds t hv hok _ X
    rcases split_zeros ds with hz | ⟨zs, e, u, c, rest, rfl, hz⟩
    · have h := wraps ds hok hz [] X (bot t)
      simpa [chainL] using h
    · rw [val_zeros zs hz] at hv
      simp only [val] at hv
      have hpos : 0 < prodR zs := by
        clear hv hok hz
        induction zs with
        | nil => simp [prodR]
        | cons z zs ih => simp only [prodR, Digit.radix]; positivity
      rcases Nat.mul_eq_zero.mp hv with h | h
      · omega
      · omega
  | succ N ih =>
    intro ds t hv hok ht X
    rcases split_zeros ds with hz | ⟨zs, e, u, c, rest, rfl, hz⟩
    · rw [val_all_zero ds hz] at hv
      omega
    · refine Run.trans (tick zs e u c rest hok hz X t ht) ?_
      have hv' : val (zs.map Digit.full ++ ⟨e + 1, u, c⟩ :: rest) = N := by
        have h1 := val_fulls zs (⟨e + 1, u, c⟩ :: rest)
        rw [val_zeros zs hz] at hv
        simp only [val, Digit.radix] at h1 hv
        have h2 : prodR zs * (u + (e + 1 + u + 1) * val rest + 1)
            = prodR zs * (u + 1 + (e + (u + 1) + 1) * val rest) := by
          congr 1
          ring
        omega
      have hok' : ∀ z ∈ zs.map Digit.full ++ ⟨e + 1, u, c⟩ :: rest, z.ok := by
        intro z hzm
        rcases List.mem_append.mp hzm with h | h
        · obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp h
          exact Digit.full_ok (hok z0 (by simp [hz0]))
        · rcases List.mem_cons.mp h with rfl | h
          · have := hok ⟨e, u + 1, c⟩ (by simp)
            rcases this with h | h | ⟨_, _, h3⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · simp only at h3; omega
          · exact hok z (by simp [h])
      have h := ih _ (t + 1) hv' hok' (by omega) X
      have es : (zs.map Digit.full ++ ⟨e + 1, u, c⟩ :: rest).map Digit.shape
          = (zs ++ ⟨e, u + 1, c⟩ :: rest).map Digit.shape := by
        simp only [List.map_append, List.map_map, List.map_cons]
        congr 1
        · exact List.map_congr_left fun z _ => Digit.full_shape z
        · congr 1
          simp only [Digit.shape]
          congr 1
          omega
      rw [es, show t + 1 + N = t + (N + 1) by omega] at h
      exact h

end ConjectureMachines.LehmerTau
