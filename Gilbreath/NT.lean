/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Mathlib.NumberTheory.PrimeCounting

/-!
# Gilbreath's conjecture and the diagonal of the triangle

`tri 0` is the sequence of the primes and `tri (k + 1) n = |tri k (n + 1) - tri k n|`. Gilbreath's
conjecture says `tri k 0 = 1` for all `k ≥ 1`.

The machine keeps the last entries of the rows `1, …, n` of the triangle on the primes `p 0, …, p n`
(`diag n`). When the next prime comes, the new diagonal is `ext g (diag n)` with `g` the new gap
(`diag_succ`). Its last entry is `tri (n + 1) 0`, which is odd (`tri_zero_odd`), so never `0`.
-/
namespace ConjectureMachines.Gilbreath

open Nat

/-- The `k`-th prime, counted from `p 0 = 2`. -/
noncomputable abbrev p (k : ℕ) : ℕ := nth Nat.Prime k

/-- The triangle of absolute differences of the primes. -/
noncomputable def tri : ℕ → ℕ → ℕ
  | 0, n => p n
  | k + 1, n => (tri k (n + 1) - tri k n) + (tri k n - tri k (n + 1))

/-- Gilbreath's conjecture: every row after the primes starts with `1`. -/
def GilbreathConjecture : Prop := ∀ k, 1 ≤ k → tri k 0 = 1

theorem tri_zero (n : ℕ) : tri 0 n = p n := rfl

theorem tri_succ (k n : ℕ) : tri (k + 1) n = (tri k (n + 1) - tri k n) + (tri k n - tri k (n + 1)) := rfl

theorem p_strictMono : StrictMono p := nth_strictMono infinite_setOfPred_prime

theorem p_zero : p 0 = 2 := nth_prime_zero_eq_two
theorem p_one : p 1 = 3 := nth_prime_one_eq_three
theorem p_two : p 2 = 5 := nth_prime_two_eq_five

theorem two_lt_p {a : ℕ} (ha : 1 ≤ a) : 2 < p a := by
  have h : p 0 < p a := p_strictMono (by omega)
  rw [p_zero] at h
  exact h

theorem p_odd {a : ℕ} (ha : 1 ≤ a) : p a % 2 = 1 := by
  have h2 := two_lt_p ha
  have hp : (p a).Prime := Nat.prime_nth_prime a
  rcases hp.eq_two_or_odd with h | h
  · omega
  · exact h

/-- The gap after the prime `p n`. -/
theorem tri_one (n : ℕ) : tri 1 n = p (n + 1) - p n := by
  have h : p n < p (n + 1) := p_strictMono (by omega)
  rw [tri_succ, tri_zero, tri_zero]
  omega

/-- From the second prime on the gaps are even and at least `2`. -/
theorem gap_even {n : ℕ} (hn : 1 ≤ n) : tri 1 n % 2 = 0 ∧ 2 ≤ tri 1 n := by
  have h : p n < p (n + 1) := p_strictMono (by omega)
  have h1 := p_odd hn
  have h2 := p_odd (a := n + 1) (by omega)
  rw [tri_one]
  omega

/-- Parity in the triangle: the first entry of every row `k ≥ 1` is odd, all others are even. -/
theorem tri_parity (k : ℕ) : tri (k + 1) 0 % 2 = 1 ∧ ∀ j, 1 ≤ j → tri (k + 1) j % 2 = 0 := by
  induction k with
  | zero =>
    constructor
    · rw [tri_one, p_one, p_zero]
    · intro j hj
      exact (gap_even hj).1
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    constructor
    · have := h1 1 (le_refl 1)
      rw [tri_succ, Nat.zero_add]
      omega
    · intro j hj
      have a := h1 j hj
      have b := h1 (j + 1) (by omega)
      rw [tri_succ]
      omega

theorem tri_zero_odd {k : ℕ} (hk : 1 ≤ k) : tri k 0 % 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact (tri_parity k).1

theorem tri_even {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : tri k j % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  exact (tri_parity k).2 j hj

/-! ## The diagonal -/

/-- The update of the stored diagonal by a new first entry `g`. -/
def ext : ℕ → List ℕ → List ℕ
  | g, [] => [g]
  | g, s :: S => g :: ext ((g - s) + (s - g)) S

/-- `j` entries down a diagonal: `tri k m, tri (k + 1) (m - 1), …`. -/
noncomputable def seg : ℕ → ℕ → ℕ → List ℕ
  | _, _, 0 => []
  | k, m, j + 1 => tri k m :: seg (k + 1) (m - 1) j

theorem seg_zero (k m : ℕ) : seg k m 0 = [] := rfl
theorem seg_succ (k m j : ℕ) : seg k m (j + 1) = tri k m :: seg (k + 1) (m - 1) j := rfl

theorem seg_length (j : ℕ) : ∀ k m, (seg k m j).length = j := by
  induction j with
  | zero => intro k m; rfl
  | succ j ih => intro k m; rw [seg_succ, List.length_cons, ih]

theorem ext_cons (g s : ℕ) (S : List ℕ) : ext g (s :: S) = g :: ext ((g - s) + (s - g)) S := rfl

theorem seg_ext (j : ℕ) : ∀ k m, j ≤ m + 1 → seg k (m + 1) (j + 1) = ext (tri k (m + 1)) (seg k m j) := by
  induction j with
  | zero => intro k m _; rfl
  | succ j ih =>
    intro k m hj
    rw [seg_succ k (m + 1) (j + 1), seg_succ k m j, ext_cons, show m + 1 - 1 = m by omega]
    congr 1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl : j = 0 := by omega
      rfl
    · obtain ⟨m, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      rw [show m + 1 - 1 = m by omega, ih (k + 1) m (by omega), tri_succ]

/-- The diagonal on the primes `p 0, …, p n`: the last entries of the rows `1, …, n`. -/
noncomputable def diag (n : ℕ) : List ℕ := seg 1 (n - 1) n

theorem diag_succ {n : ℕ} (hn : 1 ≤ n) : diag (n + 1) = ext (tri 1 n) (diag n) := by
  obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  unfold diag
  rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
  exact seg_ext (n + 1) 1 n (by omega)

theorem diag_length (n : ℕ) : (diag n).length = n := seg_length n _ _

theorem seg_getLast (j : ℕ) : ∀ k m, (seg k m (j + 1)).getLast? = some (tri (k + j) (m - j)) := by
  induction j with
  | zero => intro k m; rfl
  | succ j ih =>
    intro k m
    rw [seg_succ, seg_succ, List.getLast?_cons_cons, ← seg_succ, ih,
      show k + 1 + j = k + (j + 1) by omega, show m - 1 - j = m - (j + 1) by omega]

/-- The last entry of the diagonal is the first entry of the last row. -/
theorem diag_getLast {n : ℕ} (hn : 1 ≤ n) : (diag n).getLast? = some (tri n 0) := by
  obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  unfold diag
  rw [show n + 1 - 1 = n by omega, seg_getLast, Nat.sub_self, Nat.add_comm]

/-- The first entry of the diagonal is the last gap. -/
theorem diag_head {n : ℕ} (hn : 1 ≤ n) : (diag n).head? = some (tri 1 (n - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  rfl

theorem diag_two : diag 2 = [2, 1] := by
  have h1 : tri 1 1 = 2 := by rw [tri_one, p_two, p_one]
  have h0 : tri 1 0 = 1 := by rw [tri_one, p_one, p_zero]
  show [tri 1 1, tri 2 0] = _
  rw [tri_succ 1 0, Nat.zero_add, h1, h0]

end ConjectureMachines.Gilbreath
