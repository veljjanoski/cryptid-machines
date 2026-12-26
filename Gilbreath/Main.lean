/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Gilbreath.Seed

/-!
# The main loop and the final theorem

At the test of the number `m` the machine holds the diagonal `diag n` of the triangle of absolute
differences of the primes, where `p n` is the last prime below `m` (`St m`). At a composite `m` the block
`M` and the gap block get one more cell each and the diagonal stays. At a prime `m` the diagonal is
replaced by the next one, `diag (n + 1)`, and
the machine halts when its last entry, the first entry `tri (n + 1) 0` of row `n + 1`, is not `1`. So
the design `m39` halts exactly when Gilbreath's conjecture fails, and the final machine `m36` runs the same
way (some states are shared) after its start-up.

Rows `1` and `2` are not looked at by the machine (it starts with the diagonal `2, 1` at the number `6`);
they start with `1` (`tri_one_zero`, `tri_two_zero`).
-/
namespace ConjectureMachines.Gilbreath

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12
open Nat

/-! ## How the list is stored -/

/-- The first entry `v` of the list (a gap, at least `2`) has `v - 1` cells: the block of `v - 2`. Every
other entry `v` has `v + 1` cells. -/
def enc : List ℕ → List ℕ
  | [] => []
  | v :: vs => (v - 2) :: vs

theorem enc_cons (v : ℕ) (vs : List ℕ) : enc (v :: vs) = (v - 2) :: vs := rfl

theorem enc_ext (g v : ℕ) (vs : List ℕ) (hg : 2 ≤ g) (hv : 2 ≤ v) :
    ext (g - 2) (enc (v :: vs)) = enc (ext g (v :: vs)) := by
  rw [enc_cons, ext_cons, ext_cons, enc_cons]
  have e : (g - 2 - (v - 2)) + (v - 2 - (g - 2)) = (g - v) + (v - g) := by omega
  rw [e]

theorem enc_getLast (g v : ℕ) (vs : List ℕ) :
    (enc (ext g (v :: vs))).getLast? = (ext g (v :: vs)).getLast? := by
  rw [ext_cons, enc_cons]
  obtain ⟨x, xs, h⟩ := List.exists_cons_of_ne_nil (ext_ne_nil ((g - v) + (v - g)) vs)
  rw [h, List.getLast?_cons_cons, List.getLast?_cons_cons]

/-! ## The first two rows -/

theorem tri_one_zero : tri 1 0 = 1 := by
  have h := tri_one 0
  rw [Nat.zero_add, p_one, p_zero] at h
  exact h

theorem tri_two_zero : tri 2 0 = 1 := by
  have h := diag_getLast (n := 2) (by omega)
  rw [diag_two] at h
  have h2 : ([2, 1] : List ℕ).getLast? = some 1 := rfl
  rw [h2, Option.some.injEq] at h
  exact h.symm

/-! ## The last prime below `m` -/

theorem cnt_six : count Nat.Prime 6 = 3 := by decide

/-- The index of the last prime below `m`. -/
noncomputable def idx (m : ℕ) : ℕ := count Nat.Prime m - 1

theorem idx_def (m : ℕ) : idx m = count Nat.Prime m - 1 := rfl

theorem cnt_ge {m : ℕ} (hm : 6 ≤ m) : 3 ≤ count Nat.Prime m := by
  have h := Nat.count_monotone Nat.Prime hm
  rw [cnt_six] at h
  exact h

theorem p_idx_lt {m : ℕ} (hm : 6 ≤ m) : p (idx m) < m := by
  have h := cnt_ge hm
  have h2 := idx_def m
  exact Nat.nth_lt_of_lt_count (by omega)

/-! ## The main loop -/

/-- The test of the number `m`: the diagonal of the last prime below `m` is on the tape. -/
noncomputable def St (m : ℕ) : Cfg ND 2 := TS (m - 1) (m - p (idx m) - 1) (enc (diag (idx m)))

theorem St_six : St 6 = TS 5 0 [0, 1] := by
  have hi : idx 6 = 2 := by rw [idx_def, cnt_six]
  unfold St
  rw [hi, p_two, diag_two]
  rfl

/-- A composite number. -/
theorem comp_round {m : ℕ} (hm : 6 ≤ m) (hnp : ¬ m.Prime) : Run1 m39 (St m) (St (m + 1)) := by
  have hlt := p_idx_lt hm
  have hi : idx (m + 1) = idx m := by rw [idx_def, idx_def, Nat.count_succ_eq_count_iff.2 hnp]
  have e0 : m - 1 + 1 = m := by omega
  have h := comp_step' (m - 1) (m - p (idx m) - 1) (enc (diag (idx m))) (by omega) (by rw [e0]; exact hnp)
  have e1 : m - 1 + 1 = m + 1 - 1 := by omega
  have e2 : m - p (idx m) - 1 + 1 = m + 1 - p (idx m) - 1 := by omega
  rw [e1, e2] at h
  unfold St
  rw [hi]
  exact h

/-- A prime number: the next diagonal. The machine halts if the new row does not start with `1`. -/
theorem prime_round {m : ℕ} (hm : 6 ≤ m) (hp : m.Prime) :
    (tri (idx m + 1) 0 = 1 → Run1 m39 (St m) (St (m + 1))) ∧
    (tri (idx m + 1) 0 ≠ 1 → HaltFrom (St m)) := by
  have hc := cnt_ge hm
  have hlt := p_idx_lt hm
  have hidx := idx_def m
  have hN : 2 ≤ idx m := by omega
  have hcnt : count Nat.Prime m = idx m + 1 := by omega
  have hpm : p (idx m + 1) = m := by
    rw [← hcnt]
    exact Nat.nth_count hp
  -- the gap
  have hg := gap_even (n := idx m) (by omega)
  have hgv : tri 1 (idx m) = m - p (idx m) := by rw [tri_one, hpm]
  -- the list
  have hlen := diag_length (idx m)
  obtain ⟨v, vs, hd⟩ : ∃ v vs, diag (idx m) = v :: vs := by
    cases h : diag (idx m) with
    | nil =>
      rw [h, List.length_nil] at hlen
      omega
    | cons v vs => exact ⟨v, vs, rfl⟩
  have hv : 2 ≤ v := by
    have h1 := diag_head (n := idx m) (by omega)
    rw [hd, List.head?_cons, Option.some.injEq] at h1
    rw [h1]
    exact (gap_even (n := idx m - 1) (by omega)).2
  have hsucc : diag (idx m + 1) = ext (tri 1 (idx m)) (v :: vs) := by
    rw [← hd]
    exact diag_succ (by omega)
  have hlast : (diag (idx m + 1)).getLast? = some (tri (idx m + 1) 0) := diag_getLast (by omega)
  -- the machine
  obtain ⟨b, hb⟩ : ∃ b, m = b + 2 := ⟨m - 2, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, tri 1 (idx m) = w + 2 := ⟨tri 1 (idx m) - 2, by omega⟩
  have hext : ext w (enc (v :: vs)) = enc (diag (idx m + 1)) := by
    have h := enc_ext (w + 2) v vs (by omega) hv
    rw [Nat.add_sub_cancel] at h
    rw [h, hsucc, hw]
  have hl : (ext w (enc (v :: vs))).getLast? = some (tri (idx m + 1) 0) := by
    rw [hext, hsucc, enc_getLast, ← hsucc, hlast]
  have hSt : St m = TS (b + 1) (w + 1) (enc (v :: vs)) := by
    have e1 : m - 1 = b + 1 := by omega
    have e2 : m - p (idx m) - 1 = w + 1 := by omega
    unfold St
    rw [hd, e1, e2]
  have hSt' : St (m + 1) = TS (b + 2) 0 (ext w (enc (v :: vs))) := by
    have hi : idx (m + 1) = idx m + 1 := by
      rw [idx_def (m + 1), Nat.count_succ_eq_succ_count_iff.2 hp]
      omega
    have e1 : m + 1 - 1 = b + 2 := by omega
    have e2 : m + 1 - m - 1 = 0 := by omega
    unfold St
    rw [hi, hpm, ← hext, e1, e2]
  have hP := prime_step b w (enc (v :: vs)) (by rw [← hb]; exact hp)
  constructor
  · intro h
    rw [hSt, hSt']
    exact hP.1 (by rw [hl, h])
  · intro h
    have hodd := tri_zero_odd (k := idx m + 1) (by omega)
    rw [hSt]
    refine hP.2 ⟨tri (idx m + 1) 0 - 2, ?_⟩
    rw [hl, Option.some.injEq]
    omega

/-- As long as every new row starts with `1`, the machine reaches the test of every number, and takes at
least `m - 6` steps to reach the test of `m`. -/
theorem reach : ∀ m, 6 ≤ m → (∀ k, 1 ≤ k → k ≤ idx m → tri k 0 = 1) →
    ∃ s, m ≤ s + 6 ∧ nSteps m39 s (St 6) = some (St m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    exact ⟨0, by omega, rfl⟩
  | succ m hm ih =>
    intro h
    have hmono : idx m ≤ idx (m + 1) := by
      have h1 := Nat.count_monotone Nat.Prime (Nat.le_add_right m 1)
      rw [idx_def, idx_def]
      omega
    obtain ⟨s, hs, hr⟩ := ih (fun k h1 h2 => h k h1 (by omega))
    by_cases hp : m.Prime
    · have hi : idx (m + 1) = idx m + 1 := by
        have hc := cnt_ge hm
        have h2 := idx_def m
        rw [idx_def (m + 1), Nat.count_succ_eq_succ_count_iff.2 hp]
        omega
      obtain ⟨k2, hk2, hr2⟩ := (prime_round hm hp).1 (h _ (by omega) (by omega))
      exact ⟨s + k2, by omega, nSteps_bind_eq hr hr2⟩
    · obtain ⟨k2, hk2, hr2⟩ := comp_round hm hp
      exact ⟨s + k2, by omega, nSteps_bind_eq hr hr2⟩

/-- Some row after the primes does not start with `1`. -/
def Bad : Prop := ∃ k, 1 ≤ k ∧ tri k 0 ≠ 1

/-- If some row does not start with `1`, `m39` reaches its halting cell. -/
theorem halts39 (hq : Bad) : ∃ s c, nSteps m39 s (St 6) = some c ∧ c.state = qk3 ∧ c.tape.head = 1 := by
  classical
  obtain ⟨k, ⟨hk, hC⟩, hmin⟩ : ∃ k, (1 ≤ k ∧ tri k 0 ≠ 1) ∧ ∀ i < k, ¬ (1 ≤ i ∧ tri i 0 ≠ 1) :=
    ⟨Nat.find hq, Nat.find_spec hq, fun i hi => Nat.find_min hq hi⟩
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have h12 : k = 1 ∨ k = 2 := by omega
    rcases h12 with rfl | rfl
    · exact hC tri_one_zero
    · exact hC tri_two_zero
  have hcnt : count Nat.Prime (p k) = k := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  have hpk : (p k).Prime := Nat.prime_nth_prime k
  have hm : 6 ≤ p k := by
    have h1 : p 3 ≤ p k := p_strictMono.monotone hk3
    have h2 : p 2 < p 3 := p_strictMono (by omega)
    rw [p_two] at h2
    omega
  have hidx : idx (p k) + 1 = k := by
    rw [idx_def]
    omega
  obtain ⟨s, -, hr⟩ := reach (p k) hm (fun i h1 h2 => by
    by_contra hne
    exact hmin i (by omega) ⟨h1, hne⟩)
  have hC' : tri (idx (p k) + 1) 0 ≠ 1 := by
    rw [hidx]
    exact hC
  obtain ⟨c, ⟨k2, hk2⟩, h1, h2⟩ := (prime_round hm hpk).2 hC'
  exact ⟨s + k2, c, nSteps_bind_eq hr hk2, h1, h2⟩

/-- If every row starts with `1`, `m39` runs for ever. -/
theorem runs39 (hq : ¬ Bad) (n : ℕ) : ∃ s, n ≤ s ∧ ∃ c, nSteps m39 s (St 6) = some c := by
  obtain ⟨s, hs, hr⟩ := reach (n + 6) (by omega) (fun k h1 _ => by
    by_contra hne
    exact hq ⟨k, h1, hne⟩)
  exact ⟨s, by omega, _, hr⟩

/-! ## The final machine -/

theorem sim_step {c c' : Cfg ND 2} (h : step m39 c = some c') : step m36 (mapC c) = some (mapC c') := by
  obtain ⟨s, T⟩ := c
  have hk := sim_ok s T.head
  unfold step at h ⊢
  unfold mapC
  cases ht : m39.transition s T.head with
  | none => simp [ht] at h
  | some x =>
    obtain ⟨w, d, j⟩ := x
    simp only [cellOk, ht] at hk
    cases ht2 : m36.transition (fmap s) T.head with
    | none => simp [ht2] at hk
    | some y =>
      obtain ⟨w', d', j'⟩ := y
      simp only [ht2, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hw, hd⟩, hj⟩ := hk
      subst hw hd hj
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      simp [ht2]

theorem sim_run {k : ℕ} {c c' : Cfg ND 2} (h : nSteps m39 k c = some c') :
    nSteps m36 k (mapC c) = some (mapC c') := by
  induction k generalizing c with
  | zero => simp only [nSteps_zero, Option.some.injEq] at h; rw [h]; rfl
  | succ k ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    rw [nSteps_succ, sim_step h1, Option.bind_some]
    exact ih h2

theorem sim_halt (c : Cfg ND 2) (hs : c.state = qk3) (hh : c.tape.head = 1) : step m36 (mapC c) = none := by
  obtain ⟨s, T⟩ := c
  simp only at hs hh
  subst hs
  unfold step mapC
  simp only [hh, m36_halt, Option.map_none]

/-- The final machine halts on the blank tape exactly when some row does not start with `1`. -/
theorem halts36_iff : ConjectureMachines.Halts m36 ↔ Bad := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    by_contra hq
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨e, he⟩ := hdom
    rw [mem_eval'] at he
    obtain ⟨hreach, hnone⟩ := he
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    obtain ⟨s, hks, c, hs⟩ := runs39 hq (k + 1)
    have h0 := sim_run hs
    rw [St_six] at h0
    have h1 := nSteps_bind_eq seed h0
    rw [nSteps_eq_none_of_step_none (seedSteps + s) hk hnone (by omega)] at h1
    cases h1
  · intro hq
    obtain ⟨s, c, hs, hst, hh⟩ := halts39 hq
    have h0 := sim_run hs
    rw [St_six] at h0
    have h1 := nSteps_bind_eq seed h0
    rw [Part.dom_iff_mem]
    exact ⟨mapC c, mem_eval'.mpr ⟨nSteps_reaches h1, sim_halt c hst hh⟩⟩

/-! ## The final theorem -/

/-- **Main theorem.** The machine `m36` halts on the blank tape if and only if Gilbreath's conjecture is
false: some row of the triangle of absolute differences of the primes, after the row of the primes, does
not start with `1`. -/
theorem m36_halts_iff : ConjectureMachines.Halts m36 ↔ ¬ GilbreathConjecture := by
  rw [halts36_iff]
  unfold Bad GilbreathConjecture
  constructor
  · rintro ⟨k, hk, h⟩ hall
    exact h (hall k hk)
  · intro h
    by_contra hb
    apply h
    intro k hk
    by_contra hne
    exact hb ⟨k, hk, hne⟩

/-- info: 'ConjectureMachines.Gilbreath.m36_halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m36_halts_iff

end ConjectureMachines.Gilbreath
