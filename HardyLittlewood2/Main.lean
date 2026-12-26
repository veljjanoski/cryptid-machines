/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import HardyLittlewood2.Seed
import HardyLittlewood2.NT

/-!
# The main loop and the final theorem

The machine keeps the gaps of the sequence `q = 1, 3, 5, 7, 11, …` (`1` and the odd primes). At each
new prime `q (j + 2)` the check compares `q (j + 2) + 1` with `q (j + 1 - i) + q (i + 1)` for
`i = 0, …, j` and halts when one of these sums is larger. So the 50-state machine `m50` (the design)
halts exactly when the second Hardy-Littlewood conjecture fails, and the 38-state machine `m38` runs
the same way (some states are shared).
-/
namespace ConjectureMachines.HardyLittlewood2

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-! ## The sequence `1, 3, 5, 7, 11, …` -/

/-- `1` and the odd primes. -/
noncomputable def q (i : ℕ) : ℕ := if i = 0 then 1 else p i

theorem q_zero : q 0 = 1 := by simp [q]

theorem q_succ (i : ℕ) : q (i + 1) = p (i + 1) := by simp [q]

theorem q_of_pos {i : ℕ} (h : 1 ≤ i) : q i = p i := by
  have h0 : i ≠ 0 := by omega
  simp [q, h0]

theorem q_one : q 1 = 3 := (q_succ 0).trans Nat.nth_prime_one_eq_three

theorem q_two : q 2 = 5 := (q_succ 1).trans Nat.nth_prime_two_eq_five

theorem p_odd {a : ℕ} (ha : 1 ≤ a) : p a % 2 = 1 := by
  have h2 := two_lt_p ha
  have hp : (p a).Prime := Nat.prime_nth_prime a
  rcases hp.eq_two_or_odd with h | h
  · omega
  · exact h

/-- Consecutive terms differ by at least `2`. -/
theorem q_gap (i : ℕ) : q i + 2 ≤ q (i + 1) := by
  cases i with
  | zero =>
    show q 0 + 2 ≤ q 1
    rw [q_zero, q_one]
  | succ i =>
    rw [q_succ, q_succ]
    have h1 : p (i + 1) < p (i + 1 + 1) := p_strictMono (by omega)
    have h2 := p_odd (a := i + 1) (by omega)
    have h3 := p_odd (a := i + 1 + 1) (by omega)
    omega

/-- A number strictly between two consecutive terms is not prime. -/
theorem not_prime_between (j x : ℕ) (h1 : q (j + 1) < x) (h2 : x < q (j + 1 + 1)) : ¬ x.Prime := by
  intro hx
  rw [q_succ] at h1 h2
  have hc : p (Nat.count Nat.Prime x) = x := Nat.nth_count hx
  rw [← hc] at h1 h2
  have a1 := p_strictMono.lt_iff_lt.1 h1
  have a2 := p_strictMono.lt_iff_lt.1 h2
  omega

/-! ## The lists of gaps -/

/-- The gap after the term `q i`. -/
noncomputable def G (i : ℕ) : ℕ := q (i + 1) - q i

theorem G_ge (i : ℕ) : 2 ≤ G i := by
  unfold G
  have := q_gap i
  omega

theorem G_zero : G 0 = 2 := by
  show q 1 - q 0 = 2
  rw [q_zero, q_one]

theorem G_one : G 1 = 2 := by
  show q 2 - q 1 = 2
  rw [q_one, q_two]

/-- The gaps the top cursor crosses: `G d, …, G 1`. -/
noncomputable def TL : ℕ → List ℕ
  | 0 => []
  | d + 1 => G (d + 1) :: TL d

/-- The gaps of the bottom cursor: `G r, …, G (r + d)`. -/
noncomputable def BL : ℕ → ℕ → List ℕ
  | r, 0 => [G r]
  | r, d + 1 => G r :: BL (r + 1) d

theorem TL_succ (d : ℕ) : TL (d + 1) = G (d + 1) :: TL d := rfl

theorem BL_zero (r : ℕ) : BL r 0 = [G r] := rfl

theorem BL_succ (r d : ℕ) : BL r (d + 1) = G r :: BL (r + 1) d := rfl

theorem TL_length (d : ℕ) : (TL d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [TL_succ, List.length_cons, ih]

theorem BL_length (d : ℕ) : ∀ r, (BL r d).length = d + 1 := by
  induction d with
  | zero => intro r; rfl
  | succ d ih => intro r; rw [BL_succ, List.length_cons, ih]

theorem TL_ge (d : ℕ) : ∀ g ∈ TL d, 2 ≤ g := by
  induction d with
  | zero => intro g hg; cases hg
  | succ d ih =>
    intro g hg
    rw [TL_succ] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact G_ge _
    · exact ih g hg

theorem BL_ge (d : ℕ) : ∀ r, ∀ g ∈ BL r d, 2 ≤ g := by
  induction d with
  | zero =>
    intro r g hg
    rw [BL_zero] at hg
    rw [List.mem_singleton.1 hg]
    exact G_ge _
  | succ d ih =>
    intro r g hg
    rw [BL_succ] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact G_ge _
    · exact ih _ g hg

theorem BL_snoc (d : ℕ) : ∀ r, BL r d ++ [G (r + d + 1)] = BL r (d + 1) := by
  induction d with
  | zero => intro r; rfl
  | succ d ih =>
    intro r
    have e : r + (d + 1) + 1 = r + 1 + d + 1 := by omega
    rw [BL_succ, List.cons_append, e, ih (r + 1), ← BL_succ]

theorem TL_sum (d : ℕ) : (TL d).sum + q 1 = q (d + 1) := by
  induction d with
  | zero =>
    show ([] : List ℕ).sum + q 1 = q 1
    rw [List.sum_nil, Nat.zero_add]
  | succ d ih =>
    rw [TL_succ, List.sum_cons]
    have := q_gap (d + 1)
    unfold G
    omega

theorem BL_sum (d : ℕ) : ∀ r, (BL r d).sum + q r = q (r + d + 1) := by
  induction d with
  | zero =>
    intro r
    show [G r].sum + q r = q (r + 1)
    rw [List.sum_cons, List.sum_nil]
    have := q_gap r
    unfold G
    omega
  | succ d ih =>
    intro r
    have h := ih (r + 1)
    have e : r + (d + 1) + 1 = r + 1 + d + 1 := by omega
    rw [BL_succ, List.sum_cons, e]
    have := q_gap r
    unfold G
    omega

/-- The halting test of the rounds, in terms of the sequence. -/
theorem hb_iff (d : ℕ) : ∀ r S, hb S (TL d) (BL r d) ↔
    ∃ i, i ≤ d ∧ S + q (d + 1) + q r < q (d + 1 - i) + q (r + i + 1) := by
  induction d with
  | zero =>
    intro r S
    show S < G r ↔ _
    have hg := q_gap r
    unfold G
    constructor
    · intro h
      refine ⟨0, le_refl _, ?_⟩
      show S + q 1 + q r < q 1 + q (r + 1)
      omega
    · rintro ⟨i, hi, h⟩
      obtain rfl : i = 0 := by omega
      have h' : S + q 1 + q r < q 1 + q (r + 1) := h
      omega
  | succ d ih =>
    intro r S
    show (S < G r ∨ hb (S + G (d + 1) - G r) (TL d) (BL (r + 1) d)) ↔ _
    rw [ih (r + 1) (S + G (d + 1) - G r)]
    have hg := q_gap r
    have hg2 := q_gap (d + 1)
    unfold G
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · refine ⟨0, by omega, ?_⟩
        show S + q (d + 1 + 1) + q r < q (d + 1 + 1) + q (r + 1)
        omega
      · by_cases hS : S < q (r + 1) - q r
        · refine ⟨0, by omega, ?_⟩
          show S + q (d + 1 + 1) + q r < q (d + 1 + 1) + q (r + 1)
          omega
        · refine ⟨i + 1, by omega, ?_⟩
          have e1 : d + 1 + 1 - (i + 1) = d + 1 - i := by omega
          have e2 : r + (i + 1) + 1 = r + 1 + i + 1 := by omega
          rw [e1, e2]
          omega
    · rintro ⟨i, hi, h⟩
      by_cases hS : S < q (r + 1) - q r
      · exact Or.inl hS
      · right
        cases i with
        | zero =>
          exfalso
          have h' : S + q (d + 1 + 1) + q r < q (d + 1 + 1) + q (r + 1) := h
          omega
        | succ i =>
          have e1 : d + 1 + 1 - (i + 1) = d + 1 - i := by omega
          have e2 : r + (i + 1) + 1 = r + 1 + i + 1 := by omega
          rw [e1, e2] at h
          exact ⟨i, by omega, by omega⟩

/-! ## The main loop -/

/-- The test of the number `k + 1` when the terms up to `q (j + 1)` are on the tape. -/
noncomputable def St (j k : ℕ) : Cfg 50 2 := TestCfg k (k - q (j + 1)) (TL j) (BL 0 j)

/-- The check at the term `q (j + 2)` fails. -/
def C (j : ℕ) : Prop := ∃ i, i ≤ j ∧ q (j + 1 + 1) + 1 < q (j + 1 - i) + q (i + 1)

theorem comp_step' (k c : ℕ) (tops bots : List ℕ) (hk : 1 ≤ k) (hnp : ¬ (k + 1).Prime) :
    Run1 m50 (TestCfg k c tops bots) (TestCfg (k + 1) (c + 1) tops bots) := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  rw [TestCfg_eq, TestCfg_eq]
  exact comp_step b c _ hnp

/-- The composite numbers after the term `q (j + 1)`. -/
theorem comp_run (j : ℕ) : ∀ d, q (j + 1) + d < q (j + 1 + 1) →
    Run m50 (St j (q (j + 1))) (TestCfg (q (j + 1) + d) d (TL j) (BL 0 j)) := by
  intro d
  induction d with
  | zero =>
    intro _
    unfold St
    rw [Nat.sub_self]
    exact Run.refl _
  | succ d ih =>
    intro h
    refine Run.trans (ih (by omega)) ?_
    have hq := q_gap j
    have hnp : ¬ (q (j + 1) + d + 1).Prime := not_prime_between j _ (by omega) (by omega)
    exact (comp_step' (q (j + 1) + d) d _ _ (by omega) hnp).run

/-- From the term `q (j + 1)` to the term `q (j + 2)`: the machine halts if the check fails, and goes
on with one more gap if not. -/
theorem round_j (j : ℕ) :
    (C j → HaltFrom (St j (q (j + 1)))) ∧
    (¬ C j → Run1 m50 (St j (q (j + 1))) (St (j + 1) (q (j + 1 + 1)))) := by
  have hg := q_gap (j + 1)
  have hg0 := q_gap j
  obtain ⟨c', hc'⟩ : ∃ c', q (j + 1 + 1) = q (j + 1) + c' + 2 := ⟨q (j + 1 + 1) - q (j + 1) - 2, by omega⟩
  have hrun := comp_run j (c' + 1) (by omega)
  obtain ⟨b, hb'⟩ : ∃ b, q (j + 1) + (c' + 1) = b + 1 := ⟨q (j + 1) + c', by omega⟩
  have hb2 : q (j + 1 + 1) = b + 2 := by omega
  have hp : (b + 2).Prime := by
    rw [← hb2, q_succ]
    exact Nat.prime_nth_prime _
  have hG : G (j + 1) = c' + 2 := by
    unfold G
    omega
  obtain ⟨rt, hrt⟩ : ∃ rt, BL 0 j = (0 + 2) :: rt := by
    cases j with
    | zero => exact ⟨[], by rw [BL_zero, G_zero]⟩
    | succ j => exact ⟨BL (0 + 1) j, by rw [BL_succ, G_zero]⟩
  have hlen : (TL j).length = rt.length := by
    have h1 := BL_length j 0
    rw [hrt, List.length_cons] at h1
    rw [TL_length]
    omega
  have hrt2 : ∀ g ∈ rt, 2 ≤ g := fun g hg' => BL_ge j 0 g (by rw [hrt]; exact List.mem_cons_of_mem _ hg')
  have hsumB : (BL 0 j).sum = 0 + 2 + rt.sum := by rw [hrt, List.sum_cons]
  have hP := prime_check b c' (TL j) 0 rt hp hlen (TL_ge j) hrt2
  rw [← hrt] at hP
  rw [hb'] at hrun
  have hiff : hb (c' + 2) (TL j) (BL 0 j) ↔ C j := by
    rw [hb_iff j 0 (c' + 2)]
    unfold C
    constructor
    · rintro ⟨i, hi, h⟩
      refine ⟨i, hi, ?_⟩
      rw [Nat.zero_add, q_zero] at h
      omega
    · rintro ⟨i, hi, h⟩
      refine ⟨i, hi, ?_⟩
      rw [Nat.zero_add, q_zero]
      omega
  constructor
  · intro h
    obtain ⟨c, hc, h1, h2⟩ := hP.1 (hiff.2 h)
    exact ⟨c, Run.trans hrun hc, h1, h2⟩
  · intro h
    obtain ⟨gn, hsum, hr⟩ := hP.2 (fun hh => h (hiff.1 hh))
    have hs1 := BL_sum j 0
    have hs2 := TL_sum j
    rw [Nat.zero_add, q_zero] at hs1
    rw [q_one] at hs2
    obtain rfl : gn = c' + 2 := by omega
    have e : St (j + 1) (q (j + 1 + 1)) = TestCfg (b + 2) 0 ((c' + 2) :: TL j) (BL 0 j ++ [c' + 2]) := by
      have hG' : G (0 + j + 1) = c' + 2 := by rw [Nat.zero_add]; exact hG
      unfold St
      rw [Nat.sub_self, hb2, TL_succ, hG, ← BL_snoc j 0, hG']
    rw [e]
    exact Run.trans_run1 hrun hr

theorem St_one : St 1 (q 2) = TestCfg 5 0 [2] [2, 2] := by
  show TestCfg (q 2) (q 2 - q 2) [G 1] [G 0, G 1] = _
  rw [Nat.sub_self, q_two, G_zero, G_one]

/-- As long as no check fails, the machine reaches the test after each term, and takes at least `j`
steps to reach the `j`-th. -/
theorem reach : ∀ j, 1 ≤ j → (∀ i, 1 ≤ i → i < j → ¬ C i) →
    ∃ s, j ≤ s ∧ nSteps m50 s init = some (St j (q (j + 1))) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    refine ⟨454, by omega, ?_⟩
    show nSteps m50 454 init = some (St 1 (q 2))
    rw [St_one]
    exact seed
  | succ j hj ih =>
    intro h
    obtain ⟨s, hs, hr⟩ := ih (fun i h1 h2 => h i h1 (by omega))
    obtain ⟨k2, hk2, hr2⟩ := (round_j j).2 (h j hj (by omega))
    exact ⟨s + k2, by omega, nSteps_bind_eq hr hr2⟩

/-- Some check fails. -/
def Bad : Prop := ∃ j, 1 ≤ j ∧ C j

/-- If a check fails, `m50` reaches its halting cell. -/
theorem halts50 (hq : Bad) : ∃ s c, nSteps m50 s init = some c ∧ c.state = qZs ∧ c.tape.head = 0 := by
  classical
  obtain ⟨j, ⟨hj, hC⟩, hmin⟩ : ∃ j, (1 ≤ j ∧ C j) ∧ ∀ i < j, ¬ (1 ≤ i ∧ C i) :=
    ⟨Nat.find hq, Nat.find_spec hq, fun i hi => Nat.find_min hq hi⟩
  obtain ⟨s, -, hr⟩ := reach j hj (fun i h1 h2 hc => hmin i h2 ⟨h1, hc⟩)
  obtain ⟨c, ⟨k2, hk2⟩, h1, h2⟩ := (round_j j).1 hC
  exact ⟨s + k2, c, nSteps_bind_eq hr hk2, h1, h2⟩

/-- If no check fails, `m50` runs for ever. -/
theorem runs50 (hq : ¬ Bad) (n : ℕ) : ∃ s, n + 1 ≤ s ∧ ∃ c, nSteps m50 s init = some c := by
  obtain ⟨s, hs, hr⟩ := reach (n + 1) (by omega) (fun i h1 _ hc => hq ⟨i, h1, hc⟩)
  exact ⟨s, hs, _, hr⟩

/-! ## The 38-state machine -/

/-- The configuration of `m38` that corresponds to a configuration of `m50`: the state is mapped, the
tape is kept. -/
def mapC (c : Cfg 50 2) : Cfg 38 2 := ⟨fmap c.state, c.tape⟩

theorem sim_step {c c' : Cfg 50 2} (h : step m50 c = some c') : step m38 (mapC c) = some (mapC c') := by
  obtain ⟨s, T⟩ := c
  have hk := sim_ok s T.head
  unfold step at h ⊢
  unfold mapC
  cases ht : m50.transition s T.head with
  | none => simp [ht] at h
  | some x =>
    obtain ⟨w, d, j⟩ := x
    simp only [cellOk, ht] at hk
    cases ht2 : m38.transition (fmap s) T.head with
    | none => simp [ht2] at hk
    | some y =>
      obtain ⟨w', d', j'⟩ := y
      simp only [ht2, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hw, hd⟩, hj⟩ := hk
      subst hw hd hj
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      simp [ht2]

theorem sim_run {k : ℕ} {c c' : Cfg 50 2} (h : nSteps m50 k c = some c') :
    nSteps m38 k (mapC c) = some (mapC c') := by
  induction k generalizing c with
  | zero => simp only [nSteps_zero, Option.some.injEq] at h; rw [h]; rfl
  | succ k ih =>
    simp only [nSteps_succ, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    rw [nSteps_succ, sim_step h1, Option.bind_some]
    exact ih h2

theorem m38_halt : m38.transition (fmap qZs) 0 = none := by decide

theorem sim_halt (c : Cfg 50 2) (hs : c.state = qZs) (hh : c.tape.head = 0) : step m38 (mapC c) = none := by
  obtain ⟨s, T⟩ := c
  simp only at hs hh
  subst hs
  unfold step mapC
  simp only [hh, m38_halt, Option.map_none]

theorem init38 : (init : Cfg 38 2) = mapC (init : Cfg 50 2) := rfl

/-- The 38-state machine halts on the blank tape exactly when some check fails. -/
theorem halts38_iff : ConjectureMachines.Halts m38 ↔ Bad := by
  unfold ConjectureMachines.Halts
  constructor
  · intro hdom
    by_contra hq
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨e, he⟩ := hdom
    rw [mem_eval'] at he
    obtain ⟨hreach, hnone⟩ := he
    obtain ⟨k, hk⟩ := reaches_imp_nSteps hreach
    obtain ⟨s, hks, c, hs⟩ := runs50 hq k
    have h1 := sim_run hs
    rw [← init38] at h1
    rw [nSteps_eq_none_of_step_none s hk hnone (by omega)] at h1
    cases h1
  · intro hq
    obtain ⟨s, c, hs, hst, hh⟩ := halts50 hq
    have h1 := sim_run hs
    rw [← init38] at h1
    rw [Part.dom_iff_mem]
    exact ⟨mapC c, mem_eval'.mpr ⟨nSteps_reaches h1, sim_halt c hst hh⟩⟩

/-! ## The final theorem -/

theorem bad_iff_crit : Bad ↔ Crit := by
  constructor
  · rintro ⟨j, hj, i, hi, h⟩
    refine ⟨i + 1, j + 1 - i, by omega, by omega, ?_⟩
    have e : i + 1 + (j + 1 - i) = j + 1 + 1 := by omega
    rw [e]
    rw [q_succ (j + 1), q_of_pos (show 1 ≤ j + 1 - i by omega), q_succ i] at h
    omega
  · rintro ⟨a, b, ha, hb', h⟩
    have h11 : ¬ (a = 1 ∧ b = 1) := by
      rintro ⟨rfl, rfl⟩
      have h1 : p 1 = 3 := Nat.nth_prime_one_eq_three
      have h2 : p 2 = 5 := Nat.nth_prime_two_eq_five
      have h' : p 2 + 1 < p 1 + p 1 := h
      omega
    refine ⟨a + b - 2, by omega, a - 1, by omega, ?_⟩
    have e1 : a + b - 2 + 1 + 1 = a + b := by omega
    have e2 : a + b - 2 + 1 - (a - 1) = b := by omega
    have e3 : a - 1 + 1 = a := by omega
    rw [e1, e2, e3, q_of_pos (show 1 ≤ a + b by omega), q_of_pos hb', q_of_pos ha]
    omega

/-- **Main theorem.** The 38-state machine `m38` halts on the blank tape if and only if the second
Hardy-Littlewood conjecture, `π (x + y) ≤ π x + π y` for all `x, y ≥ 2`, is false. -/
theorem m38_halts_iff : ConjectureMachines.Halts m38 ↔
    ¬ ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  rw [halts38_iff, bad_iff_crit, crit_iff_violation]
  unfold Violation
  constructor
  · rintro ⟨x, y, hx, hy, h⟩ hall
    have := hall x y hx hy
    omega
  · intro h
    by_contra hv
    apply h
    intro x y hx hy
    by_contra hlt
    exact hv ⟨x, y, hx, hy, by omega⟩

/-- info: 'ConjectureMachines.HardyLittlewood2.m38_halts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m38_halts_iff

end ConjectureMachines.HardyLittlewood2
