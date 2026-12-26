/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import HardyLittlewood2.Walk

/-!
# The check: one move of a cursor with its trip, and the rounds

During a check the tape right of `M` is `000`, then blocks, then `0000` and the counter. Two blocks
carry a cursor mark: the top cursor's (further left) and the bottom cursor's. `TopCfg` is the moment
the top cursor is about to move (`Tf` on its mark; the bottom's mark is on the 2nd cell of its block),
`BotCfg` the moment the bottom cursor is about to move (`Bf` on its mark).

* top cursor, step inside its block: the counter gets one cell (`top_in`);
* top cursor, crossing to the next block: the counter loses one cell (`top_x`), then the bottom moves;
* bottom cursor, step inside its block: the counter loses one cell, or the machine halts if the
  counter has one cell (`bot_in`, `bot_in_halt`);
* bottom cursor, crossing: the counter gets one cell (`bot_x`), then the top moves; after the last
  block the counter becomes a new block and the check ends (`bot_end`).

`rounds` puts these together for whole lists of blocks.
-/
namespace ConjectureMachines.HardyLittlewood2

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The top cursor is about to move: `Tf` on its mark, `a` ones of its block on the left and `b` on the
right; then the full blocks `mid`, the block of the bottom cursor (gap `gb + 2`, mark on the 2nd cell),
the full blocks `rt`, and the counter of `e` cells. -/
def TopCfg (LT : ListBlank (Fin 2)) (a b : ℕ) (mid : List ℕ) (gb : ℕ) (rt : List ℕ) (e : ℕ) : Cfg 50 2 :=
  ⟨qTf, ⟨0, rep 1 a LT, rep 1 b (((RW mid (MB gb (RW rt (ER e)))).cons 0).cons 0)⟩⟩

/-- The bottom cursor is about to move: `Bf` on its mark, `a` ones of its block on the left and `b` on
the right; then the full blocks `rt` and the counter of `e` cells. -/
def BotCfg (LB : ListBlank (Fin 2)) (a b : ℕ) (rt : List ℕ) (e : ℕ) : Cfg 50 2 :=
  ⟨qBf, ⟨0, rep 1 a LB, rep 1 b (((RW rt (ER e)).cons 0).cons 0)⟩⟩

/-- The machine reaches its halting cell: `Zs` reading `0`. -/
def HaltFrom (c : Cfg 50 2) : Prop := ∃ c', Run m50 c c' ∧ c'.state = qZs ∧ c'.tape.head = 0

theorem ER_succ' (e : ℕ) : ((rep 1 e (B0.cons 1)).cons 0).cons 0 = ER (e + 1) := by
  unfold ER
  rw [rep_succ' 1 e B0]

theorem AQ_top0 (b : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qAQ1, mkL (MBL b L) R⟩ ⟨qTf, ⟨0, rep 1 1 L, rep 1 (b + 1) ((R.cons 0).cons 0)⟩⟩ :=
  AQ_top 0 (b + 1) L R

theorem SR_bot0 (b : ℕ) (L R : ListBlank (Fin 2)) :
    Run m50 ⟨qSR1, mkL (MBL b L) R⟩ ⟨qBf, ⟨0, rep 1 1 L, rep 1 (b + 1) ((R.cons 0).cons 0)⟩⟩ :=
  SR_bot 0 (b + 1) L R

/-! ## One move with its trip -/

/-- The top cursor steps inside its block; the trip adds one cell to the counter. -/
theorem top_in (LT : ListBlank (Fin 2)) (a b : ℕ) (mid : List ℕ) (gb : ℕ) (rt : List ℕ) (e : ℕ)
    (hmid : ∀ g ∈ mid, 1 ≤ g) :
    Run m50 (TopCfg LT (a + 1) (b + 2) mid gb rt (e + 1)) (TopCfg LT (a + 1 + 1) (b + 1) mid gb rt (e + 1 + 1)) := by
  unfold TopCfg
  refine Run.trans (Tf_in (a + 1) b _ _) ?_
  refine Run.trans (H1s_block (b + 1) _ _) ?_
  refine Run.trans (walkS mid hmid _ _) ?_
  refine Run.trans (passS_mark gb _ _) ?_
  refine Run.trans (walkA rt _ _) ?_
  refine Run.trans (addEnd e _) ?_
  refine Run.trans (AR_back (e + 1) _ _) ?_
  refine Run.trans (searchAR rt.reverse _ _) ?_
  refine Run.trans (AR_mark gb _ _ (LW_head _ _ (head_cons' 0 _))) ?_
  refine Run.trans (searchAQ mid.reverse _ _) ?_
  refine Run.trans (AQ_top (a + 1) (b + 1) _ _) (Run.eq ?_)
  rw [List.reverse_reverse, List.reverse_reverse, ER_succ']

/-- The top cursor crosses to the next block; the trip takes one cell from the counter. -/
theorem top_x (LT : ListBlank (Fin 2)) (a g : ℕ) (mid : List ℕ) (gb : ℕ) (rt : List ℕ) (e : ℕ)
    (hrt : ∀ x ∈ rt, 1 ≤ x) :
    Run m50 (TopCfg LT (a + 1) 1 ((g + 2) :: mid) gb rt (e + 2))
      (BotCfg (LW mid.reverse (MBL g (LW [a + 2] LT))) 1 (gb + 1) rt (e + 1)) := by
  unfold TopCfg BotCfg
  show Run m50 ⟨qTf, ⟨0, rep 1 (a + 1) LT,
    (((rep 1 (g + 1 + 2) (((RW mid (MB gb (RW rt (ER (e + 2))))).cons 0).cons 0)).cons 0).cons 0).cons 1⟩⟩ _
  refine Run.trans (Tf_x (a + 1) (g + 1) _ _) ?_
  refine Run.trans (H1a_block (g + 1) _ _) ?_
  show Run m50 ⟨qH3a, Tape.mk' (MBL g (LW [a + 2] LT)) _⟩ _
  refine Run.trans (walkA mid _ _) ?_
  refine Run.trans (passA_mark gb _ _) ?_
  refine Run.trans (walkS rt hrt _ _) ?_
  refine Run.trans (subEnd e _) ?_
  refine Run.trans (SR_back e _ _) ?_
  refine Run.trans (searchSR rt.reverse _ _) ?_
  refine Run.trans (SR_bot0 gb _ _) (Run.eq ?_)
  rw [List.reverse_reverse, ER_succ']

/-- The bottom cursor steps inside its block; the trip takes one cell from a counter of at least two. -/
theorem bot_in (LB : ListBlank (Fin 2)) (a b : ℕ) (rt : List ℕ) (e : ℕ) (hrt : ∀ x ∈ rt, 1 ≤ x) :
    Run m50 (BotCfg LB (a + 1) (b + 2) rt (e + 2)) (BotCfg LB (a + 1 + 1) (b + 1) rt (e + 1)) := by
  unfold BotCfg
  refine Run.trans (Bf_in (a + 1) b _ _) ?_
  refine Run.trans (H1s_block (b + 1) _ _) ?_
  refine Run.trans (walkS rt hrt _ _) ?_
  refine Run.trans (subEnd e _) ?_
  refine Run.trans (SR_back e _ _) ?_
  refine Run.trans (searchSR rt.reverse _ _) ?_
  refine Run.trans (SR_bot (a + 1) (b + 1) _ _) (Run.eq ?_)
  rw [List.reverse_reverse, ER_succ']

/-- The bottom cursor steps inside its block with a counter of one cell: the machine halts. -/
theorem bot_in_halt (LB : ListBlank (Fin 2)) (a b : ℕ) (rt : List ℕ) (hrt : ∀ x ∈ rt, 1 ≤ x) :
    HaltFrom (BotCfg LB (a + 1) (b + 2) rt 1) := by
  unfold BotCfg
  exact ⟨_, Run.trans (Bf_in (a + 1) b _ _) (Run.trans (H1s_block (b + 1) _ _)
    (Run.trans (walkS rt hrt _ _) (subHalt _))), rfl, rfl⟩

/-- The bottom cursor crosses to the next block; the trip adds one cell to the counter, and the top
cursor (mark on the 2nd cell of a block of gap `g + 2`) is next. -/
theorem bot_x (LT : ListBlank (Fin 2)) (g : ℕ) (midr : List ℕ) (a g2 : ℕ) (rt : List ℕ) (e : ℕ) :
    Run m50 (BotCfg (LW midr (MBL g LT)) (a + 1) 1 ((g2 + 2) :: rt) (e + 1))
      (TopCfg LT 1 (g + 1) (midr.reverse ++ [a + 2]) g2 rt (e + 1 + 1)) := by
  unfold BotCfg TopCfg
  show Run m50 ⟨qBf, ⟨0, rep 1 (a + 1) (LW midr (MBL g LT)),
    (((rep 1 (g2 + 1 + 2) (((RW rt (ER (e + 1))).cons 0).cons 0)).cons 0).cons 0).cons 1⟩⟩ _
  refine Run.trans (Bf_x (a + 1) (g2 + 1) _ _) ?_
  refine Run.trans (H1a_block (g2 + 1) _ _) ?_
  show Run m50 ⟨qH3a, Tape.mk' (MBL g2 (LW ((a + 2) :: midr) (MBL g LT))) _⟩ _
  refine Run.trans (walkA rt _ _) ?_
  refine Run.trans (addEnd e _) ?_
  refine Run.trans (AR_back (e + 1) _ _) ?_
  refine Run.trans (searchAR rt.reverse _ _) ?_
  refine Run.trans (AR_mark g2 _ _ (LW_head _ _ (MBL_head _ _))) ?_
  refine Run.trans (searchAQ ((a + 2) :: midr) _ _) ?_
  refine Run.trans (AQ_top0 g LT _) (Run.eq ?_)
  rw [List.reverse_reverse, List.reverse_cons, ER_succ']

/-- What stands to the left of the first block during a check: `M` with `m + 1` cells, then `000`. -/
def XM (m : ℕ) : ListBlank (Fin 2) := (((rep 1 (m + 1) B0).cons 0).cons 0).cons 0

theorem XM_head (m : ℕ) : (XM m).head = 0 := head_cons' 0 _

theorem RW_last (hs : List ℕ) (g : ℕ) : RW (hs ++ [g]) B0 = RW hs (rep 1 (g + 1) B0) := by
  rw [RW_append, RW_single, B0_cons_zero, B0_cons_zero]

/-- The test of the number `k + 1` (`D` on the last cell of `M`), with `c` cells in `C`, the full blocks
`tops` (newest gap first, without the oldest), the block `101` of the oldest gap `2` with the parked
cursor, and the blocks `bots` (oldest gap first). -/
def TestCfg (k c : ℕ) (tops bots : List ℕ) : Cfg 50 2 :=
  ⟨qD, ⟨1, rep 1 k B0, (rep 1 c (((RW tops (MB 0 (RW bots B0))).cons 0).cons 0)).cons 0⟩⟩

/-- The bottom cursor leaves the last block: the check is over and the next test starts. -/
theorem bot_end (m : ℕ) (dn : List ℕ) (midr : List ℕ) (a e : ℕ) :
    Run m50 (BotCfg (LW midr (MBL 0 (LW dn (XM m)))) (a + 1) 1 [] (e + 1))
      (TestCfg m 0 dn.reverse (midr.reverse ++ [a + 2, e + 2])) := by
  have key : RW (midr.reverse ++ [a + 2, e + 2]) B0 = RW ((a + 2) :: midr).reverse (rep 1 (e + 1 + 2) B0) := by
    rw [List.reverse_cons, show midr.reverse ++ [a + 2, e + 2] = (midr.reverse ++ [a + 2]) ++ [e + 2] by simp,
      RW_last]
  unfold BotCfg TestCfg
  rw [key]
  show Run m50 ⟨qBf, ⟨0, rep 1 (a + 1) (LW midr (MBL 0 (LW dn (XM m)))), (((ER (e + 1)).cons 0).cons 0).cons 1⟩⟩ _
  refine Run.trans (Bf_end (a + 1) (e + 1) _) ?_
  refine Run.trans (searchAR ((a + 2) :: midr) (MBL 0 (LW dn (XM m))) _) ?_
  refine Run.trans (AR_mark 0 _ _ (LW_head _ _ (XM_head m))) ?_
  refine Run.trans (searchAQ dn _ _) ?_
  exact endTail m _

/-! ## Several moves -/

theorem top_ins (LT : ListBlank (Fin 2)) (mid : List ℕ) (gb : ℕ) (rt : List ℕ) (hmid : ∀ g ∈ mid, 1 ≤ g) :
    ∀ (b a e : ℕ), Run m50 (TopCfg LT (a + 1) (b + 1) mid gb rt (e + 1))
      (TopCfg LT (a + 1 + b) 1 mid gb rt (e + 1 + b)) := by
  intro b
  induction b with
  | zero => intro a e; exact Run.refl _
  | succ b ih =>
    intro a e
    refine Run.trans (top_in LT a b mid gb rt e hmid) ?_
    refine Run.trans (ih (a + 1) (e + 1)) (Run.eq ?_)
    have h1 : a + 1 + 1 + b = a + 1 + (b + 1) := by omega
    have h2 : e + 1 + 1 + b = e + 1 + (b + 1) := by omega
    rw [h1, h2]

theorem bot_ins (LB : ListBlank (Fin 2)) (rt : List ℕ) (hrt : ∀ x ∈ rt, 1 ≤ x) :
    ∀ (b a e : ℕ), Run m50 (BotCfg LB (a + 1) (b + 1) rt (e + 1 + b)) (BotCfg LB (a + 1 + b) 1 rt (e + 1)) := by
  intro b
  induction b with
  | zero => intro a e; exact Run.refl _
  | succ b ih =>
    intro a e
    have h : e + 1 + (b + 1) = (e + b) + 2 := by omega
    rw [h]
    refine Run.trans (bot_in LB a b rt (e + b) hrt) ?_
    have h2 : e + b + 1 = e + 1 + b := by omega
    rw [h2]
    refine Run.trans (ih (a + 1) e) (Run.eq ?_)
    have h3 : a + 1 + 1 + b = a + 1 + (b + 1) := by omega
    rw [h3]

theorem bot_ins_halt (LB : ListBlank (Fin 2)) (rt : List ℕ) (hrt : ∀ x ∈ rt, 1 ≤ x) :
    ∀ (e a b : ℕ), e ≤ b → HaltFrom (BotCfg LB (a + 1) (b + 2) rt (e + 1)) := by
  intro e
  induction e with
  | zero => intro a b _; exact bot_in_halt LB a b rt hrt
  | succ e ih =>
    intro a b hb
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨c, hc, h1, h2⟩ := ih (a + 1) b' (by omega)
    exact ⟨c, Run.trans (bot_in LB a (b' + 1) rt e hrt) hc, h1, h2⟩

/-- The top cursor finishes its block and crosses. -/
theorem round_top (LT : ListBlank (Fin 2)) (a b g : ℕ) (mid : List ℕ) (gb : ℕ) (rt : List ℕ) (e : ℕ)
    (hmid : ∀ x ∈ mid, 1 ≤ x) (hrt : ∀ x ∈ rt, 1 ≤ x) :
    Run m50 (TopCfg LT (a + 1) (b + 1) ((g + 2) :: mid) gb rt (e + 2))
      (BotCfg (LW mid.reverse (MBL g (LW [a + b + 2] LT))) 1 (gb + 1) rt (e + b + 1)) := by
  have hm : ∀ x ∈ (g + 2) :: mid, 1 ≤ x := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact hmid x hx
  have h := top_ins LT ((g + 2) :: mid) gb rt hm b a (e + 1)
  have h1 : e + 1 + 1 + b = (e + b) + 2 := by omega
  have h2 : a + 1 + b = (a + b) + 1 := by omega
  rw [h1, h2] at h
  exact Run.trans h (top_x LT (a + b) g mid gb rt (e + b) hrt)

/-- The bottom cursor's steps inside its block need more cells than the counter has: the machine halts. -/
theorem bot_halt (LB : ListBlank (Fin 2)) (gb : ℕ) (rt : List ℕ) (E : ℕ) (hrt : ∀ x ∈ rt, 1 ≤ x) (h : E < gb) :
    HaltFrom (BotCfg LB 1 (gb + 1) rt (E + 1)) := by
  obtain ⟨gb', rfl⟩ : ∃ gb', gb = gb' + 1 := ⟨gb - 1, by omega⟩
  exact bot_ins_halt LB rt hrt E 0 gb' (by omega)

/-- The bottom cursor's steps inside its block, with enough cells in the counter. -/
theorem bot_run (LB : ListBlank (Fin 2)) (gb : ℕ) (rt : List ℕ) (E : ℕ) (hrt : ∀ x ∈ rt, 1 ≤ x) (h : gb ≤ E) :
    Run m50 (BotCfg LB 1 (gb + 1) rt (E + 1)) (BotCfg LB (gb + 1) 1 rt (E - gb + 1)) := by
  have h0 := bot_ins LB rt hrt gb 0 (E - gb)
  have h1 : E - gb + 1 + gb = E + 1 := by omega
  have h2 : 0 + 1 + gb = gb + 1 := by omega
  rw [h1, h2] at h0
  exact h0

/-! ## The rounds -/

/-- The halting test in terms of the lists: `S` is the running sum, `ts` the gaps the top cursor still
has to cross, `x :: bs` the gaps of the bottom cursor from its block on. The check halts when the sum
of the top is below the sum of the bottom at the end of some block of the bottom. -/
def hb : ℕ → List ℕ → List ℕ → Prop
  | _, _, [] => False
  | S, [], x :: _ => S < x
  | S, t :: ts, x :: bs => S < x ∨ hb (S + t - x) ts bs

/-- The rounds of a check, from a turn of the top cursor on. The top cursor still crosses `tops` and
then stays in the block `101`; `dbs` are blocks the bottom cursor has passed; `gb + 2` is the gap of the
bottom cursor's block and `rt` are the gaps after it. The machine halts if `hb` holds; if not, the check
ends and the next test starts, with one more block at the right end. -/
theorem rounds (m : ℕ) : ∀ (rt tops dbs dn : List ℕ) (a b gb e : ℕ), tops.length = rt.length →
    (∀ g ∈ tops, 2 ≤ g) → (∀ g ∈ dbs, 1 ≤ g) → (∀ g ∈ rt, 2 ≤ g) →
    (hb (e + b + 2) tops ((gb + 2) :: rt) →
      HaltFrom (TopCfg (LW dn (XM m)) (a + 1) (b + 1) (tops ++ 2 :: dbs) gb rt (e + 2))) ∧
    (¬ hb (e + b + 2) tops ((gb + 2) :: rt) → ∃ gn, gn + (gb + 2) + rt.sum = e + b + 2 + tops.sum + 2 ∧
      Run m50 (TopCfg (LW dn (XM m)) (a + 1) (b + 1) (tops ++ 2 :: dbs) gb rt (e + 2))
        (TestCfg m 0 (dn.reverse ++ (a + b + 2) :: tops) (dbs ++ (gb + 2) :: rt ++ [gn]))) := by
  intro rt
  induction rt with
  | nil =>
    intro tops dbs dn a b gb e hlen htops hdbs hrt
    have ht : tops = [] := List.length_eq_zero_iff.1 hlen
    subst ht
    have hr0 : ∀ x ∈ ([] : List ℕ), 1 ≤ x := by intro x hx; cases hx
    have hP := round_top (LW dn (XM m)) a b 0 dbs gb [] e hdbs hr0
    constructor
    · intro h
      have h' : e + b < gb := by
        have : e + b + 2 < gb + 2 := h
        omega
      obtain ⟨c, hc, h1, h2⟩ := bot_halt (LW dbs.reverse (MBL 0 (LW [a + b + 2] (LW dn (XM m))))) gb [] (e + b) hr0 h'
      exact ⟨c, Run.trans hP hc, h1, h2⟩
    · intro h
      have h' : gb ≤ e + b := by
        have : ¬ e + b + 2 < gb + 2 := h
        omega
      refine ⟨e + b - gb + 2, by simp; omega, ?_⟩
      refine Run.trans hP ?_
      refine Run.trans (bot_run _ gb [] (e + b) hr0 h') ?_
      have hE := bot_end m ((a + b + 2) :: dn) dbs.reverse gb (e + b - gb)
      rw [List.reverse_reverse, List.reverse_cons] at hE
      have e5 : LW [a + b + 2] (LW dn (XM m)) = LW ((a + b + 2) :: dn) (XM m) := rfl
      rw [e5]
      simpa using hE
  | cons r rt ih =>
    intro tops dbs dn a b gb e hlen htops hdbs hrt
    obtain ⟨t, tops', rfl⟩ : ∃ t tops', tops = t :: tops' := by
      cases tops with
      | nil => simp at hlen
      | cons t tops' => exact ⟨t, tops', rfl⟩
    have ht2 : 2 ≤ t := htops t (List.mem_cons_self ..)
    have hr2 : 2 ≤ r := hrt r (List.mem_cons_self ..)
    obtain ⟨g, rfl⟩ : ∃ g, t = g + 2 := ⟨t - 2, by omega⟩
    obtain ⟨g2, rfl⟩ : ∃ g2, r = g2 + 2 := ⟨r - 2, by omega⟩
    have htops' : ∀ x ∈ tops', 2 ≤ x := fun x hx => htops x (List.mem_cons_of_mem _ hx)
    have hrt' : ∀ x ∈ rt, 2 ≤ x := fun x hx => hrt x (List.mem_cons_of_mem _ hx)
    have hlen' : tops'.length = rt.length := by simpa using hlen
    have hmid : ∀ x ∈ tops' ++ 2 :: dbs, 1 ≤ x := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · have := htops' x hx; omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact hdbs x hx
    have hr1 : ∀ x ∈ (g2 + 2) :: rt, 1 ≤ x := by
      intro x hx
      have := hrt x hx
      omega
    have hP := round_top (LW dn (XM m)) a b g (tops' ++ 2 :: dbs) gb ((g2 + 2) :: rt) e hmid hr1
    have hdbs' : ∀ x ∈ dbs ++ [gb + 2], 1 ≤ x := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hdbs x hx
      · have : x = gb + 2 := by simpa using hx
        omega
    have hI := ih tops' (dbs ++ [gb + 2]) ((a + b + 2) :: dn) 0 g g2 (e + b - gb) hlen' htops' hdbs' hrt'
    -- the turn of the top cursor after one round
    have hX : gb ≤ e + b → Run m50 (TopCfg (LW dn (XM m)) (a + 1) (b + 1) ((g + 2) :: tops' ++ 2 :: dbs) gb ((g2 + 2) :: rt) (e + 2))
        (TopCfg (LW ((a + b + 2) :: dn) (XM m)) (0 + 1) (g + 1) (tops' ++ 2 :: (dbs ++ [gb + 2])) g2 rt (e + b - gb + 2)) := by
      intro h'
      refine Run.trans hP ?_
      refine Run.trans (bot_run _ gb ((g2 + 2) :: rt) (e + b) hr1 h') ?_
      have hx := bot_x (LW [a + b + 2] (LW dn (XM m))) g (tops' ++ 2 :: dbs).reverse gb g2 rt (e + b - gb)
      rw [List.reverse_reverse] at hx
      have e1 : tops' ++ 2 :: dbs ++ [gb + 2] = tops' ++ 2 :: (dbs ++ [gb + 2]) := by simp
      rw [e1] at hx
      exact hx
    constructor
    · intro h
      rcases Nat.lt_or_ge (e + b) gb with h' | h'
      · obtain ⟨c, hc, h1, h2⟩ := bot_halt (LW (tops' ++ 2 :: dbs).reverse (MBL g (LW [a + b + 2] (LW dn (XM m))))) gb
          ((g2 + 2) :: rt) (e + b) hr1 h'
        exact ⟨c, Run.trans hP hc, h1, h2⟩
      · have hh : hb (e + b - gb + g + 2) tops' ((g2 + 2) :: rt) := by
          have h0 : e + b + 2 < gb + 2 ∨ hb (e + b + 2 + (g + 2) - (gb + 2)) tops' ((g2 + 2) :: rt) := h
          rcases h0 with h0 | h0
          · omega
          · have e2 : e + b + 2 + (g + 2) - (gb + 2) = e + b - gb + g + 2 := by omega
            rw [e2] at h0
            exact h0
        obtain ⟨c, hc, h1, h2⟩ := hI.1 hh
        exact ⟨c, Run.trans (hX h') hc, h1, h2⟩
    · intro h
      have h0 : ¬ (e + b + 2 < gb + 2 ∨ hb (e + b + 2 + (g + 2) - (gb + 2)) tops' ((g2 + 2) :: rt)) := h
      have h' : gb ≤ e + b := by
        by_contra hc
        exact h0 (Or.inl (by omega))
      have hh : ¬ hb (e + b - gb + g + 2) tops' ((g2 + 2) :: rt) := by
        intro hc
        have e2 : e + b + 2 + (g + 2) - (gb + 2) = e + b - gb + g + 2 := by omega
        exact h0 (Or.inr (by rw [e2]; exact hc))
      obtain ⟨gn, hsum, hrun⟩ := hI.2 hh
      refine ⟨gn, by simp at hsum ⊢; omega, ?_⟩
      refine Run.trans (hX h') ?_
      have e3 : ((a + b + 2) :: dn).reverse ++ (0 + g + 2) :: tops' = dn.reverse ++ (a + b + 2) :: (g + 2) :: tops' := by
        simp
      have e4 : dbs ++ [gb + 2] ++ (g2 + 2) :: rt ++ [gn] = dbs ++ (gb + 2) :: (g2 + 2) :: rt ++ [gn] := by simp
      rw [e3, e4] at hrun
      exact hrun

end ConjectureMachines.HardyLittlewood2
