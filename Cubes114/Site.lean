import Cubes114.Reg

/-! # Gadget sites and the register-machine step they implement -/

namespace Cubes114

set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
open ConjectureMachines
open StateTransition

section
variable {N : ℕ}

instance leftChainDec (M : Machine N 2) : ∀ (cs : List (Fin N)) (e : Fin N), Decidable (LeftChain M cs e)
  | [], _ => isFalse (fun h => h)
  | [c], e => inferInstanceAs (Decidable (_ ∧ _))
  | c :: c' :: cs, e =>
    have := leftChainDec M (c' :: cs) e
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def pick2 (a b : Fin N) : Fin 2 → Fin N := fun i => if i = 0 then a else b

/-- a gadget of the machine, entered in the state it is filed under; all its other states are named -/
inductive Site (N : ℕ)
  | hopR (e : Fin N)
  | hopL (b c0 : Fin N) (cs : List (Fin N)) (e : Fin N)
  | incLast (b e : Fin N)
  | incGen (c1 c0 r0 r1 f g e : Fin N)
  | decLast (d1 d2 zl z0 sc w rr n : Fin N)
  | decGen (d1 d2 z1 z2 z3 sk r0 r1 f g e z0 R0 R1 W0 W1 P0 P1 : Fin N)
  | jz (s1 s2 zl nl z n : Fin N)
  | xferR (s1 s2 zl z0 sc w y zz r n : Fin N)
  | xferL (s1 s2 zl z0 t1 t0 y u n : Fin N)
  | nop (b e : Fin N)
  | halt

/-- the table has the cells of the gadget -/
def Site.ok (M : Machine N 2) (s : Fin N) : Site N → Prop
  | .hopR e => HopR M s e
  | .hopL b c0 cs e => HopL M s b c0 cs e
  | .incLast b e => IncLast M s b e
  | .incGen c1 c0 r0 r1 f g e => IncGen M s c1 c0 r0 r1 f g e
  | .decLast d1 d2 zl z0 sc w rr n => DecLast M s d1 d2 zl z0 sc w rr n
  | .decGen d1 d2 z1 z2 z3 sk r0 r1 f g e z0 R0 R1 W0 W1 P0 P1 =>
      DecGen M s d1 d2 z1 z2 z3 sk r0 r1 f g e z0 (pick2 R0 R1) (pick2 W0 W1) (pick2 P0 P1)
  | .jz s1 s2 zl nl z n => JZ M s s1 s2 zl nl z n
  | .xferR s1 s2 zl z0 sc w y zz r n => XferR M s s1 s2 zl z0 sc w y zz r n
  | .xferL s1 s2 zl z0 t1 t0 y u n => XferL M s s1 s2 zl z0 t1 t0 y u n
  | .nop b e => M.transition s 1 = some (1, .right, b) ∧ M.transition b 1 = some (1, .left, e)
  | .halt => True

instance (M : Machine N 2) (s e : Fin N) : Decidable (HopR M s e) := by unfold HopR; infer_instance
instance (M : Machine N 2) (a b c0 : Fin N) (cs : List (Fin N)) (e : Fin N) : Decidable (HopL M a b c0 cs e) := by
  unfold HopL; infer_instance
instance (M : Machine N 2) (a b e : Fin N) : Decidable (IncLast M a b e) := by unfold IncLast; infer_instance
instance (M : Machine N 2) (i0 c1 c0 r0 r1 f g e : Fin N) : Decidable (IncGen M i0 c1 c0 r0 r1 f g e) := by
  unfold IncGen; infer_instance
instance (M : Machine N 2) (d0 d1 d2 zl z0 sc w rr n : Fin N) : Decidable (DecLast M d0 d1 d2 zl z0 sc w rr n) := by
  unfold DecLast; infer_instance
instance (M : Machine N 2) (Rf Wf Pf : Fin 2 → Fin N) (sk : Fin N) : Decidable (DecShift M Rf Wf Pf sk) := by
  unfold DecShift; infer_instance
instance (M : Machine N 2) (d0 d1 d2 z1 z2 z3 sk r0 r1 f g e z0 : Fin N) (Rf Wf Pf : Fin 2 → Fin N) :
    Decidable (DecGen M d0 d1 d2 z1 z2 z3 sk r0 r1 f g e z0 Rf Wf Pf) := by
  unfold DecGen; infer_instance
instance (M : Machine N 2) (s0 s1 s2 zl nl z n : Fin N) : Decidable (JZ M s0 s1 s2 zl nl z n) := by
  unfold JZ; infer_instance
instance (M : Machine N 2) (s0 s1 s2 zl z0 sc w y zz r n : Fin N) : Decidable (XferR M s0 s1 s2 zl z0 sc w y zz r n) := by
  unfold XferR; infer_instance
instance (M : Machine N 2) (s0 s1 s2 zl z0 t1 t0 y u n : Fin N) : Decidable (XferL M s0 s1 s2 zl z0 t1 t0 y u n) := by
  unfold XferL; infer_instance

instance siteOkDec (M : Machine N 2) (s : Fin N) : (σ : Site N) → Decidable (σ.ok M s)
  | .hopR e => inferInstanceAs (Decidable (HopR M s e))
  | .hopL b c0 cs e => inferInstanceAs (Decidable (HopL M s b c0 cs e))
  | .incLast b e => inferInstanceAs (Decidable (IncLast M s b e))
  | .incGen c1 c0 r0 r1 f g e => inferInstanceAs (Decidable (IncGen M s c1 c0 r0 r1 f g e))
  | .decLast d1 d2 zl z0 sc w rr n => inferInstanceAs (Decidable (DecLast M s d1 d2 zl z0 sc w rr n))
  | .decGen d1 d2 z1 z2 z3 sk r0 r1 f g e z0 R0 R1 W0 W1 P0 P1 =>
      inferInstanceAs (Decidable (DecGen M s d1 d2 z1 z2 z3 sk r0 r1 f g e z0 (pick2 R0 R1) (pick2 W0 W1) (pick2 P0 P1)))
  | .jz s1 s2 zl nl z n => inferInstanceAs (Decidable (JZ M s s1 s2 zl nl z n))
  | .xferR s1 s2 zl z0 sc w y zz r n => inferInstanceAs (Decidable (XferR M s s1 s2 zl z0 sc w y zz r n))
  | .xferL s1 s2 zl z0 t1 t0 y u n => inferInstanceAs (Decidable (XferL M s s1 s2 zl z0 t1 t0 y u n))
  | .nop b e => inferInstanceAs (Decidable (_ ∧ _))
  | .halt => isTrue trivial

/-- the register-machine step of a gadget: the next state, the cursor and the registers (`none`: not defined) -/
def Site.next : Site N → ℕ → R12 → Option (Fin N × ℕ × R12)
  | .hopR e, c, r => if c < 11 then some (e, c + 1, r) else none
  | .hopL _ _ cs e, c, r => if cs.length + 1 ≤ c ∧ c < 12 then some (e, c - (cs.length + 1), r) else none
  | .incLast _ e, c, r => if c = 11 then some (e, c, r.set c (r.get c + 1)) else none
  | .incGen _ _ _ _ _ _ e, c, r => if c < 11 then some (e, c, r.set c (r.get c + 1)) else none
  | .decLast _ _ _ z0 _ _ _ n, c, r =>
      if c = 11 then (if r.get c = 0 then some (z0, c, r) else some (n, c, r.set c (r.get c - 1))) else none
  | .decGen _ _ _ _ _ _ _ _ _ _ e z0 _ _ _ _ _ _, c, r =>
      if c < 11 then (if r.get c = 0 then some (z0, c, r) else some (e, c, r.set c (r.get c - 1))) else none
  | .jz _ _ _ _ z n, c, r => if c < 12 then (if r.get c = 0 then some (z, c, r) else some (n, c, r)) else none
  | .xferR _ _ _ z0 _ _ _ _ _ n, c, r =>
      if c < 11 then
        (if r.get c = 0 then some (z0, c, r)
         else some (n, c, (r.set c (r.get c - 1)).set (c + 1) (r.get (c + 1) + 1)))
      else none
  | .xferL _ _ _ z0 _ _ _ _ n, c, r =>
      if 1 ≤ c ∧ c < 12 then
        (if r.get c = 0 then some (z0, c, r)
         else some (n, c, (r.set (c - 1) (r.get (c - 1) + 1)).set c (r.get c - 1)))
      else none
  | .nop _ e, c, r => if c < 12 then some (e, c, r) else none
  | .halt, _, _ => none

section sim
open R12

theorem drop_cons (r : R12) {c : ℕ} (hc : c < 12) :
    r.toList.drop c = r.get c :: r.toList.drop (c + 1) := by
  cases12 hc <;> rfl

theorem len12 (r : R12) : r.toList.length = 12 := rfl

theorem nopGad (M : Machine N 2) {a b e : Fin N} (h1 : M.transition a 1 = some (1, .right, b))
    (h2 : M.transition b 1 = some (1, .left, e)) (pre : List ℕ) (v : ℕ) (post : List ℕ) :
    Reaches (step M) ⟨a, lay pre (v :: post)⟩ ⟨e, lay pre (v :: post)⟩ := by
  have e1 : lay pre (v :: post) = Tape.mk₂ (encL pre) (1 :: 1 :: (List.replicate v 1 ++ sepR post)) := by
    simp [lay, encR_cons, blk, List.replicate_succ]
  rw [e1]
  have s1 := stepR M (encL pre) (1 :: 1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h1)
  refine Reaches.trans' (reach_of_step M s1) ?_
  simp only [List.tail_cons]
  have s2 := stepL M (1 :: encL pre) (1 :: (List.replicate v 1 ++ sepR post)) (by simpa using h2)
  have := reach_of_step M s2
  simpa using this

theorem Site.sim (M : Machine N 2) (s : Fin N) :
    ∀ (σ : Site N) (c : ℕ) (r : R12) (s' : Fin N) (c' : ℕ) (r' : R12),
      σ.ok M s → σ.next c r = some (s', c', r') →
      Reaches (step M) ⟨s, layAt c r.toList⟩ ⟨s', layAt c' r'.toList⟩ := by
  intro σ c r s' c' r' hok hn
  cases σ with
  | hopR e =>
    simp only [Site.next] at hn
    split_ifs at hn with h
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      rw [lay_get2 r (by omega), lay_get2L r (by omega)]
      exact Cubes114.hopR M hok _ _ _ _
  | hopL b c0 cs e =>
    simp only [Site.next] at hn
    split_ifs at hn with h
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      obtain ⟨e1, e2⟩ := lay_hopL r h.1 h.2
      rw [e1, e2]
      refine Cubes114.hopL M hok _ _ _ ?_ ?_
      · simp only [List.length_take, List.length_reverse, len12]; omega
      · intro hh
        have := congrArg List.length hh
        simp only [List.length_drop, len12, List.length_nil] at this
        omega
  | incLast b e =>
    simp only [Site.next] at hn
    split_ifs at hn with h
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      subst h
      rw [lay_get r (by omega), lay_set r (by omega)]
      exact Cubes114.incLast M hok _ _
  | incGen c1 c0 r0 r1 f g e =>
    simp only [Site.next] at hn
    split_ifs at hn with h
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      rw [lay_get r (by omega), lay_set r (by omega), drop_cons r (c := c + 1) (by omega)]
      exact Cubes114.incGen M hok _ _ _ _
  | decLast d1 d2 zl z0 sc w rr n =>
    simp only [Site.next] at hn
    split_ifs at hn with h h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      subst h
      rw [lay_get r (by omega), h0]
      exact decLast_zero M hok _ _
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      subst h
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [lay_get r (by omega), lay_set r (by omega), hu]
      have e1 : r.toList.drop (11 + 1) = [] := rfl
      rw [e1]
      simpa using decLast_pos M hok _ u
  | decGen d1 d2 z1 z2 z3 sk r0 r1 f g e z0 R0 R1 W0 W1 P0 P1 =>
    simp only [Site.next] at hn
    split_ifs at hn with h h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      rw [lay_get r (by omega), h0, drop_cons r (c := c + 1) (by omega)]
      exact decGen_zero M hok _ _ _
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [lay_get r (by omega), lay_set r (by omega), drop_cons r (c := c + 1) (by omega), hu]
      simpa using decGen_pos M hok _ u _ _
  | jz s1 s2 zl nl z n =>
    simp only [Site.next] at hn
    split_ifs at hn with h h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      rw [lay_get r h, h0]
      exact jzZero M hok _ _
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [lay_get r h, hu]
      exact jzPos M hok _ _ _
  | xferR s1 s2 zl z0 sc w y zz rr n =>
    simp only [Site.next] at hn
    split_ifs at hn with h h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      rw [lay_get2 r (by omega), h0]
      exact xferR_zero M hok _ _
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [lay_get2 r (by omega), lay_set2 r (by omega), hu]
      simpa using xferR_pos M hok _ u (r.get (c + 1)) _
  | xferL s1 s2 zl z0 t1 t0 y u n =>
    simp only [Site.next] at hn
    split_ifs at hn with h h0
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [lay_get2L r (by omega), h0]
      exact xferL_zero M hok _ _
    · simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl, rfl⟩ := hn
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero h0
      simp only [Nat.add_sub_cancel] at *
      rw [lay_get2L r (by omega), lay_set2L r (by omega), hv]
      simpa using xferL_pos M hok _ _ v _
  | nop b e =>
    simp only [Site.next] at hn
    split_ifs at hn with h
    simp only [Option.some.injEq, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl, rfl⟩ := hn
    rw [lay_get r h]
    exact nopGad M hok.1 hok.2 _ _ _
  | halt => simp [Site.next] at hn

end sim

end
end Cubes114
