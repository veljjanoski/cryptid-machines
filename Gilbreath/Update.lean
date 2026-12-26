/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Gilbreath.Blocks
import Gilbreath.NT

/-!
# The update at a prime

The carry is a block with a moving hole: `f` filled cells, the hole, the unused cells. `CC L f k Y` is the
moment when the hole has just been filled and `c` looks at the next cell: `k` unused cells are left, then
the `0` after the carry, then `Y`.

One round moves the hole one cell to the right and
* `eat`: takes the first cell of the next block `B` (when `B` has two or more cells);
* `bounce`: takes the last cell of `B` and starts the block `Z` behind it;
* `grow`: gives one more cell to `Z`.

When no unused cell is left the carry is a finished block of the new list, and what is left of `B`, or
`Z`, is the next carry (`next_eat`, `next_grow`). So a carry of `w + 1` cells and a block of `b + 1` cells
give the next carry of `|w - b| + 1` cells (`carry_step`). After the last block the machine looks at the
last carry: `1 0` (the value `1`) is filled and the next number is tested (`end_ok`); a longer carry halts
the machine (`end_halt`). `update` puts the rounds together.
-/
namespace ConjectureMachines.Gilbreath

open Turing (Dir)
open StateTransition
open ConjectureMachines.Core12

/-- The machine has reached its halting cell: state `k3` reading `1`. -/
def HaltFrom (c : Cfg ND 2) : Prop := ∃ c', Run m39 c c' ∧ c'.state = qk3 ∧ c'.tape.head = 1

/-- State `c` on the cell after the `f` filled cells of the carry; `k` unused cells, a `0`, then `Y`. -/
def CC (L : ListBlank (Fin 2)) (f k : ℕ) (Y : ListBlank (Fin 2)) : Cfg ND 2 :=
  ⟨qc, Tape.mk' (rep 1 f L) (rep 1 k (Y.cons 0))⟩

theorem CC_succ (L : ListBlank (Fin 2)) (f k : ℕ) (Y : ListBlank (Fin 2)) :
    CC L f (k + 1) Y = ⟨qc, ⟨1, rep 1 f L, rep 1 k (Y.cons 0)⟩⟩ := by
  unfold CC
  rw [rep_succ, mk'_cons]

theorem CC_zero (L : ListBlank (Fin 2)) (f : ℕ) (Y : ListBlank (Fin 2)) :
    CC L f 0 Y = ⟨qc, ⟨0, rep 1 f L, Y⟩⟩ := by
  unfold CC
  rw [rep_zero, mk'_cons]

theorem rep_one (a : Fin 2) (L : ListBlank (Fin 2)) : rep a 1 L = L.cons a := rfl

/-- The first half of a round: `c` clears the next unused cell, `j0` runs to the end of the carry. -/
theorem front (L : ListBlank (Fin 2)) (f k : ℕ) (Y : ListBlank (Fin 2)) :
    Run m39 (CC L f (k + 1) Y) ⟨qj1, Tape.mk' ((rep 1 k ((rep 1 f L).cons 0)).cons 0) Y⟩ := by
  rw [CC_succ]
  refine Run.step (sc_1 _ _) ?_
  refine Run.sweep (j0_ones k _ _) ?_
  rw [mk'_cons]
  refine Run.step (sj0_0 _ _) ?_
  exact Run.refl _

/-- The second half of a round: `h1` runs back over the unused cells and fills the hole. -/
theorem back (L : ListBlank (Fin 2)) (f k : ℕ) (R : ListBlank (Fin 2)) :
    Run m39 ⟨qh1, mkL (rep 1 k ((rep 1 f L).cons 0)) R⟩ ⟨qc, Tape.mk' (rep 1 (f + 1) L) (rep 1 k R)⟩ := by
  refine Run.sweep (h1_ones k _ _) ?_
  rw [mkL_cons]
  refine Run.step (sh1_0 _ _) ?_
  exact Run.refl _

/-- A round that eats a cell of the next block (which has at least two cells). -/
theorem eat (L : ListBlank (Fin 2)) (f k b : ℕ) (bs : List ℕ) :
    Run m39 (CC L f (k + 1) (BW ((b + 1) :: bs) B0)) (CC L (f + 1) k (BW (b :: bs) B0)) := by
  refine Run.trans (front L f k _) ?_
  rw [BW_cons (b + 1) bs B0, rep_succ 1 (b + 1), rep_succ 1 b, mk'_cons]
  refine Run.step (sj1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sj2_1 _ _) ?_
  refine Run.trans (rscan bs b _) ?_
  have e : BW bs.reverse (rep 1 b ((((rep 1 k ((rep 1 f L).cons 0)).cons 0).cons 0).cons 1))
      = BW (b :: bs).reverse ((rep 1 k ((rep 1 f L).cons 0)).cons 0) := by
    rw [List.reverse_cons, BW_snoc, rep_succ' 1 b]
  rw [e]
  refine Run.trans (pull' (b :: bs) (List.cons_ne_nil _ _) _ _) ?_
  exact back L f k _

/-- The round that takes the last cell of the next block: the block `Z` starts behind it. -/
theorem bounce (L : ListBlank (Fin 2)) (f k : ℕ) (bs : List ℕ) :
    Run m39 (CC L f (k + 1) (BW (0 :: bs) B0)) (CC L (f + 1) k ((BW (0 :: bs) B0).cons 0)) := by
  refine Run.trans (front L f k _) ?_
  rw [BW_cons 0 bs B0, rep_succ 1 0, rep_zero, mk'_cons]
  refine Run.step (sj1_1 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sj2_0 _ _) ?_
  refine Run.trans (pushA bs _) ?_
  have e : BW bs.reverse ((((rep 1 k ((rep 1 f L).cons 0)).cons 0).cons 0).cons 1)
      = BW (0 :: bs).reverse ((rep 1 k ((rep 1 f L).cons 0)).cons 0) := by
    rw [List.reverse_cons, BW_snoc, rep_succ 1 0, rep_zero]
  rw [e]
  refine Run.trans (lwalk (0 :: bs) (List.cons_ne_nil _ _) _) ?_
  exact back L f k _

/-- A round that gives one more cell to `Z`. -/
theorem grow (L : ListBlank (Fin 2)) (f k z : ℕ) (bs : List ℕ) :
    Run m39 (CC L f (k + 1) ((BW (z :: bs) B0).cons 0)) (CC L (f + 1) k ((BW ((z + 1) :: bs) B0).cons 0)) := by
  refine Run.trans (front L f k _) ?_
  rw [mk'_cons]
  refine Run.step (sj1_0 _ _) ?_
  rw [BW_cons z bs B0, rep_succ 1 z, mk'_cons]
  refine Run.step (sjz_1 _ _) ?_
  refine Run.sweep (pB_ones z _ _) ?_
  rw [mk'_cons]
  refine Run.step (spB_0 _ _) ?_
  refine Run.trans (pushA bs _) ?_
  have e : BW bs.reverse ((rep 1 z ((((rep 1 k ((rep 1 f L).cons 0)).cons 0).cons 0).cons 1)).cons 1)
      = BW ((z + 1) :: bs).reverse ((rep 1 k ((rep 1 f L).cons 0)).cons 0) := by
    rw [List.reverse_cons, BW_snoc, rep_succ 1 (z + 1), rep_succ' 1 z]
  rw [e]
  refine Run.trans (lwalk ((z + 1) :: bs) (List.cons_ne_nil _ _) _) ?_
  exact back L f k _

/-- `n` rounds that eat. -/
theorem eats (L : ListBlank (Fin 2)) (k b : ℕ) (bs : List ℕ) : ∀ (n f K B F : ℕ),
    K = n + k → B = b + n → F = f + n →
    Run m39 (CC L f K (BW (B :: bs) B0)) (CC L F k (BW (b :: bs) B0)) := by
  intro n
  induction n with
  | zero =>
    intro f K B F hK hB hF
    obtain rfl : K = k := by omega
    obtain rfl : B = b := by omega
    obtain rfl : F = f := by omega
    exact Run.refl _
  | succ n ih =>
    intro f K B F hK hB hF
    obtain rfl : K = n + k + 1 := by omega
    obtain rfl : B = b + n + 1 := by omega
    exact Run.trans (eat L f (n + k) (b + n) bs) (ih (f + 1) (n + k) (b + n) F rfl rfl (by omega))

/-- `n` rounds that let `Z` grow. -/
theorem grows (L : ListBlank (Fin 2)) (k : ℕ) (bs : List ℕ) : ∀ (n f z K Z F : ℕ),
    K = n + k → Z = z + n → F = f + n →
    Run m39 (CC L f K ((BW (z :: bs) B0).cons 0)) (CC L F k ((BW (Z :: bs) B0).cons 0)) := by
  intro n
  induction n with
  | zero =>
    intro f z K Z F hK hZ hF
    obtain rfl : K = k := by omega
    obtain rfl : Z = z := by omega
    obtain rfl : F = f := by omega
    exact Run.refl _
  | succ n ih =>
    intro f z K Z F hK hZ hF
    obtain rfl : K = n + k + 1 := by omega
    exact Run.trans (grow L f (n + k) z bs) (ih (f + 1) (z + 1) (n + k) Z F rfl (by omega) (by omega))

/-- No unused cell is left: what is left of the next block is the next carry. -/
theorem next_eat (L : ListBlank (Fin 2)) (f b : ℕ) (bs : List ℕ) :
    Run m39 (CC L f 0 (BW (b :: bs) B0)) (CC ((rep 1 f L).cons 0) 1 b (BW bs B0)) := by
  rw [CC_zero L f, BW_cons b bs B0, rep_succ 1 b]
  refine Run.step (sc_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sxt_1 _ _) ?_
  exact Run.refl _

/-- No unused cell is left: `Z`, with one more cell in front, is the next carry. -/
theorem next_grow (L : ListBlank (Fin 2)) (f z : ℕ) (bs : List ℕ) :
    Run m39 (CC L f 0 ((BW (z :: bs) B0).cons 0)) (CC ((rep 1 f L).cons 0) 1 (z + 1) (BW bs B0)) := by
  rw [CC_zero L f]
  refine Run.step (sc_0 _ _) ?_
  rw [mk'_cons]
  refine Run.step (sxt_0 _ _) ?_
  exact Run.refl _

/-- A carry of `w + 1` cells against a block of `b + 1` cells: the carry is a finished block, and the
next carry has `|w - b| + 1` cells. -/
theorem carry_step (L : ListBlank (Fin 2)) (w b : ℕ) (bs : List ℕ) :
    Run m39 (CC L 1 w (BW (b :: bs) B0)) (CC ((rep 1 (w + 1) L).cons 0) 1 ((w - b) + (b - w)) (BW bs B0)) := by
  rcases Nat.lt_or_ge b w with h | h
  · have h1 : Run m39 (CC L 1 w (BW (b :: bs) B0)) (CC L (b + 1) (w - b - 1 + 1) (BW (0 :: bs) B0)) :=
      eats L (w - b - 1 + 1) 0 bs b 1 w b (b + 1) (by omega) (by omega) (by omega)
    have h2 := bounce L (b + 1) (w - b - 1) bs
    have h3 : Run m39 (CC L (b + 1 + 1) (w - b - 1) ((BW (0 :: bs) B0).cons 0))
        (CC L (w + 1) 0 ((BW ((w - b - 1) :: bs) B0).cons 0)) :=
      grows L 0 bs (w - b - 1) (b + 1 + 1) 0 (w - b - 1) (w - b - 1) (w + 1) (by omega) (by omega) (by omega)
    have h4 := next_grow L (w + 1) (w - b - 1) bs
    have e : (w - b) + (b - w) = w - b - 1 + 1 := by omega
    rw [e]
    exact Run.trans h1 (Run.trans h2 (Run.trans h3 h4))
  · have h1 : Run m39 (CC L 1 w (BW (b :: bs) B0)) (CC L (w + 1) 0 (BW ((b - w) :: bs) B0)) :=
      eats L 0 (b - w) bs w 1 w b (w + 1) (by omega) (by omega) (by omega)
    have h2 := next_eat L (w + 1) (b - w) bs
    have e : (w - b) + (b - w) = b - w := by omega
    rw [e]
    exact Run.trans h1 h2

/-- The last carry is `1 0`: the value `1`. The hole is filled and the walk back ends on `M`. -/
theorem end_ok (fin : List ℕ) (Lm : ListBlank (Fin 2)) :
    Run m39 (CC ((BW fin (Lm.cons 0)).cons 0) 1 1 B0)
      ⟨qD, mkL Lm (((BW (fin.reverse ++ [1]) B0).cons 0).cons 0)⟩ := by
  refine Run.trans (front _ 1 0 B0) ?_
  rw [mk'_B0]
  refine Run.step (sj1_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sjz_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sk1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sk2_0 _ _) ?_
  rw [rep_zero, mkL_cons]
  refine Run.step (sk3_0 _ _) ?_
  rw [rep_one, mkL_cons]
  refine Run.step (sw1_1 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sw1_0 _ _) ?_
  have e : ((((B0.cons 0).cons 0).cons 0).cons 1).cons 1 = BW [1] B0 := by
    rw [BW_single, rep_succ 1 1, rep_one, B0_cons_zero, B0_cons_zero, B0_cons_zero]
  rw [e]
  exact wwalk2 fin [1] Lm

/-- The last carry has unused cells (the value is `2` or more): the machine reaches its halting cell. -/
theorem end_halt (L : ListBlank (Fin 2)) (k : ℕ) : HaltFrom (CC L 1 (k + 2) B0) := by
  refine ⟨⟨qk3, ⟨1, rep 1 k ((rep 1 1 L).cons 0), ((B0.cons 0).cons 0).cons 0⟩⟩, ?_, rfl, rfl⟩
  refine Run.trans (front L 1 (k + 1) B0) ?_
  rw [mk'_B0]
  refine Run.step (sj1_0 _ _) ?_
  rw [mk'_B0]
  refine Run.step (sjz_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sk1_0 _ _) ?_
  rw [mkL_cons]
  refine Run.step (sk2_0 _ _) ?_
  rw [rep_succ 1 k, mkL_cons]
  exact Run.refl _

/-! ## The new list -/

theorem ext_ne_nil (g : ℕ) (S : List ℕ) : ext g S ≠ [] := by
  cases S with
  | nil => exact List.cons_ne_nil _ _
  | cons s S => exact List.cons_ne_nil _ _

theorem ext_nil (g : ℕ) : ext g [] = [g] := rfl

theorem ext_getLast (g s : ℕ) (S : List ℕ) :
    (ext g (s :: S)).getLast? = (ext ((g - s) + (s - g)) S).getLast? := by
  rw [ext_cons]
  obtain ⟨x, xs, h⟩ := List.exists_cons_of_ne_nil (ext_ne_nil ((g - s) + (s - g)) S)
  rw [h, List.getLast?_cons_cons]

/-- The whole update, from the first carry `w` on. `fin` holds the finished blocks, nearest first. The
new list is `ext w bs`. If its last entry is `1` the machine goes back to `M`; if it is `2` or more the
machine halts. -/
theorem update (bs : List ℕ) : ∀ (w : ℕ) (fin : List ℕ) (Lm : ListBlank (Fin 2)),
    ((ext w bs).getLast? = some 1 →
      Run m39 (CC ((BW fin (Lm.cons 0)).cons 0) 1 w (BW bs B0))
        ⟨qD, mkL Lm (((BW (fin.reverse ++ ext w bs) B0).cons 0).cons 0)⟩) ∧
    ((∃ v, (ext w bs).getLast? = some (v + 2)) →
      HaltFrom (CC ((BW fin (Lm.cons 0)).cons 0) 1 w (BW bs B0))) := by
  induction bs with
  | nil =>
    intro w fin Lm
    constructor
    · intro h
      rw [ext_nil, List.getLast?_singleton, Option.some.injEq] at h
      subst h
      exact end_ok fin Lm
    · rintro ⟨v, hv⟩
      rw [ext_nil, List.getLast?_singleton, Option.some.injEq] at hv
      subst hv
      exact end_halt _ v
  | cons b bs ih =>
    intro w fin Lm
    have hstep : Run m39 (CC ((BW fin (Lm.cons 0)).cons 0) 1 w (BW (b :: bs) B0))
        (CC ((BW (w :: fin) (Lm.cons 0)).cons 0) 1 ((w - b) + (b - w)) (BW bs B0)) :=
      carry_step _ w b bs
    obtain ⟨ih1, ih2⟩ := ih ((w - b) + (b - w)) (w :: fin) Lm
    have hl := ext_getLast w b bs
    have hlist : fin.reverse ++ ext w (b :: bs) = (w :: fin).reverse ++ ext ((w - b) + (b - w)) bs := by
      rw [ext_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    constructor
    · intro h
      rw [hl] at h
      rw [hlist]
      exact Run.trans hstep (ih1 h)
    · rintro ⟨v, hv⟩
      rw [hl] at hv
      obtain ⟨c, hc, h1, h2⟩ := ih2 ⟨v, hv⟩
      exact ⟨c, Run.trans hstep hc, h1, h2⟩

end ConjectureMachines.Gilbreath
