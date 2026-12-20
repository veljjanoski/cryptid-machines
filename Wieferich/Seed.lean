/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/
import Wieferich.Round

namespace ConjectureMachines.Wieferich

open Turing (Dir)
open StateTransition

theorem B0_tail' : (B0.tail : ListBlank (Fin 2)) = B0 := rfl

/-- The seed: from the blank tape, the 19 seed states write the layout of the round `m = 1` and the tally of three
marks, and `Z0` brings the head back to `B`. -/
theorem seed : Run m68 ⟨qSd1, ⟨0, B0, B0⟩⟩ (RStart 0 (rep 1 3 B0)) := by
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  go
  simp only [B0_tail']
  have hz : ZOk ([0, 0] ++ blk 0 0 ++ [0, 0] ++ blk 0 0) := by
    simpa [List.append_assoc] using ZOk.append (zok_gapblk 0 0) (zok_gapblk 0 0)
  have h := zrun hz [1, 1] B0 ((rep 1 3 B0).cons 0)
  refine Run.trans (Run.eq ?_) (h.trans (Run.eq ?_))
  · simp only [rep_eq_app, blk_eq', app_append, List.replicate_succ, List.replicate_zero, app_cons, app_nil,
      List.cons_append, List.append_assoc, List.nil_append]
    rfl
  · unfold RStart RS Rt blkB
    simp only [List.reverse_append, blk_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, rep_eq_app,
      app_append, List.append_assoc, blk_eq', List.replicate_succ, app_cons, app_nil, List.cons_append,
      List.replicate_zero, List.reverse_replicate, app_rep_cons, mkL_cons, Bn, List.flatMap_nil]

end ConjectureMachines.Wieferich
