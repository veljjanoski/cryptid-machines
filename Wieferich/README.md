# A 43-state Turing machine for Wieferich primes, proved in Lean

This folder has a Lean 4 proof that a 43-state, 2-symbol Turing machine halts on the blank tape if and
only if there is a Wieferich prime other than 1093 and 3511:

```lean
theorem m43_halts_iff :
    ConjectureMachines.Halts m43 ↔
      ∃ p, p.Prime ∧ p * p ∣ 2 ^ (p - 1) - 1 ∧ p ≠ 1093 ∧ p ≠ 3511
```

The full name is `ConjectureMachines.Wieferich.m43_halts_iff`. A Wieferich prime is a prime p with
p² ∣ 2^(p−1) − 1. Only two are known, 1093 and 3511 ([OEIS A001220](https://oeis.org/A001220)). It is
open whether there is another one, so deciding whether this one machine halts would settle it.

## Earlier machines

No machine for this statement was found in
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids),
[calr3/tinycryptids](https://github.com/calr3/tinycryptids),
[ralphrazzouk/busybeaver](https://github.com/ralphrazzouk/busybeaver) or on the
[bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids) (checked on 2026-12-18).

The layout follows the Wall-Sun-Sun machine of Charlie Reams
([calr3/tinycryptids](https://github.com/calr3/tinycryptids/tree/main/wallsunsun), 50 states, with a Lean
proof, October 2026): blocks of ones with one hole each, a binary odometer whose length grows with the round,
and a counter of two base-m digits whose holes move when the odometer ticks. This table and this proof are
written independently of that machine; no table row and no Lean code of that machine is used. The idea that the Wall-Sun-Sun
machine needs no primality test also works here (see "What the machine tests").

## The machine

The tables are in this folder:

- [wieferich43.txt](wieferich43.txt): the 43-state machine, one state per line: the state name, then the cell for
  reading 0, then the cell for reading 1 (`1 R G9=Sd2` = write 1, move right, go to state `G9=Sd2`).
  `Sd1` is the start state. A name `a=b=…` means that the states `a`, `b`, … of the 68-state table are merged
  into one state. `HALT` and `-` are undefined cells: the machine halts if it reads one. The only one it ever
  reads is `HALT` (state `DH4` reading 0).
- [wieferich68.txt](wieferich68.txt): the readable 68-state form. The proof is about this machine, `m68`, and
  `m43` is its merge (see "The proof").

The same 43 rows are in `Wieferich/Table.lean` (`m43`) and the same 68 rows in `m68`; the Lean files do not
read the table files. Both table files were checked row by row against the Lean tables with a script.

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy is [Machines.lean](Machines.lean) (the same file as
in [../Core12/](../Core12/), [../Riesel/](../Riesel/) and [../Sierpinski/](../Sierpinski/)). State 0 of `m43` is `Sd1`. `Nat.Prime` is Mathlib's.

## What the machine tests

Let S = { n ≥ 2 : n² ∣ 2^(n−1) − 1 }. The machine tests the numbers m = 1, 2, 3, … in rounds, and a round is
a *hit* when m² ∣ 2^(m−1) − 1. The number m = 1 is a hit (1 ∣ 0), though it is not in S, and 1093 and 3511 are hits.
The machine keeps a tally of three marks, one for each of these three hits, and halts at the fourth hit.

Why this is the right statement, with no primality test: if n ∈ S, every prime factor q of n is a Wieferich
prime (q² ∣ 2^(q−1) − 1), and for q = 1093 and q = 3511 the exponent of q in n is 1, and 1093·3511 is not a hit (`nprod` in `NT.lean`). So the number of hits
with m ≥ 2 is at least 3 if and only if a Wieferich prime other than 1093 and 3511 exists (`hit_prime`,
`exists_wieferich` in `NT.lean`, the counting in `Q_iff` in `Final.lean`). The facts for 1093 and 3511 (2^1092 ≡ 1 mod 1093² but not mod 1093³, and the
same for 3511) are finite checks by kernel computation (`decide +kernel`).

## How the machine works

Everything is unary. At the start of round m the tape is `B 000 E 00 D 000 T`:

- `B`, the odometer: a guard bit and m − 1 bit cells, each followed by a spacer cell; a bit is 1 when its
  cell is blank (a hole). The spacers make two blank cells in a row occur only at the edge of a block.
- `E` and `D`: two blocks of m + 2 cells with one hole each. The hole of `E` is the low digit L of a counter,
  the hole of `D` the high digit H, both in 0, …, m − 1; the counter value is H·m + L.
- `T`: the tally, a block of ones.

A tick adds one to the odometer and one to the counter (`E`'s hole moves one cell; when it wraps, `D`'s hole
moves one cell). After 2^(m−1) − 1 ticks all the bits are 1, and the next increment carries into the guard cell: that is the
overflow, and it leaves the counter as it is. The counter then holds
(2^(m−1) − 1) mod m², so the round is a hit exactly when both holes are back on cell 0. A round that is not a
hit grows the blocks for m + 1; a hit removes one mark from the tally and does the same; a hit with an empty
tally reads the undefined cell and the machine halts. A seed of 19 states writes the layout of m = 1 (a hit,
tally of three marks) from the blank tape.

## The proof

- [Machines.lean](Machines.lean): the definitions copied from cryptids.
- [Table.lean](Table.lean) (generated): `m68`, `m43`, the state map `fmap : Fin 68 → Fin 43`, one step lemma
  per defined cell of `m68`, and `sim_ok`, which checks by `decide` that every defined cell of `m68` is a cell
  of `m43` with the same write and move and the mapped next state.
- [Base.lean](Base.lean), [Words.lean](Words.lean), [Go.lean](Go.lean): tape and step helpers and the `go`
  tactic that runs `m68` step by step.
- [Tick.lean](Tick.lean), [Tick2.lean](Tick2.lean): one tick of the odometer and the counter, for every
  odometer value and every counter value.
- [Grow.lean](Grow.lean), [Round.lean](Round.lean): the end of a round, and one whole round: it ends with the
  counter equal to (2^(m−1) − 1) mod m² and takes the exits above (`hit_iff`, `round_nohit`, `round_hit`,
  `round_halt`).
- [Seed.lean](Seed.lean), [Main.lean](Main.lean): the 19 seed states reach the layout of m = 1; the rounds
  one after the other; `m68` halts if and only if the tally runs out.
- [Transfer.lean](Transfer.lean): `m43` simulates `m68` step by step (`sim_run`), and the halt cell of `m68` is also undefined in
  `m43` (`m43_halt`), so `halts43_iff : Halts m43 ↔ Q`.
- [NT.lean](NT.lean), [Final.lean](Final.lean): the number theory above and `m43_halts_iff`.

The proof is on the 68-state table, which is readable, and passes to `m43` through `fmap`. There is no
`sorry`. The theorem `m43_halts_iff` uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `Final.lean` ends with `#print axioms m43_halts_iff` under `#guard_msgs`, so the build fails if the list changes. About 2,250 lines are new (482 of them generated: `Table.lean` and `Go.lean`, by a script that is not in
this repository), and 695 are the copied `Machines.lean`.

## Tests

Before the proof, the 43-state table was tested by simulation in Python: a reference model of the rounds, a
suite of 13 tests (one tick for every odometer and counter value for small m, the round end for small m
with every counter value, the seed), 9 deliberately broken tables that the tests all catch, and a whole run
from the blank tape for m = 1, ..., 20 (46,062,584 steps; the tally keeps two marks, so there is no hit
after m = 1). The real hits at 1093 and 3511 need about 2^1092 steps and are not reachable by a run; they
rest on the proof. The scripts are not in this repository.

## Building

Install [elan](https://github.com/leanprover/elan), then, in the root folder of the repository:

```
lake exe cache get
lake build
```

This uses Lean `v4.35.0-rc4` and Mathlib `1f414401` (pinned in `lake-manifest.json`). With the Mathlib cache
in place, the build takes a few minutes. Lake warns that the files do not use Lean's module system; this
does not affect the proof.

## Licence

MIT ([LICENSE](../LICENSE)), except [Machines.lean](Machines.lean), which is copied from
google-deepmind/cryptids and stays under Apache 2.0 (Google LLC; text in [LICENSE-APACHE](../LICENSE-APACHE)).
In `Base.lean` the tape and step helpers (`B0` to `Run1`) are taken from
[../Core12/Core.lean](../Core12/Core.lean); of these, `B0` to `stepL` were adapted there from
`Cryptids/ErdosTernary15.lean` of google-deepmind/cryptids (Apache 2.0, Copyright 2026 Google LLC) and stay
under Apache 2.0, and the file header says so.

Claude (Anthropic) was used as assistant.
