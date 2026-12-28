# A 40-state Turing machine for the Sierpiński problem, proved in Lean

This folder has a Lean 4 proof that a 40-state, 2-symbol Turing machine halts on the blank tape if and
only if every odd k < 78557 has some n ≥ 1 with k·2ⁿ + 1 prime:

```lean
theorem halts_sier40_iff : ConjectureMachines.Halts sier40 ↔
    ∀ k, Odd k → k < 78557 → ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1)
```

The full name is `ConjectureMachines.Sierpinski40.halts_sier40_iff`. 78557 is a Sierpiński number
(k·2ⁿ + 1 is composite for every n ≥ 1), so deciding whether this one machine halts would settle whether
78557 is the smallest Sierpiński number.

## Earlier machines

The earlier record for the same statement is 60 states: Charlie Reams
([calr3/tinycryptids](https://github.com/calr3/tinycryptids), `sierpinski/`, October 2026), with a Lean
proof; it is merged from Reams's 83-state design. The
[bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids) listed it as the record
before this machine.

This machine uses:

- Reams's binary counter with group markers, here with groups of two bits;
- the primality test of `goldbach_19` by Teruhashisama
  ([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47)), which
  builds on the Goldbach machines before it: the anonymous 2016 machine, Andrew Yao and Yijun Leng's
  `goldbach_25` (2024), and `goldbach_21` of Maxence Faldor and Moritz Firsching (2026);
- the doubling loop and the tape layout of the 45-state Riesel machine
  ([veljjanoski/riesel-machine](https://github.com/veljjanoski/riesel-machine)).

The rest of the design and the proof are new.

## The machine

The table is in [sier40.txt](sier40.txt), one state per line: the state name, then the cell for reading 0,
then the cell for reading 1 (`1 R f0_1` = write 1, move right, go to state `f0_1`; `---` = undefined, the
machine halts). `f0_0` is the start state. One cell is undefined: `Dm` reading 0. The Lean file holds a
copy of these rows (comment lines dropped, spacing normalised), and `tableText_eq` checks that the machine
`sier40` prints back as that copy; Lean does not read the table file itself.

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy,
[Machines.lean](Machines.lean), keeps lines 55–272 and 317–770 of the original
unchanged. It leaves out the table loader, the list of other machines, the `module` / `public` markers and
three imports that only those parts need.

`Odd` and `Nat.Prime` are Mathlib's.

## How the machine works

The tape is `C 0 K 0…0 B`: a down-counter `C` (eight groups of two bits, each with a marker), a block `K` of
k + 3 ones, a gap of zeros and a block `B` of k·2ⁿ + 4 ones. The machine runs k = 1, 3, 5, …, 78555 and, for
each k, n = 1, 2, 3, ….

- **Seed** (10 states, and cells of `L4`, `H` and `S`): from the blank tape, the seed writes a start
  pattern. The end of the prime path, the counter and the loop then finish the setup: after 149 steps the
  first test begins, with `C` = 39277, `K` for k = 1 and `B` for n = 1.
- **Test** (11 states, plus six cells of other states): the entry erases the first three cells of `B`. The
  Goldbach test then checks whether the length of the rest, k·2ⁿ + 1, is prime.
- **Composite** (loop, 9 states): the test leaves the block whole again from its third cell. One loop
  consumes these k·2ⁿ + 2 cells and writes a block twice as long, which is the block for n + 1. The consumed
  cells stay behind as zeros in the gap. The same loop, run on `K`, makes the first block of a new k.
- **Prime** (5 states): wipe `B`, cross the gap, add two cells to `K`, go to the counter.
- **Counter** (4 states) and `S` (1 state): decrement `C`. If `C` was 0, the borrow runs past the top group
  and the machine halts at `Dm` reading 0; this happens only after the prime for k = 78555. Otherwise `S`
  skips the first cell of `K` and the loop copies the others, to start the next k at n = 1.

So the machine halts exactly when every odd k up to 78555 has found a prime.

## The proof

Everything is in [Sierpinski40.lean](Sierpinski40.lean) (about 1370 lines):

- the machine and one step lemma per cell, generated from the table file (the generator script is not in
  this repository);
- `seed`: the blank tape reaches the first test entry (k = 1, n = 1, counter 39277), by computation;
- the primality test (`stage3_loop`, `kernel_loop` and the lemmas before them): adapted from the kernel part
  of `Cryptids/Goldbach19.lean` in google-deepmind/cryptids pull request 47 by Teruhashisama, rewritten for
  this machine; the entry and the two exits are restated (the file header lists the changes);
- `test_spec`: what the test does on the tape of this machine;
- `consume`, `consume_exit`, `copy`: the doubling loop; `prime_path`: wipe and `K` += 2;
- `ctr_dec`, `next_k`, `halt_k`: the counter;
- `round_comp`, `round_prime`, `round_halt`: one test and what follows it;
- `reach`, `halts_iff_of_test`, `halts_sier40_iff`: the main theorem.

There is no `sorry`. `halts_sier40_iff` uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `tableText_eq` uses only `propext`. The end of the file checks these lists with
`#guard_msgs`, so the build fails if they change.

## Building

Install [elan](https://github.com/leanprover/elan), then, in the root folder of the repository:

```
lake exe cache get
lake build
```

This uses Lean `v4.35.0-rc4` and Mathlib `1f414401` (pinned in `lake-manifest.json`). With the Mathlib cache
in place, the build takes a few minutes. Lake warns that the two files do not use Lean's module system;
this does not affect the proof.

## Licence

MIT ([LICENSE](../LICENSE)), except [Machines.lean](Machines.lean), which is copied from
google-deepmind/cryptids and stays under Apache 2.0 (Google LLC; text in [LICENSE-APACHE](../LICENSE-APACHE)).
Parts of `Sierpinski40.lean` are adapted from Apache 2.0 sources (Copyright 2026 Google LLC): the tape and
step helpers from `Cryptids/ErdosTernary15.lean` of the same repository, and the primality test lemmas from
`Cryptids/Goldbach19.lean` of its pull request 47 (author Teruhashisama; open when this was written). These
parts stay under Apache 2.0; the file header lists them and the changes.

Claude (Anthropic) was used as assistant.
