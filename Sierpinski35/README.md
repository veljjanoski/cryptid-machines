# A 35-state Turing machine for the Sierpiński problem, proved in Lean

This folder has a Lean 4 proof that a 35-state, 2-symbol Turing machine halts on the blank tape if and
only if every odd k < 78557 has some n ≥ 1 with k·2ⁿ + 1 prime:

```lean
theorem halts_sier35_iff : ConjectureMachines.Halts sier35 ↔
    ∀ k, Odd k → k < 78557 → ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n + 1)
```

The full name is `ConjectureMachines.Sierpinski35.halts_sier35_iff`. 78557 is a Sierpiński number
(k·2ⁿ + 1 is composite for every n ≥ 1), so deciding whether this one machine halts would settle whether
78557 is the smallest Sierpiński number.

The 40-state machine in [Sierpinski/](../Sierpinski/) is for the same statement and also has a Lean proof.

## What the machine tests itself

The machine tests k = 1, 3, 5, …, 78537, and for each k the exponents n = 1, 2, 3, … until
k·2ⁿ + 1 is prime, and it halts after the prime for k = 78537. Nine odd k below 78557 are not tested by
the machine. They have these primes:

| k | A prime k·2ⁿ + 1 |
|---:|---|
| 78539 | 78539·2⁵ + 1 = 2513249 |
| 78541 | 78541·2²⁴ + 1 = 1317699321857 |
| 78543 | 78543·2² + 1 = 314173 |
| 78545 | 78545·2⁷ + 1 = 10053761 |
| 78547 | 78547·2² + 1 = 314189 |
| 78549 | 78549·2⁶ + 1 = 5027137 |
| 78551 | 78551·2¹ + 1 = 157103 |
| 78553 | 78553·2² + 1 = 314213 |
| 78555 | 78555·2⁵ + 1 = 2513761 |

So the machine halts if and only if every odd k from 1 to 78537 has such a prime. The Lean proof checks
the nine primes above (`good_78539` to `good_78555`: eight by `norm_num`, and 78541·2²⁴ + 1 by Lucas's
primality test with witness 3), and that gives the statement for every odd k < 78557.

The machine counts down from a start value, and the start-up part has to write that value. Some values
need fewer states than others, so the machine stops a little early. Two variants stop later:

| Table | States | Tests odd k up to | Left to the table above |
|---|---:|---:|---|
| [sier35.txt](sier35.txt) | 35 | 78537 | all nine rows |
| [sier36.txt](sier36.txt) | 36 | 78541 | the last seven rows (no prime above eight digits) |
| [sier37.txt](sier37.txt) | 37 | 78555 | nothing |

The two variants have no Lean proof; they are tested by simulation (see "Tests").

## Earlier machines

Earlier machines for the same statement, both with Lean proofs:

- 60 states, Charlie Reams ([calr3/tinycryptids](https://github.com/calr3/tinycryptids), `sierpinski/`,
  October 2026), merged from Reams's 83-state design;
- 40 states ([Sierpinski/](../Sierpinski/) in this repository, December 2026). When this was written, the
  [bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids) listed it as the record.

This machine uses:

- Reams's binary counter with group markers, here with groups of two bits;
- the primality test of `goldbach_19` by Teruhashisama
  ([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47)), which
  builds on the Goldbach machines before it: the anonymous 2016 machine, Andrew Yao and Yijun Leng's
  `goldbach_25` (2024), and `goldbach_21` of Maxence Faldor and Moritz Firsching (2026);
- the plan of the 40-state machine, which takes it from the 45-state Riesel machine
  ([veljjanoski/riesel-machine](https://github.com/veljjanoski/riesel-machine)): a counter, a block for k
  and a block for k·2ⁿ;
- from the 37-state Riesel machine ([Riesel/](../Riesel/)): the block is doubled in place (three states)
  and k is copied one cell at a time.

New in this machine: two cells that the start-up runs through (`f0_2` and `f0_3`, both for reading 1) are
also cells of the test, so every test uses them afterwards. In the Riesel machine the test only takes
cells that the start-up leaves unused. The start-up part was found by a computer search.

## The machine

The table is in [sier35.txt](sier35.txt), one state per line: the state name, then the cell for reading
0, then the cell for reading 1 (`1 R f0_1` = write 1, move right, go to state `f0_1`; `---` = undefined, the
machine halts). `f0_0`, the first line, is the start state. One cell is undefined: `Dm` reading 0. The
Lean file holds a copy of these rows (comment lines dropped, spacing normalised), and `tableText_eq` checks
that the machine `sier35` prints back as that copy; Lean does not read the table file itself.

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy, [Machines.lean](Machines.lean), keeps lines
55–272 and 317–770 of the original unchanged. It leaves out the table loader, the list of other machines,
the `module` / `public` markers and three imports that only those parts need.

`Odd` and `Nat.Prime` are Mathlib's.

## How the machine works

At the start of each test the tape is `C 0 K 0 B`: a down-counter `C` (16 bits in 23 cells), a block `K`
of k + 2 ones, one zero and a block `B` of k·2ⁿ + 2 ones. The machine is in state `Q` on the zero between
`K` and `B`.

- **Start-up** (8 states: `f0_0` to `f0_5`, `seed23`, `seed24`): from the blank tape these write a start
  pattern, and the other parts finish the setup. After 369 steps the first test begins, with `C` = 39268,
  k = 1 and n = 1.
- **Test** (11 states: `gM gG gH gI gL gF gB gA gK gD gN`, and the cells for reading 1 of `f0_2`, `f0_3`,
  `seed23` and `seed24`): the machine erases the first cell of `B`. The Goldbach test then decides whether
  the length of the rest, k·2ⁿ + 1, is prime. 24 cells are those of `goldbach_19` with the states renamed:
  its states M G H I L F B A N, and the cells for reading 1 of K, D, O, J, C and E (here O, J, C and E sit
  in `f0_2`, `f0_3`, `seed23` and `seed24`). Two cells are this machine's own: `gK` reading 0 (composite)
  and `gD` reading 0 (prime).
- **Composite** (`E`, `Q`, `Rq`, `Lq`, and the cell of `W3` for reading 1): the test leaves `B` whole
  again. `E` goes to its right end and the cell of `W3` erases the last cell. The three states `Q`, `Rq`,
  `Lq` double the other k·2ⁿ + 1 cells in place. That gives k·2ⁿ⁺¹ + 2 cells, so n goes up by one, and the
  next test begins.
- **Prime** (`W1`, `W3`, `X`): wipe `B`, add two cells to `K`, go left to the counter.
- **Counter** (`D0`, `D1`, `Dm`, `ret`): subtract one. If the counter was 0, the borrow runs past the top
  bit and the machine halts at `Dm` reading 0. This happens only after the prime for
  k = 78537. Otherwise `ret` goes back to `K`.
- **New block** (`H`, `R1`, `R2`, `L1`, `L2`): copy `K` into a new block, one cell at a time. The steps of
  "Composite" then erase its last cell and double the rest, which makes `B` = 2k + 2 cells: n = 1 for the
  new k.

The two variants have the same parts, except the start-up:

- `sier36.txt`: 9 start-up states (`f0_0` to `f0_5`, `seed23`, `seed24`, `seed25`). The counter starts at
  39270 and the first test begins after 376 steps. The test cells O, J, C and E sit in `seed25`, `f0_0`,
  `seed23` and `W3`, and the erasing cell of "Composite" sits in `seed24`. One test cell is shared with the
  start-up (J, in `f0_0`).
- `sier37.txt`: 10 start-up states (`f0_0` to `f0_5`, `seed20`, `seed21`, `seed22`, `seed24`). The counter
  starts at 39277 and the first test begins after 253 steps; before it, the start-up passes once through
  `Q` reading 0. The test cells O, J, C and E sit in `seed24`, `seed20`, `seed22` and `seed21`. No test
  cell is shared with the start-up.

## The proof

Everything is in [Sierpinski35.lean](Sierpinski35.lean) (about 1400 lines). It follows the proofs of the
Riesel machine ([Riesel/](../Riesel/)) and the 40-state Sierpiński machine ([Sierpinski/](../Sierpinski/)),
which use the same primality test and the same counter:

- the machine and one step lemma per cell, generated from the table file (the generator script is not in
  this repository);
- `seed`: the blank tape reaches the first test entry (k = 1, n = 1, counter 39268), by computation
  (`seed_369`: 369 steps);
- the primality test (`stage3_loop`, `kernel_loop` and the lemmas before them): adapted from the kernel part
  of `Cryptids/Goldbach19.lean` in google-deepmind/cryptids pull request 47 by Teruhashisama, by way of
  `Riesel37.lean` and `Sierpinski40.lean`; the entry and the two exits are restated (the file header lists
  the changes);
- `test_entry`, `test_prime`, `test_comp`, `test_spec`: what the test does on the tape of this machine;
- `copy_loop`, `double_loop`, `scan_double`, `new_block`: the copy of `K` and the doubling in place;
  `prime_path`: wipe and `K` += 2;
- `ctr_dec`, `next_k`, `halt_k`: the counter;
- `round_comp`, `round_prime`, `round_halt`: one test and what follows it;
- `good_78539` to `good_78555`: the nine primes (`prime_1317699321857` for 78541·2²⁴ + 1);
- `reach`, `halts_iff_of_test`, `halts_sier35_iff`: the main theorem.

There is no `sorry`. `halts_sier35_iff` uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `tableText_eq` uses only `propext`. The end of the file checks these lists with
`#guard_msgs`, so the build fails if they change.

## Tests

These simulation tests were written before the proof. For the two variants they are the only check.

```
python check.py sier35.txt 39268
python check.py sier36.txt 39270
python check.py sier37.txt 39277
```

Plain Python 3, no packages, a few minutes each. The script has its own simulator. For `sier35.txt` it
checks:

1. **Blank tape.** The machine reaches the first test (k = 1, n = 1, counter 39268) after 369 steps, and
   each of the next 25 tests, up to k = 29, starts with exactly the tape it should have.
2. **Single rounds**, started from a tape that the script writes itself:
   - k = 1, n = 1 for every counter value from 39268 down to 0: the next test has k = 3 and the counter one
     lower, and at 0 the machine halts (39,269 rounds);
   - every odd k up to 25 with n = 1 to 4, with the counter at 0 and at its real value, and five more
     counter values for the short rounds (239 rounds).
3. **The nine primes** in the table above, by trial division.

For the variants the same checks run with their own counter start: the first test begins after 376 and
253 steps, there are 39,271 and 39,278 counter rounds, and part 3 lists seven primes and none.

Two more tests were run with tools that are not in this repository:

- a run of 2·10¹⁰ steps from the blank tape, for each table: 34 tests begin, the last with k = 31 and
  n = 8, all as expected;
- every table that differs from the 35-state machine in one cell (another written symbol, move or next
  state, in any combination, or the cell left undefined), 9800 tables, each run from the blank tape to the
  first test and through 137 single rounds: all fail except three, which reach the same tape in every
  round tried by a slightly different path (for example, `gK` reading 0 may move left instead of right:
  the head is inside the block either way). The same test on the variants: 10368 tables, eight pass;
  10952 tables, seven pass.

Not tested: rounds with large k or large n. The single rounds stop at k = 25 and n = 4. From the blank
tape, `check.py` reaches k = 29 and the longer run k = 31. The counter is stepped through every value only
with k = 1. One round near k = 78000 is far too long to simulate. For the 35-state machine the Lean proof
covers all of this. For the two variants the claim rests on the design: every round runs the same states.

## Building

Install [elan](https://github.com/leanprover/elan), then, in the root folder of the repository:

```
lake exe cache get
lake build
```

This uses Lean `v4.35.0-rc4` and Mathlib `1f414401` (pinned in `lake-manifest.json`). With the Mathlib cache
in place, the build takes a few minutes. Lake warns that `Machines.lean` and `Sierpinski35.lean` do not use
Lean's module system; this does not affect the proof.

## Licence

MIT ([LICENSE](../LICENSE)), except [Machines.lean](Machines.lean), which is copied from
google-deepmind/cryptids and stays under Apache 2.0 (Google LLC; text in [LICENSE-APACHE](../LICENSE-APACHE)).
Parts of `Sierpinski35.lean` are adapted from Apache 2.0 sources (Copyright 2026 Google LLC): the tape and
step helpers from `Cryptids/ErdosTernary15.lean` of the same repository, and the primality test lemmas.
These lemmas come from `Cryptids/Goldbach19.lean` of its pull request 47 (author Teruhashisama), by way of
`Riesel/Riesel37.lean` and `Sierpinski/Sierpinski40.lean`. The adapted parts stay under Apache 2.0; the file
header lists them and the changes.

Claude (Anthropic) was used as assistant.
