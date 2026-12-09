# A 37-state Turing machine for the Riesel problem, proved in Lean

This folder has a Lean 4 proof that a 37-state, 2-symbol Turing machine halts on the blank tape if and
only if every odd k < 509203 has some n ≥ 1 with k·2ⁿ − 1 prime:

```lean
theorem halts_riesel37_iff : ConjectureMachines.Halts riesel37 ↔
    ∀ k, Odd k → k < 509203 → ∃ n, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n - 1)
```

The full name is `ConjectureMachines.Riesel37.halts_riesel37_iff`. 509203 is a Riesel number
(k·2ⁿ − 1 is composite for every n ≥ 1), so deciding whether this one machine halts would settle whether
509203 is the smallest Riesel number.

## What the machine tests itself

The machine tests k = 3, 5, 7, …, 509197, and for each k the exponents n = 1, 2, 3, … until k·2ⁿ − 1 is
prime. It halts after the prime for k = 509197. Three odd k below 509203 are not tested by the machine.
They have these primes:

| k | A prime k·2ⁿ − 1 |
|---:|---|
| 1 | 1·2² − 1 = 3 |
| 509199 | 509199·2⁵ − 1 = 16294367 |
| 509201 | 509201·2² − 1 = 2036803 |

So the machine halts if and only if every odd k from 3 to 509197 has such a prime. The Lean proof checks
the three primes above (`good_1`, `good_509199`, `good_509201`), and that gives the statement for every
odd k < 509203.

[riesel38.txt](riesel38.txt) is a 38-state variant that tests every odd k from 3 to 509201 itself. It
leaves only k = 1 to the table above. The variant has no Lean proof; it is tested by simulation (see
"Tests").

## Earlier machines

Earlier machines for the same statement, all with Lean proofs:

- 76 states, Charlie Reams ([calr3/tinycryptids](https://github.com/calr3/tinycryptids), `riesel/`,
  October 2026);
- 68 states, Loader3229 ([loader3229/tinycryptids](https://github.com/loader3229/tinycryptids), `riesel/`,
  October 2026), a redesign of Reams's machine (the wiki credited it to Loader3229 and DeepSeek);
- 45 states ([veljjanoski/riesel-machine](https://github.com/veljjanoski/riesel-machine), November 2026).
  When this was written, the [bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids)
  listed it as the record.

This machine uses:

- Reams's binary counter with group markers, here with groups of three bits;
- the primality test of `goldbach_19` by Teruhashisama
  ([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47)), which
  builds on the Goldbach machines before it: the anonymous 2016 machine, Andrew Yao and Yijun Leng's
  `goldbach_25` (2024), and `goldbach_21` of Maxence Faldor and Moritz Firsching (2026);
- the plan of the 45-state machine: a counter, a block for k and a block of k·2ⁿ ones.

New compared with the 45-state machine: the block is doubled in place (three states) and k is copied one
cell at a time. The start-up part was found by a computer search.

## The machine

The table is in [riesel37.txt](riesel37.txt), one state per line: the state name, then the cell for reading
0, then the cell for reading 1 (`1 R f0_1` = write 1, move right, go to state `f0_1`; `---` = undefined, the
machine halts). `f0_0`, the first line, is the start state. One cell is undefined: `Dm` reading 0. The
Lean file holds a copy of these rows (comment lines dropped, spacing normalised), and `tableText_eq` checks
that the machine `riesel37` prints back as that copy; Lean does not read the table file itself.

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy, [Machines.lean](Machines.lean), keeps lines
55–272 and 317–770 of the original unchanged. It leaves out the table loader, the list of other machines,
the `module` / `public` markers and three imports that only those parts need.

`Odd` and `Nat.Prime` are Mathlib's. `k * 2 ^ n - 1` is a subtraction of natural numbers; k·2ⁿ is at least
2 here, so it is the usual one.

## How the machine works

At the start of each test the tape is `C 0 K 0 B`: a down-counter `C` (18 bits in 24 cells), a block `K`
of k ones, one zero and a block `B` of k·2ⁿ ones. The machine is in state `Q` on the zero between `K` and
`B`.

- **Start-up** (8 states: `f0_0` to `f0_5`, `seed21`, `seed22`): from the blank tape these write a start
  pattern, and the other parts finish the setup. After 264 steps the first test begins, with `C` = 254598,
  k = 1 and n = 1.
- **Test** (12 states: `gM gG gH gI gL gF gB gA gK gD gN gC`, and the cells for reading 1 of `W3`,
  `seed21` and `seed22`): the machine erases the first cell of `B`. The Goldbach test then decides whether
  the length of the rest, k·2ⁿ − 1, is prime. 24 cells are those of `goldbach_19` with the states renamed:
  its states M G H I L F B A N, and the cells for reading 1 of K, J, C, D, E and O (here O, J and E sit in
  `W3`, `seed21` and `seed22`). Three cells are this machine's own: `gK` reading 0 (composite), `gD`
  reading 0 (prime) and `gC` reading 0 (k = 1).
- **Composite** (`E`, `Q`, `Rq`, `Lq`): the test leaves `B` whole again. The three states `Q`, `Rq`, `Lq`
  double it in place, so n goes up by one, and the next test begins.
- **Prime** (`W1`, `W3`, `X`): wipe `B`, add two cells to `K`, go left to the counter.
- **Counter** (`D0`, `D1`, `D2`, `Dm`, `ret`): subtract one. If the counter was 0, the borrow runs past the
  top bit and the machine halts at `Dm` reading 0. This happens only after the prime for k = 509197.
  Otherwise `ret` goes back to `K`.
- **New block** (`H`, `R1`, `R2`, `L1`, `L2`): copy `K` into a new block, one cell at a time. The doubling
  then makes `B` = 2k cells, which is n = 1 for the new k.
- **k = 1**: the first block has two cells, and the test is not made for a block that short. The machine
  takes the prime path there (`gC` reading 0), so it goes on to k = 3 without a verdict on k = 1.

So the machine halts exactly when every odd k from 3 to 509197 has found a prime.

The 38-state variant has the same parts, except the start-up. That has 9 states (`seed1`, `seed2`, `f3_0`
to `f3_5`, `seed22`; `seed2` takes the role of `seed21`), and its first step is `Dm` reading 0, so `Dm` is
the start state. The counter starts at 254600, the first test begins after 184 steps, and the machine halts
at `seed1` reading 1.

## The proof

Everything is in [Riesel37.lean](Riesel37.lean) (about 1410 lines). It follows the proof of the Sierpiński
machine in this repository ([Sierpinski/](../Sierpinski/)), which uses the same primality test:

- the machine and one step lemma per cell, generated from the table file (the generator script is not in
  this repository);
- `seed`: the blank tape reaches the first test entry (k = 1, n = 1, counter 254598), by computation;
- the primality test (`stage3_loop`, `kernel_loop` and the lemmas before them): adapted from the kernel part
  of `Cryptids/Goldbach19.lean` in google-deepmind/cryptids pull request 47 by Teruhashisama, by way of
  `Sierpinski40.lean`; the entry and the two exits are restated (the file header lists the changes);
- `test_spec`: what the test does on the tape of this machine;
- `copy_loop`, `double_loop`, `new_block`: the copy of `K` and the doubling in place; `prime_path`: wipe and
  `K` += 2;
- `ctr_dec`, `next_k`, `halt_k`: the counter;
- `round_comp`, `round_prime`, `round_halt`: one test and what follows it; `pass_k1`: the first round,
  k = 1;
- `good_1`, `good_509199`, `good_509201`: the three primes;
- `reach`, `halts_iff_of_test`, `halts_riesel37_iff`: the main theorem.

There is no `sorry`. `halts_riesel37_iff` uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `tableText_eq` uses only `propext`. The end of the file checks these lists with
`#guard_msgs`, so the build fails if they change.

## Tests

These simulation tests were written before the proof. For the 38-state variant they are the only check.

```
python check.py riesel37.txt 254598
python check.py riesel38.txt 254600
```

Plain Python 3, no packages, a few minutes each. The script has its own simulator. For `riesel37.txt` it
checks:

1. **Blank tape.** The machine reaches the first test (k = 1, n = 1, counter 254598) after 264 steps, and
   each of the next 29 tests, up to k = 33, starts with exactly the tape it should have.
2. **Single rounds**, started from a tape that the script writes itself:
   - k = 3, n = 1 for every counter value from 254598 down to 0: the next test has k = 5 and the counter one
     lower, and at 0 the machine halts (254,599 rounds);
   - every odd k up to 25 with n = 1 to 4, with the counter at 0 and at its real value, and five more
     counter values for the short rounds (238 rounds).
3. **The three primes** in the table above, by trial division.

For `riesel38.txt` the same checks run with the counter 254600: the first test begins after 184 steps, there
are 254,601 counter rounds, and part 3 lists only k = 1.

Two more tests were run with tools that are not in this repository:

- a run of 2·10¹⁰ steps from the blank tape, for each table: 46 tests begin, the last with k = 43 and
  n = 7, all as expected;
- `check.py` on every table that differs from the 37-state machine in one cell (the written symbol, the
  move or the next state), 2774 tables: all fail except three. Those three take a slightly different path
  to the same tape (for example, `gK` reading 0 may move left instead of right: the head is inside the
  block either way). The same holds for the 38-state table (2925 tables, three pass).

Not tested by simulation: rounds with large k or large n. The single rounds stop at k = 25 and n = 4. From
the blank tape, `check.py` reaches k = 33 and the longer run k = 43. The counter is stepped through every
value only with k = 3. One round near k = 500000 is far too long to simulate. For the 37-state machine the
Lean proof covers all of this. For the 38-state variant the claim rests on the design: every round runs
the same states.

## Building

Install [elan](https://github.com/leanprover/elan), then, in the root folder of the repository:

```
lake exe cache get
lake build
```

This uses Lean `v4.35.0-rc4` and Mathlib `1f414401` (pinned in `lake-manifest.json`). With the Mathlib cache
in place, the build takes a few minutes. Lake warns that `Machines.lean` and `Riesel37.lean` do not use
Lean's module system; this does not affect the proof.

## Licence

MIT ([LICENSE](../LICENSE)), except [Machines.lean](Machines.lean), which is copied from
google-deepmind/cryptids and stays under Apache 2.0 (Google LLC; text in [LICENSE-APACHE](../LICENSE-APACHE)).
Parts of `Riesel37.lean` are adapted from Apache 2.0 sources (Copyright 2026 Google LLC): the tape and
step helpers from `Cryptids/ErdosTernary15.lean` of the same repository, and the primality test lemmas.
These lemmas come from `Cryptids/Goldbach19.lean` of its pull request 47 (author Teruhashisama), by way of
`Sierpinski/Sierpinski40.lean`. The adapted parts stay under Apache 2.0; the file header lists them and
the changes.

Claude (Anthropic) was used as assistant.
