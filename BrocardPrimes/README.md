# A 27-state Turing machine for Brocard's conjecture on primes between squares, proved in Lean

This folder has a Lean 4 proof that a 27-state, 2-symbol Turing machine halts on the blank tape if and
only if Brocard's conjecture is false:

```lean
def BrocardConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    4 ≤ ((Finset.Ioo ((Nat.nth Nat.Prime n) ^ 2) ((Nat.nth Nat.Prime (n + 1)) ^ 2)).filter
      Nat.Prime).card

theorem m27_halts_iff : ConjectureMachines.Halts m27 ↔ ¬ BrocardConjecture
```

The full name is `ConjectureMachines.BrocardPrimes.m27_halts_iff`.
[Brocard's conjecture](https://en.wikipedia.org/wiki/Brocard%27s_conjecture) (1904) says that between the
squares of two consecutive primes, from 3 on, there are at least four primes: between 9 and 25, between 25
and 49, and so on. It is open, so deciding whether this one machine halts would settle it.

This is not Brocard's *problem* (is n! + 1 a square for some n > 7), which has its own folder,
[../Brocard21/](../Brocard21/).

## Earlier machines

- Charlie Reams, 72 states
  ([calr3/tinycryptids](https://github.com/calr3/tinycryptids/tree/main/brocard-primes), November 2026),
  with a Lean proof. The [bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids)
  listed it as the record before this machine.
- 375612 (attribution there: 375612+Gemini), 52 states, with a Lean proof:
  [google-deepmind/cryptids, pull request 122](https://github.com/google-deepmind/cryptids/pull/122)
  (December 2026; open, not merged, when this was written).

No other machine for this statement was found in
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (open pull requests included),
[ralphrazzouk/busybeaver](https://github.com/ralphrazzouk/busybeaver) or
[GregoryMorse/NP-complete](https://github.com/GregoryMorse/NP-complete) (checked on 2026-12-28).

This machine has in common with Reams's machine:

- **the statement**: the theorem there says that the machine halts if and only if there are consecutive
  primes 3 ≤ p < q with fewer than 4 primes between p² and q². `m27_halts_iff_consecutive` in
  [Main.lean](Main.lean) is the theorem of this folder in that form;
- **what is counted**: a unary count of the primes found since the last square of a prime, which is
  checked (at least four) and cleared at the square of a prime. Neither machine checks the interval from
  4 to 9 on its own (the statement starts at p = 3).

What is different: there is no sieve, no list of the primes and no counter for the squares (Reams's machine
keeps one block per prime and a block that tells when the number is a square). Here every number is tested
by itself, by a 12-state primality test on a single block, and the same test tells the square of a prime
from the other composite numbers (see below). The table was designed for this layout and is not derived
from Reams's table, and no Lean code of that machine is used.

About the 52-state machine. Its statement is the same conjecture, written for two consecutive primes.
Its table was compared with this one by a script, up to the names of the states:

- it contains the 21 cells of the 12-state primality test used here (see the next paragraph for where
  that test comes from);
- eight more cells are the same: `K` reading 0, `D` reading 0, and both cells of `V`, `AP` and `Y`. Apart
  from `D` reading 0 (the walk back to the block), they are the first moves after the test has found a
  divisor. Five of them (`K` and `D` reading 0, `V` reading 0, and `AP`) are also in
  [../Legendre/](../Legendre/) and [../Oppermann/](../Oppermann/). The other three (`V` reading 1 and
  `Y`) clear the cell left of the hole and run right to the separator. After that the two tables differ:
  here the machine goes back to the cleared cell and the test looks for the next divisor; in the 52-state
  table no state outside the test leads back into `K`;
- three more cells (`P1` reading 0, `FL` reading 1, `FL2` reading 0) write the same symbol and move the
  same way.

From there on the two tables differ. Of that pull request, the description, the short README of the
machine (one sentence on how it works), the file with the statement and the table were read before this
machine was designed. Its proof blueprint and its other Lean files were not read, and no Lean code of it
is used.

This machine uses the 12-state primality test in [../Core12/](../Core12/). It is a variant of the primality
kernel of `goldbach_19` by Teruhashisama
([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47)); the
[README there](../Core12/README.md) says what is changed and names the Goldbach machines before it.

## The machine

[brocardprimes27.txt](brocardprimes27.txt): one state per line: the state name, then the cell for
reading 0, then the cell for reading 1 (`1 L K` = write 1, move left, go to state `K`). `A` is the start
state. `HALT` (`S1`, `S2`, `S3`, `S4` reading 0) are the four cells on which the machine halts. All the
other 50 cells are read in the run from the blank tape.

The same rows are in [Table.lean](Table.lean) (`m27`); the Lean files do not read the table file.
`Table.lean` prints its machine back as text and proves that the text is these 27 rows (`tableText_eq`),
and [check.py](check.py) compares that text with the table file.

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy is [../Core12/Machines.lean](../Core12/Machines.lean)
(the same file as in the other folders of this repository). State 0 of `m27` is `A`.

The conjecture is stated in [NT.lean](NT.lean), as shown at the top. It is the statement
`Brocard.brocard_conjecture` of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/BrocardConjecture.lean),
written as one proposition. `Nat.nth Nat.Prime n` is Mathlib's `n`-th prime, counted from
`Nat.nth Nat.Prime 0 = 2`, so `1 ≤ n` means that the smaller prime is at least 3. `Finset.Ioo a b` is the
open interval, so "between" is strict (a square of a prime is not a prime, so this changes nothing).

The same theorem with the two primes written out:

```lean
theorem m27_halts_iff_consecutive : ConjectureMachines.Halts m27 ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ (∀ r, p < r → r < q → ¬ r.Prime) ∧
      ((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card < 4
```

## How the machine works

Everything is unary. The machine tests the numbers m = 13, 14, 15, … one after the other (for what comes
before 13, see "The start"). When the test of m begins, the tape is

    … 0 0 [1^m] 0 g1 g2 y0 y1 y2 …

with the head in state `D` on the last cell of the block. Left of the block the tape is blank. Right of it
come a separator, two flag cells `g1 g2` and the zone `y0 y1 …`. At this moment `g1` is 0, and `g2` is 1
exactly if m − 1 is a prime. The zone holds the **count** k of the primes found since the last square of a
prime, in unary from `y0` on.

**The test** (the 12 states `A D M G H I L F B K N E`). It makes the block one cell longer on the left and
then looks for the largest proper divisor of m by trial division, from m − 1 down. It ends with `K` reading
a 0, the *hole*, inside the block: the hole is on cell j of the block if j + 1 is that divisor (cell 0 is
the new cell on the left). For a prime the hole is on cell 0.

**All the divisors.** `K` fills the hole and `V` looks one cell to the left.

- A 1 there: the divisor is larger than 1. `V` clears that cell as an anchor, `Y` runs right to the
  separator, and `FL` (with `FL2`) counts this exit in the flags: the first exit sets `g1`, a later one
  sets `g2`. `T` and `Z` run back to the anchor, and `K` sends the test on from there: it goes on
  downwards and finds the next smaller divisor of m. So the test lists all the proper divisors of m, the
  largest first.
- A 0 there: the divisor is 1, the last one. `AP` runs right to the separator, and `P1` and `Q` read and
  clear the flags. The block is solid again, one cell longer: it is m + 1.

A number with no divisor d with 1 < d < m is a **prime**; with exactly one, the **square of a prime**
(`second_zero_iff` in [NT.lean](NT.lean)); with more than one, any other number.

**After the last divisor.**

- `g1` = 0, a prime: `E` sets `g2` (this is `E` reading 0, a cell the core does not use; `E` reading 1
  is the core's). `W` runs right over the ones of the zone and writes a 1 on the first 0: the count is one
  higher. `R` runs back over the ones, and `D` goes back to the block.
- `g1` = 1 and `g2` = 0, the square of a prime: `S1`, `S2`, `S3`, `S4` walk over `y0`, `y1`, `y2`, `y3`
  and clear them. If one of them reads a 0, fewer than four primes were counted, and the machine
  **halts**. If not, the count is 0 again. What was counted beyond four stays as ones from `y4` on (junk);
  the next count runs into it and goes on behind it. So `y0`, …, `y3` are all 1 exactly if the count is at
  least four, whatever the junk is.
- `g1` = 1 and `g2` = 1, any other number: `Q` clears `g2` and `D` goes back to the block.

So `g2` = 1 after a composite number has two meanings: more than one divisor was found, or the number
before was a prime (then `g2` was 1 from the beginning). In the second case the number is treated as "any
other number" whatever it is. That is right from 9 on: the number before the square of a prime is not a
prime (it is (q − 1)(q + 1)). And a prime never finds `g2` set, from 4 on, because the number before it is
even. These two facts are `not_prime_pred_sq` and `not_prime_pred` in [NT.lean](NT.lean).

So the machine halts at the square q² of a prime exactly when fewer than four primes were found since the
square of the prime before q.

**The start.** The machine has no state and no cell for the start. It is started in `A` on the blank tape,
and after 12 steps it stands at the test of 2, with `g2` and `y0` already set. That is not a state the
table is made for: in this test, `E` reads a 1 on `g2`, where the cell wanted is "`E` reading 0", and the
core's cell is taken instead. What follows is not a test of anything. But after 1876 steps in all the tape
is exactly the test of 13 with the count 1 and both flags clear, which is the true state there: 11 is the
one prime between 9 and 13. From 13 on everything is as described above; the first check is at 25. This
start was found by trying every start state, not by design. There is no test of the numbers 3 to 12.

How the table came about: a table with a separate state `P2` for "set `g2` and step right", started in the
core state `L`, tests 3, 4, 5, … in order and needs no start-up state either (28 states). In it, `P2`
reads a 1 only once, at the number 3. Leaving that one cell open, `P2` can be merged into `E`, and the
start in `A` is what makes the merged table reach a true state.

## The proof

- [../Core12/Core.lean](../Core12/Core.lean): the primality test, proved once for every machine that
  contains its 21 cells. Three of its theorems are used: `Core.test` (the largest proper divisor),
  `Core.test_prime` (for a prime it is 1) and `Core.rounds` (the test, sent on from a divisor, finds the
  next smaller one).
- [NT.lean](NT.lean): the conjecture, the count of primes in an interval, `not_sq_between` (no square of a
  prime lies strictly between the squares of two consecutive primes), `second_zero_iff`,
  `not_prime_pred`, `not_prime_pred_sq` and `brocard_iff_consecutive`. Nothing in it is about a Turing
  machine.
- [Abstract.lean](Abstract.lean): any machine that reaches the test of some number between 10 and 25 with
  the true count, and from 10 on adds one to the count at a prime, leaves it at any other number, and at
  the square of a prime resets it if it is at least 4 and halts if it is less than 4, halts if and only
  if the conjecture is false (`Counts.halts_iff`). Here the counterexample side and the for-ever side of
  the theorem are proved.
- [Table.lean](Table.lean) (generated): `m27`, one step lemma per cell, the fact that `m27` contains the
  core, and the table printed back.
- [Body.lean](Body.lean): what `m27` does with one number: the exits of the divisor search and the flags,
  then the four cases (`num_prime`, `num_other`, `num_square_pass`, `num_square_halt`).
- [Start.lean](Start.lean): from the blank tape to the test of 13 in 1876 steps, by computation in the
  kernel, in 14 parts of 134 steps with the configurations between them written out (generated).
- [Main.lean](Main.lean): `m27_halts_iff` and `m27_halts_iff_consecutive`.

There is no `sorry`. Both theorems use only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `Main.lean` ends with `#print axioms` for both under `#guard_msgs`, so the build fails if
the list changes. About 1,400 lines are new (about 340 of them generated: `Table.lean` and
`Start.lean`, by scripts that are not in this repository).

## Tests

[check.py](check.py) tests the table by simulation, with its own reader and simulator:

```
python check.py
```

- From the blank tape, 10,000,000 steps: no halt; the test of 2 after 12 steps, the test of 13 after 1876
  steps, then the tests of 14, 15, …, 91 in order, and at each one from 13 on the flag `g2`, the count
  and the junk are the true ones. The squares 25 and 49 are passed. `python check.py STEPS` runs longer.
  A faster simulator (not in this repository) made the same comparison up to the test of 400
  (3,546,264,482 steps; the squares 121, 169, 289 and 361 are passed).
- 1,204 made-up cases, started at the test of a number with the count and the junk set by hand: at the
  square of a prime the machine halts exactly when the count is below 4 (160 cases, 64 of them halting);
  at a prime the count goes up by one, at any other number the zone is unchanged (1,044 cases).
- The rows of the table file are the rows that `Table.lean` prints back.

No real square of a prime makes the machine halt, so the halting branch is tested with made-up counts
only.

A limited search near this table gave no machine with 26 states: exact merging of states (also with
`S1`, `S2`, `S3` reading 0 left free, because `S4` alone would be enough for the check), and every change
of one, two or three cells that still passes a set of test cases, followed by the same merging. Seven
changed tables merged to 26 or 25 states, and all seven fail to halt in a case where they must (for
example at a count of 3 with four or more cells of junk). This does not rule out 26 states. The scripts
are not in this repository.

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

MIT ([LICENSE](../LICENSE)), except [../Core12/Machines.lean](../Core12/Machines.lean), which is copied from
google-deepmind/cryptids and stays under Apache 2.0 (Google LLC; text in [LICENSE-APACHE](../LICENSE-APACHE)).
In [../Core12/Core.lean](../Core12/Core.lean) the tape and step helpers are adapted from
`Cryptids/ErdosTernary15.lean` of the same repository (Apache 2.0, Copyright 2026 Google LLC) and stay under
Apache 2.0; the file header there says so.

Claude (Anthropic) was used as assistant.
