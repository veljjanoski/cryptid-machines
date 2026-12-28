# A 73-state Turing machine for the Feit–Thompson conjecture, proved in Lean

This folder has a Lean 4 proof that a 73-state, 2-symbol Turing machine halts on the blank tape if and
only if the Feit–Thompson conjecture is false:

```lean
def FeitThompsonConjecture : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ¬ (p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1)

theorem m73_halts_iff : ConjectureMachines.Halts m73 ↔ ¬ FeitThompsonConjecture
```

The full name is `ConjectureMachines.FeitThompson.m73_halts_iff`. The
[Feit–Thompson conjecture](https://en.wikipedia.org/wiki/Feit%E2%80%93Thompson_conjecture) (1962) says that
there are no distinct primes p and q such that (p^q − 1)/(p − 1) divides (q^p − 1)/(q − 1). It is open, so
deciding whether this one machine halts would settle it.

## Earlier machines

- Charlie Reams, 106 states
  ([calr3/tinycryptids](https://github.com/calr3/tinycryptids/tree/main/feitthompson), November 2026), with
  a Lean proof. The [bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids) listed it
  as the record before this machine.

No other machine for this statement was found in
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (open pull requests included),
[ralphrazzouk/busybeaver](https://github.com/ralphrazzouk/busybeaver) or
[GregoryMorse/NP-complete](https://github.com/GregoryMorse/NP-complete) (checked on 2026-12-27).

Write rep(b, n) = 1 + b + … + b^(n−1) = (b^n − 1)/(b − 1). This machine has in common with Reams's machine:

- **what is searched**: for primes x < y only rep(y, x) ∣ rep(x, y) can hold, because rep(x, y) is the
  larger number. So the machine goes through the pairs of primes x < y and tests that one divisibility
  (in Reams's proof: `rep_lt`, `ft_iff`; here: `gsum_lt_rep`, `counter_iff` in [NT.lean](NT.lean), proved
  anew);
- **Horner's rule** for rep: rep(b, n + 1) = b · rep(b, n) + 1, one round per unit of the exponent;
- **the step from a readable table to the final one** by merging states whose cells do not clash. This is
  the method of `tools/minimize.py` in calr3/tinycryptids; the merge here was found with a script of its
  own.

What is different: the numbers are tested for primality one by one by a 12-state test on a single block
(Reams's machine keeps the list of all primes found so far and divides by them); the two big numbers are made
as *distances*, runs of zeros that a rolling block leaves behind, and only the smaller one is then filled
in as a block (Reams's machine appends copies of a block); the divisibility test is one more roll (Reams's machine steps two cyclic holes); and the
pairs with x = 2 are left out, since rep(y, 2) = y + 1 is even and rep(2, y) is odd. The table was designed
for this layout and is not derived from Reams's table, and no Lean code of that machine is used.

This machine uses a 12-state primality test, in [../Core12/](../Core12/). It is a variant of the primality
kernel of `goldbach_19` by Teruhashisama
([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47)); the
[README there](../Core12/README.md) says what is changed and names the Goldbach machines before it.

## The machine

The tables are in this folder:

- [feitthompson73.txt](feitthompson73.txt): the 73-state machine, one state per line: the state name,
  then the cell for reading 0, then the cell for reading 1 (`1 L B` = write 1, move left, go to state `B`).
  `N72` is the start state. A name `a=b` means that the states `a` and `b` of the 97-state table are merged
  into one state. `HALT` (`P` reading 1) is the cell on which the machine halts. One more cell is undefined
  (`N72` reading 1, marked `-`); the run from the blank tape never reads it.
- [feitthompson97.txt](feitthompson97.txt): the readable 97-state table. It has no start-up, so it is not
  a machine to run from the blank tape; its runs start at the test of a number. The proof is about this
  table, `m97`, and `m73` is its merge plus one state for the start-up (see "The proof"). Its cells marked
  `-` are never read.

The same rows are in `Table.lean` (`m73`, `m97`); the Lean files do not read the table files. The two files
are written from the Lean tables by a script, and the 73-state table was compared cell by cell with the
table that was tested before the proof.

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy is [../Core12/Machines.lean](../Core12/Machines.lean)
(the same file as in the other folders of this repository). State 0 of `m73` is `N72`.

The conjecture is stated in [Main.lean](Main.lean), as shown at the top. `Nat.Prime` is Mathlib's. The
subtraction and the division are those of the natural numbers; for a prime p (so p ≥ 2) the quotient
`(p ^ q - 1) / (p - 1)` is exact and equals 1 + p + … + p^(q−1) (`gsum_eq_div`).

## How the machine works

Everything is unary. Write D = rep(y, x) and N = rep(x, y) for a pair x < y.

**The order of the tests.** The machine works in two phases.

- *y phase*: one block, the candidate, is tested by the core. A composite candidate grows by one cell. A
  prime candidate y is split into two blocks and the x phase starts.
- *x phase*: the tape is `Rt 0 0 L 0 post 0 cell`, where the cells of `L` and `Rt` together are y. `L` is
  tested by the core. If it is a prime x, the pair test of (x, y) runs. Then, or if `L` is composite, one
  cell goes from `Rt` to `L`. When `Rt` is used up, the y phase goes on with y + 1.

`L` starts with 3 cells, so the pairs come in the order (3,5) (3,7) (5,7) (3,11) (5,11) (7,11) (3,13) …

**The Horner loop** (11 states, [H1.lean](H1.lean)). On the tape `E 0 R 0…0 B` the block `B` is a roller:
its left cell is erased and written again after its right end, so one lap moves it one cell more than its
length. Each lap costs one cell of the counter `R`, and that cell becomes a zero too: with b cells in `B`,
a lap adds b + 2 zeros in front of `B`. When `R` is used up, the last cell of `E` is taken and `R` is
filled again with all the zeros in front of `B` but one. So each cell of `E` turns a counter of r cells
into one of (b + 2) r + 1 cells: Horner's rule. With e cells in `E`, the loop ends with
rep(b + 2, e + 2) + 2 zeros in front of `B`.

**The pair test** ([PassA.lean](PassA.lean), [PassB.lean](PassB.lean), [PairTest.lean](PairTest.lean)).

- A copy loop ([Copy.lean](Copy.lean)) makes the blocks of the first run from `L` and `Rt`: `E` with
  x − 2 cells and `B` with y − 2 cells. The first run leaves D + 2 zeros.
- The first of these zeros becomes a cell of a mark next to the post, the second stays, and the other D
  are filled but for the last one: the block `Z` has D − 1 cells.
- The copy loop makes a new roller of x − 2 cells behind `B`, and `B` itself (y − 2 cells) is the block
  that the second run uses up. The second run leaves N + 2 zeros between `Z` and the roller.
- **The free roll** ([Roll.lean](Roll.lean)): `Z` rolls to the right over these zeros, D cells per lap.
  After each cell the two cells ahead are looked at. If the first of them holds a 1, the machine halts:
  that happens exactly if D divides N. If the second one does, the roll ends, a cleanup erases the work
  cells, and the x phase goes on.

**Start.** From the blank tape the machine starts in `N72`, the one state that the 97-state table does not
have. After 118 steps it is at the first test of the true run: the y phase with the candidate 5. The
numbers below 5 need no test: the first pair is (3, 5).

## The proof

- [../Core12/Core.lean](../Core12/Core.lean): the primality test, proved once for every machine that
  contains its 21 cells.
- [NT.lean](NT.lean): `gsum b n` = 1 + b + … + b^(n−1), Horner's rule, and `counter_iff`: a counterexample
  exists if and only if there are primes 3 ≤ x < y with `gsum y x ∣ gsum x y`.
- [Table.lean](Table.lean) (generated): `m97`, `m73`, the state map `fmap : Fin 97 → Fin 73`, one step
  lemma per cell of `m97`, and the check by `decide` that every defined cell of `m97` is a cell of `m73`
  with the same write and move and the mapped next state.
- [Words.lean](Words.lean): helpers. [Go.lean](Go.lean) (generated): the tactic that takes one step.
- [H1.lean](H1.lean): the Horner loop. [Roll.lean](Roll.lean): the free roll. [Copy.lean](Copy.lean): the
  copy loop.
- [PassA.lean](PassA.lean), [PassB.lean](PassB.lean): the blocks of the two runs.
  [PairTest.lean](PairTest.lean): the whole pair test halts exactly if D ∣ N, and otherwise ends in the
  cleanup.
- [Test.lean](Test.lean): the primality test from its two entries.
- [Order.lean](Order.lean): the two phases. From six facts about the glue (the structure `Loop`) it proves
  that with a hit the machine reaches its halting cell and without one it runs for ever.
  [Loop.lean](Loop.lean) proves the six facts for `m97`.
- [Seed.lean](Seed.lean): `m73` reaches the first test from the blank tape in 118 steps, by computation in
  the kernel.
- [Final.lean](Final.lean): `m73` runs the same way as `m97` under `fmap`, and the halting cell of `m97` is
  the halting cell of `m73`. [Main.lean](Main.lean): `m73_halts_iff`.

The proof is on the 97-state table, which is readable, and passes to `m73` through `fmap`. There is no
`sorry`. The theorem `m73_halts_iff` uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `Main.lean` ends with `#print axioms m73_halts_iff` under `#guard_msgs`, so the build fails
if the list changes. About 2,750 lines are new (750 of them generated: `Table.lean` and `Go.lean`, by a
script that is not in this repository).

## Tests

[check.py](check.py) tests the 73-state table by simulation, with its own reader and simulator:

```
python check.py
```

- From the blank tape: the first three pair tests are (3,5), (3,7), (5,7), and in each the block `Z` has
  D − 1 cells and the gap has N + 2 zeros (81,393,353 steps). `python check.py 4` goes on to the pair
  (3,11), about 3.1 · 10⁹ steps. The pair (5,11) is out of reach: a pair test costs of the order of N² steps.
- 1,320 made-up cases, the tape of a pair test with made-up numbers D and N: the machine halts exactly when
  D divides N (261 cases), and otherwise reaches the test of the next number (8 of these runs are followed
  to the next pair test, which has the true sizes).

These tests were written before the proof. No real pair test halts, so the halting branch is tested with
made-up numbers only. A search for a smaller machine near this one (changes of one or two cells of the
readable table, each followed by the exact merge; start-ups with one new state; the scripts are not in
this repository) gave this table; a merge of its 97 states into fewer than 72 was not found and not ruled
out.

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
