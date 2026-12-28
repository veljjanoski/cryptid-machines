# A 36-state Turing machine for Gilbreath's conjecture, proved in Lean

This folder has a Lean 4 proof that a 36-state, 2-symbol Turing machine halts on the blank tape if and
only if Gilbreath's conjecture is false:

```lean
theorem m36_halts_iff : ConjectureMachines.Halts m36 ↔ ¬ GilbreathConjecture
```

The full name is `ConjectureMachines.Gilbreath.m36_halts_iff`. Write the primes in a row, under it the
absolute differences of neighbours, under that the absolute differences of that row, and so on:

```
2   3   5   7   11   13   17
  1   2   2   4    2    4
    1   0   2    2    2
      1   2   0    0
        1   2   0
          1   2
            1
```

[Gilbreath's conjecture](https://en.wikipedia.org/wiki/Gilbreath%27s_conjecture) says that every row after
the row of the primes starts with 1. It is open, so deciding whether this one machine halts would settle it.

## Earlier machines

- Charlie Reams, 97 states
  ([calr3/tinycryptids](https://github.com/calr3/tinycryptids/tree/main/gilbreath), November 2026), with a
  Lean proof. The [bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids) listed it
  as the record before this machine.
- Gregory Morse, 182 states
  ([GregoryMorse/NP-complete](https://github.com/GregoryMorse/NP-complete/blob/main/machines/gilbreath_native.txt),
  December 2026), with a Lean proof.

No machine for this statement was found in
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) or
[ralphrazzouk/busybeaver](https://github.com/ralphrazzouk/busybeaver) (checked on 2026-12-26).

From Reams's machine come:

- **what is computed**: the machine keeps the last entry of every row after the row of the primes (the last
  prime itself is not kept), and at a new prime, with g the gap to the prime before it, the list S₁, S₂, …
  becomes g, |g − S₁|, ||g − S₁| − S₂|, … The last entry of the new list is the first entry of a new row,
  and it must be 1;
- **the gap as a block of its own**, which gets one cell per composite number and is the first `L` of the
  update (the block `R` here);
- **how one step |L − B| is made**: a hole moves through the block of `L`, one cell per round, and each
  round takes a cell from the block `B` or, when `B` is used up, adds a cell to a new block `Z`, which is
  the next `L`.

What is different: the list is updated where it stands (Reams's machine rebuilds it as a queue at the other end
of the tape), so in every round the blocks behind move by one cell; when `B` is the longer block, what is
left of it is the next `L` at once; the sizes of the blocks; the primality test, with the number under test
as one block; and the start from the blank tape. The table was designed for this layout and is not derived
from Reams's table, and no Lean code of that machine is used.

This machine uses:

- a 12-state primality test, in [../Core12/](../Core12/). It is a variant of the primality kernel of
  `goldbach_19` by Teruhashisama
  ([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47)); the
  [README there](../Core12/README.md) says what is changed and names the Goldbach machines before it;
- the path after a composite number (`V` reading 1, `LL`, `RR`, `E1`), which is the same as in the
  Hardy-Littlewood machine in [../HardyLittlewood2/](../HardyLittlewood2/);
- the step from a readable table to the final one by merging states whose cells do not clash. This is the
  method of `tools/minimize.py` in calr3/tinycryptids; the merge here was found with a script of its own.

## The machine

The tables are in this folder:

- [gilbreath36.txt](gilbreath36.txt): the 36-state machine, one state per line: the state name, then the
  cell for reading 0, then the cell for reading 1 (`1 L w1` = write 1, move left, go to state `w1`). `k3` is
  the start state. A name `a=b` means that the states `a` and `b` of the 39-state table are merged into one
  state. `HALT` is the only undefined cell (`k3` reading 1): the machine halts if it reads it.
- [gilbreath39.txt](gilbreath39.txt): the readable 39-state table. It has no start-up, so it is not a
  machine to run from the blank tape; its runs start at the test of a number. The proof is about this table,
  `m39`, and `m36` is its merge plus one cell (see "The proof"). Its cells marked `-` are never read.

The same rows are in `Table.lean` (`m36`, `m39`); the Lean files do not read the table files. The two files
are written from the Lean tables by a script, and the 36-state table was compared cell by cell with the
table that was tested before the proof.

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy is [../Core12/Machines.lean](../Core12/Machines.lean)
(the same file as in the other folders of this repository). State 0 of `m36` is `k3`.

The conjecture is stated in [NT.lean](NT.lean):

```lean
noncomputable abbrev p (k : ℕ) : ℕ := nth Nat.Prime k

noncomputable def tri : ℕ → ℕ → ℕ
  | 0, n => p n
  | k + 1, n => (tri k (n + 1) - tri k n) + (tri k n - tri k (n + 1))

def GilbreathConjecture : Prop := ∀ k, 1 ≤ k → tri k 0 = 1
```

`Nat.nth Nat.Prime k` is Mathlib's k-th prime, counted from `p 0 = 2`. Row 0 of the triangle is the row of
the primes. Subtraction of natural numbers stops at 0, so `(a - b) + (b - a)` is |a − b|.

## How the machine works

Everything is unary. At the test of the number m the tape is

```
M 0 R 0 L₁ 0 L₂ 0 … 0 Lₙ
```

with the machine in state `D` on the last cell of `M`, and nothing else on the tape.

- `M` is a block of m ones, the number under test.
- `R` is a block of m − q − 1 ones, where q is the largest prime below m. It is empty right after a prime.
- `L₁, …, Lₙ` are the last entries of the rows 1, …, n of the triangle on the primes below m. The first
  one is the last gap; it is at least 2 and an entry v is stored as v − 1 ones. Every other entry v is
  stored as v + 1 ones. One 0 separates two blocks, and after the last block the tape is blank.

One round (the state names and counts are those of the 39-state table; in the 36-state machine `E` and
`k2`, `E1` and `k1`, `p1` and `e1` are one state each):

- **Test** (12 states, the core): it ends in `K` reading a 0, and `V` tells the two outcomes apart.
- **Composite** (`V`, `LL`, `RR`, `E1`): `M` and `R` get one more cell each, and m + 1 is tested.
- **Prime** (`V`, `PR`, `p1`): `M` gets one more cell and moves one cell to the left. Then `R` has g − 1
  cells for the gap g: it is the first block of the new list, and the first *carry*.
- **Update** (the other 21 states, the end included). A carry is a block with a hole that moves through it
  one cell per round. In each round the block `B` after the carry loses a cell (*eat*) while it has two or
  more; then its last cell goes and a new block `Z` is started behind it (*bounce*); then `Z` gets one more
  cell per round (*grow*). When the hole has passed the whole carry, the carry is a finished block of the
  new list. The next carry is what is left of `B`, or else `Z` with one more cell in front: while `Z`
  grows, two 0s stand before it, and `xt` fills the second one. A carry of w + 1 cells and a block of
  b + 1 cells give a next carry of |w − b| + 1 cells. After an eat the blocks from `B` on move one cell to
  the left (`ya`, `yb`), and after a bounce or a grow the blocks after `Z` move one cell to the right
  (`pA`, `pB`), so the blocks behind stay one 0 apart.
- **End** (`k1`, `k2`, `k3`, `w1`, `w2`): the last carry is the new last entry. If it is `1 0` (the value
  1), `k3` fills the hole, `w1` and `w2` walk back to `M`, and m + 1 is tested. If it is longer (2 or more),
  `k3` reads a 1 and the machine halts.

The new last entry is never 0: the first entry of every row after the primes is odd and all its other
entries are even (`tri_parity` in `NT.lean`). The machine is not built for that case (on such a list it
would run to the right for ever), and it does not need to be.

The first entry of the list and the block `R` are stored with two cells fewer than the other blocks (v − 1
cells for the value v, not v + 1). The update treats all blocks alike, and the two shifts cancel (`enc_ext`
in `Main.lean`).

**Start.** From the blank tape the machine starts in `k3`. Its cell for `D` reading 0 is the one cell that
the 39-state table does not have. The start-up reads it once, in the fourth step; after the start-up the
machine runs as the 39-state table does, so it is not read again. After 248 steps the machine
is at the test of 6 with the true tape `111111 0 0 1 0 11`: no cell in `R`, and the list 2, 1. So the
machine itself looks at the rows from row 3 on. Rows 1 and 2 start with 1 (`tri_one_zero`, `tri_two_zero`).

## The proof

- [../Core12/Core.lean](../Core12/Core.lean): the primality test, proved once for every machine that
  contains its 21 cells (`Core.test_prime`, `Core.test_composite`).
- [NT.lean](NT.lean): the triangle `tri`, the conjecture, the parity of the entries, the list `diag n` of
  the last entries of the rows 1, …, n, and its update `ext` (`diag_succ`).
- [Table.lean](Table.lean) (generated): `m39`, `m36`, the state map `fmap : Fin 39 → Fin 36`, one step
  lemma per cell of `m39`, `sim_ok`, which checks by `decide` that every defined cell of `m39` is a cell of
  `m36` with the same write and move and the mapped next state, and `core : Core m39`.
- [Blocks.lean](Blocks.lean): lists of blocks on the tape (`BW`) and the passes over them.
- [Update.lean](Update.lean): the rounds `eat`, `bounce`, `grow`; `carry_step`; the end (`end_ok`,
  `end_halt`); and `update`: the whole update turns the list `bs` into `ext w bs`; the machine goes on to
  the next test if the last entry is 1 and halts if it is 2 or more.
- [Test.lean](Test.lean): a composite number (`comp_step'`) and a prime number (`prime_step`).
- [Seed.lean](Seed.lean): `m36` reaches the test of 6 from the blank tape in 248 steps, by computation in
  the kernel (`decide +kernel`).
- [Main.lean](Main.lean): the tape at the test of every m ≥ 6 (`St`, `comp_round`, `prime_round`,
  `reach`); `m39` halts from the test of 6 if and only if some row does not start with 1; `m36` runs the
  same way as `m39` (`sim_run`), and the halting cell of `m39` is also undefined in `m36` (`sim_halt`), so
  `halts36_iff`; then `m36_halts_iff`.

The proof is on the 39-state table, which is readable, and passes to `m36` through `fmap`. There is no
`sorry`. The theorem `m36_halts_iff` uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `Main.lean` ends with `#print axioms m36_halts_iff` under `#guard_msgs`, so the build fails
if the list changes. About 1,500 lines are new (302 of them generated: `Table.lean`, by a script that is
not in this repository).

## Tests

[check.py](check.py) tests the 36-state table by simulation, with its own reader and simulator and with the
triangle rebuilt from its definition:

```
python check.py
```

- From the blank tape, 30,000,000 steps: the machine does not halt, the tests are the numbers 6, …, 140 in
  order, and at each of the 135 tests the whole tape is the one described above.
- 2,100 made-up lists, started at a prime: the machine halts exactly when the new last entry is not 1 (916
  cases), and in the other cases the tape at the next test holds the updated list.

The made-up lists have the parity of the real triangle. The script takes about half a minute. These tests
were written before the proof. A search for a 35-state machine near this one (changes of up to three cells
in five forms of the 39-state table, start-ups with up to four extra cells; the scripts are not in this
repository) found none.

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
