# A 38-state Turing machine for the second Hardy-Littlewood conjecture, proved in Lean

This folder has a Lean 4 proof that a 38-state, 2-symbol Turing machine halts on the blank tape if and
only if the second Hardy-Littlewood conjecture is false:

```lean
theorem m38_halts_iff : ConjectureMachines.Halts m38 ↔
    ¬ ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y
```

The full name is `ConjectureMachines.HardyLittlewood2.m38_halts_iff`. The
[second Hardy-Littlewood conjecture](https://en.wikipedia.org/wiki/Second_Hardy%E2%80%93Littlewood_conjecture)
says that π(x + y) ≤ π(x) + π(y) for all x, y ≥ 2, where π(n) is the number of primes up to n: the y
numbers after x never hold more primes than the numbers 1, …, y. It is open, so deciding whether this one
machine halts would settle it. Hensley and Richards showed in the 1970s that it cannot hold together with the
prime k-tuples conjecture, so it is widely believed to be false, with a first counterexample far beyond
any computation.

## Earlier machines

- Charlie Reams, 79 states
  ([calr3/tinycryptids](https://github.com/calr3/tinycryptids/tree/main/hardylittlewood2), November 2026),
  with a Lean proof. The [bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids)
  listed it as the record before this machine.

No machine for this statement was found in
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids),
[ralphrazzouk/busybeaver](https://github.com/ralphrazzouk/busybeaver) or
[GregoryMorse/NP-complete](https://github.com/GregoryMorse/NP-complete) (checked on 2026-12-26).

This machine is built on Reams's machine. From it come:

- **the reduction** (see "What the machine tests"): the conjecture is turned into a comparison of the
  newest gaps between primes with the oldest ones, done once for each new prime with one counter. Reams's
  machine works with half gaps, this one with the gaps themselves;
- **the layout of the check**, mirrored (left and right swapped): two lists of the gaps, one newest first
  and one oldest first; the block `C` for the gap since the last prime, which gets one cell per composite
  number and becomes a block of the lists; two cursors that are holes in the blocks, and a parked cursor
  between two checks; one counter beyond four 0s at the end of the tape, with a trip from a cursor to the
  counter and back for every cell; and the end of a check, where the counter with two more cells is the new
  block and the top cursor stays parked in the block of the oldest gap;
- **the states of the check**: the 28 states `Bf` to `SR2` of the 50-state table are 28 of the 47 states
  of the function `check()` in Reams's `hardylittlewood2/build.py`, mirrored, under the state names used there. Of their
  50 defined cells, 37 are Reams's cells, 8 are changed and 5 are new; the other 19 check states of that function are not used.
  The halting cell (`Zs` reading 0) is Reams's;
- **the step from a readable table to the final one** by merging states whose cells do not clash: the
  method of Reams's `tools/minimize.py`. The merge here was found with a script of its own.

What is different: the primality test, with the number under test as one block `M` where Reams's machine has
two blocks for a trial division; the size of a block (g + 1 cells for a gap g); one set of states for the
moves of both cursors; the states that start and end a check; and the start from the blank tape, found by a
search. The Lean proof is new; no Lean code of that machine is used.

This machine also uses a 12-state primality test, in [../Core12/](../Core12/). It is a variant of the
primality kernel of `goldbach_19` by Teruhashisama
([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47)); the
[README there](../Core12/README.md) says what is changed and names the Goldbach machines before it.

## The machine

The tables are in this folder:

- [hl2_38.txt](hl2_38.txt): the 38-state machine, one state per line: the state name, then the cell for
  reading 0, then the cell for reading 1 (`1 L N` = write 1, move left, go to state `N`). `E` is the start
  state. A name `a=b=…` means that the states `a`, `b`, … of the 50-state table are merged into one state.
  `HALT` is the only undefined cell (`Zs` reading 0): the machine halts if it reads it.
- [hl2_50.txt](hl2_50.txt): the readable 50-state form. The proof is about this machine, `m50`, and `m38`
  is its merge (see "The proof"). `HALT` and `-` are its undefined cells; `HALT` is the only one it reads.

The same rows are in `Table.lean` (`m38`, `m50`); the Lean files do not read the table files. The two files
are written from the Lean tables by a script, and both were compared cell by cell with the tables that were
tested before the proof.

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy is [../Core12/Machines.lean](../Core12/Machines.lean)
(the same file as in the other folders of this repository). State 0 of `m38` is `E`.

`Nat.primeCounting` is Mathlib's π: `Nat.primeCounting n` is the number of primes less than or equal to n.

## What the machine tests

Let p₀ = 2, p₁ = 3, p₂ = 5, … be the primes. The conjecture is false if and only if

    p(a + b) + 1 < p(a) + p(b)   for some a, b ≥ 1

(`crit_iff_violation` in `NT.lean`). In one direction, x = p(a + b) − p(a) + 1 and y = p(a) − 1 give
π(y) = a, π(x + y) = a + b + 1 and π(x) ≤ b.

The machine keeps the sequence q₀ = 1, q₁ = 3, q₂ = 5, q₃ = 7, q₄ = 11, … (1 and the odd primes) as the
list of its gaps gᵢ = qᵢ₊₁ − qᵢ. When it finds the next term, it asks whether for some i the i newest gaps
(the new one included) sum to less than the i oldest gaps. That is the condition above with a + b the index
of the new term, since the sum of the i oldest gaps is qᵢ − 1.

## How the machine works

Everything is unary; a gap g is a block of g + 1 ones. At the test of the number m, when the gaps
g₀, …, gⱼ are known, the tape is

```
M 0 C 00 [gⱼ] 00 … 00 [g₁] 00 1 0 1 00 [g₀] 00 [g₁] 00 … 00 [gⱼ]
```

with the machine in state `D` on the last cell of `M`, and nothing else on the tape.

- `M` is a block of m ones, the number under test.
- `C` is a block of m − q − 1 ones, where q is the last term of the sequence below m. It is empty right
  after a prime.
- The first list has the gaps newest first. Its last block, for the oldest gap g₀ = 2, is `1 0 1`: the 0 on
  its second cell is the parked cursor.
- The second list has the same gaps oldest first.

One round:

- **Test** (12 states, the core): it ends in `K` reading a 0, and `V` tells the two outcomes apart.
- **Composite** (`V`, `LL`, `RR`, `E1`): `M` and `C` get one more cell each, and m + 1 is tested.
- **Prime** (`V`, `D`, `E`, `W`, `PR`, `p1` to `p4`): `K`, `V`, `D`, `E` and `W` add five cells on the left
  of `M`, and `p1` to `p4` clear three cells near its right end. Then `M` has m + 1 cells and is followed by
  `000`, and its old last cell, the old separator and `C` are the block `1 0 1…1` of the new gap, with a 0
  on its second cell: the top cursor.
- **Check** (the other 28 states; `p4` and `E1` take part once each). The *top* cursor walks to the right
  through the block of the new gap and then through the first list. The parked cursor is the *bottom*
  cursor: it leaves the block `1 0 1` and walks through the second list. They take turns, one block each. A
  counter in unary is at the right end of the tape, behind `0000`. For every cell that a cursor moves, the
  machine makes a trip: a walk to the right over all the blocks (`H1a` to `H5a`, `H1s` to `H4s`), a change
  of the counter by one cell (`Bn1`, `Bn2`, `Xa` add one; `Xs`, `Ys`, `Zs` take one away) and a search back
  to the left for the cursor (`AR1`, `AR2`, `AQ1`, `AQ2`, `SR1`, `SR2`, with `Bn1` to `Bn3` to step around the
  block of the bottom cursor). In a block of gap g a cursor makes g − 2 steps: those of the top cursor add
  g − 2 cells to the counter, those of the bottom cursor take g − 2 away, and the step on to the next block
  changes the counter by one cell the other way. So after a turn of each the counter has changed by the
  difference of the two gaps. A trip that must take a cell from a counter of one cell reads the undefined
  cell (`Zs` reading 0), and the machine halts.
- **End of a check**: when the bottom cursor has left the last block, the counter with two more cells is
  the block of the new gap: the new last block of the second list. The top cursor is then in the block
  `1 0 1`, parked, the block of the new gap is the first block of the first list, and `C` is empty. `AQ1`,
  `AQ2`, `Tf`, `Ta` and `E1` hand over to the test of m + 1.

The two cursors move with the same states (`Bb`, `Bc`, `Bn1` to `Bn3`, after `Tf`, `Ta` or `Bf`, `Ba`). A
step of a cursor inside its block starts a trip that takes a cell from the counter, and a step from one
block to the next starts a trip that adds one; a trip changes its kind when it passes a block with a cursor
on its second cell. The trips of the top cursor pass the block of the bottom cursor, those of the bottom
cursor pass no such block, so the two cursors have opposite effects with one set of states. The first trip
of a check is a case of its own: it writes the first cell of the counter, through `p4` (`first_trip` in
`Test.lean`).

**Start.** From the blank tape the machine starts in `E`. After 454 steps it is at the test of 6 with the
true tape `111111 000 111 00 101 00 111 00 111`: `C` is empty and both lists have the gaps 2, 2 of the terms
1, 3, 5. The check at the term 5 is not made; it cannot fail, since 5 + 1 < 3 + 3 is false (`bad_iff_crit`
in `Main.lean` covers this). Six cells of the 50-state table serve only the start: the proof of the rounds
does not use them, and in a run of 5,000,000 steps they are not read after step 366. In the 38-state table
five of them are also cells of a merged state, and one is left: `p3` reading 0, read once in that run, in
the seventh step.

**How the table was found.** A first table, with Reams's check and the new primality test, had 77 states
and merged to 56. It was then made smaller in steps (48, 45, 40, 39, 38), first by hand and then by a
computer search: changes of up to three cells of the table that leave the tape at every test as it is,
each followed by an exact merge of the states and a search for a start from the blank tape. Some cells of
the table come from that search. The proof was written for the final table.

## The proof

- [../Core12/Core.lean](../Core12/Core.lean): the primality test, proved once for every machine that
  contains its 21 cells (`Core.test_prime`, `Core.test_composite`).
- [NT.lean](NT.lean): the conjecture fails if and only if p(a + b) + 1 < p(a) + p(b) for some a, b ≥ 1
  (`crit_iff_violation`).
- [Table.lean](Table.lean) (generated): `m50`, `m38`, the state map `fmap : Fin 50 → Fin 38`, one step
  lemma per cell of `m50`, `sim_ok`, which checks by `decide` that every defined cell of `m50` is a cell of
  `m38` with the same write and move and the mapped next state, and `core : Core m50`.
- [Walk.lean](Walk.lean): lists of blocks on the tape, the walks to the right, the counter, the searches to
  the left, and one move of a cursor.
- [Check.lean](Check.lean): one move of a cursor with its trip (`top_in`, `top_x`, `bot_in`, `bot_in_halt`,
  `bot_x`, `bot_end`), and `rounds`: a whole check halts exactly when the condition `hb` on the two lists
  holds, and if not, it ends with the new gap in both lists.
- [Test.lean](Test.lean): a composite number (`comp_step`) and a prime number (`prime_check`).
- [Seed.lean](Seed.lean): `m50` reaches the test of 6 from the blank tape in 454 steps, by computation in
  the kernel (`decide +kernel`).
- [Main.lean](Main.lean): the sequence q and its gaps; the tape at the first test after every new term
  (`St`, `round_j`, `reach`) and at the composite numbers between (`comp_run`); `m50` halts if some check
  fails (`halts50`) and runs for ever if none does (`runs50`); `m38` runs the same way as `m50`
  (`sim_run`), and the halting cell of `m50` is also undefined in `m38`, so `halts38_iff`; then
  `bad_iff_crit` and `m38_halts_iff`.

The proof is on the 50-state table, which is readable, and passes to `m38` through `fmap`. There is no
`sorry`. The theorem `m38_halts_iff` uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `Main.lean` ends with `#print axioms m38_halts_iff` under `#guard_msgs`, so the build fails
if the list changes. About 2,000 lines are new (328 of them generated: `Table.lean`, by a script that is
not in this repository).

## Tests

[check.py](check.py) tests both tables by simulation, with its own reader, simulator and tape decoder:

```
python check.py
```

- From the blank tape, 20,000,000 steps: the two machines make the same run, neither halts, and all 50
  states of the 50-state table are visited.
- In that run the tape is decoded at every test and compared with the layout above: 121 tests in a row,
  the numbers 6, …, 126.
- 2,000 made-up lists of gaps, started at a prime: both machines halt exactly when the condition says (496
  cases), and in the other cases the tape after the check has the new gap in both lists.

The script takes about half a minute. These tests were written before the proof. Longer tests with scripts
that are not in this repository (60,000,000 steps from the blank tape, 600,000 random lists) gave the same
result. A search for a 37-state machine near this one (changes of up to three cells of the table, start-ups
with up to four extra cells; the scripts are not in this repository) found none.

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

MIT ([LICENSE](../LICENSE)), with these exceptions:

- [../Core12/Machines.lean](../Core12/Machines.lean) is copied from google-deepmind/cryptids and stays
  under Apache 2.0 (Google LLC; text in [LICENSE-APACHE](../LICENSE-APACHE)). In
  [../Core12/Core.lean](../Core12/Core.lean) the tape and step helpers are adapted from
  `Cryptids/ErdosTernary15.lean` of the same repository (Apache 2.0, Copyright 2026 Google LLC) and stay
  under Apache 2.0; the file header there says so.
- The cells of the check that come from the table of Charlie Reams's machine (see "Earlier machines") are
  Reams's work. They are in [hl2_50.txt](hl2_50.txt), [hl2_38.txt](hl2_38.txt) and [Table.lean](Table.lean).
  That repository states no licence, so the MIT licence here does not cover them.

Claude (Anthropic) was used as assistant.
