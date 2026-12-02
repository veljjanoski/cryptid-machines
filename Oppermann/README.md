# A 21-state Turing machine for Oppermann's conjecture, proved in Lean

This folder has a Lean 4 proof that a 21-state, 2-symbol Turing machine halts on the blank tape if and
only if Oppermann's conjecture is false:

```lean
theorem halts_oppermann21_iff_exists_gap :
    ConjectureMachines.Halts oppermann21 ↔
      ∃ n : ℕ, 2 ≤ n ∧
        ((∀ p : ℕ, p.Prime → ¬ (n ^ 2 - n < p ∧ p < n ^ 2)) ∨
         (∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < n ^ 2 + n)))

theorem halts_oppermann21_iff_not_oppermann :
    ConjectureMachines.Halts oppermann21 ↔ ¬ OppermannConjecture
```

The full names are `ConjectureMachines.Oppermann21.halts_oppermann21_iff_exists_gap` and
`ConjectureMachines.Oppermann21.halts_oppermann21_iff_not_oppermann`. Oppermann's conjecture says that for
every n ≥ 2 there is a prime strictly between n² − n and n², and one strictly between n² and n² + n. It is
open, so deciding whether this one machine halts would settle it.

## Earlier machines

- `oppermann_22`, 22 states, by Daniel Veljjanoski, the author of this machine, in
  [google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Oppermann22.lean`,
  November 2026), with a Lean proof of the same two statements. The
  [bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids) listed it as the record
  before this machine.
- Joseph Jabbour and Ralph Razzouk, 28 states
  ([ralphrazzouk/busybeaver](https://github.com/ralphrazzouk/busybeaver/tree/master/problems/oppermann),
  September 2026), with a Lean proof.
- Charlie Reams, 45 states ([calr3/tinycryptids](https://github.com/calr3/tinycryptids/tree/main/oppermann),
  November 2026), with a Lean proof.

The machines of Jabbour and Razzouk and of Reams both walk the blocks between consecutive quarter-squares,
as this machine does. Reams's machine also tracks the block with a register of cells whose hole moves two
cells per tested number, and with a flag set by a prime.

This machine uses:

- the walker and the block logic of `oppermann_22`;
- a 12-state primality test, in [../Core12/](../Core12/). It is a variant of the primality kernel of
  `goldbach_19` by Teruhashisama
  ([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47)), which
  builds on the Goldbach machines before it: the anonymous 2016 machine, Andrew Yao and Yijun Leng's
  `goldbach_25` (2024), and `goldbach_21` of Maxence Faldor and Moritz Firsching (2026). Twenty of its 21
  cells are cells of that kernel; the [README there](../Core12/README.md) says what is changed.

`oppermann_22` has the primality test of `goldbach_21` in 16 of its 22 states, and 6 states for the blocks.
Here the test has 12 states. It is entered at the right end of the number, where the walker comes back, and
its single exit already marks the next number. Outside the test there are 9 states: six in the roles of the
six of `oppermann_22` (there `A1`, `B`, `C`, `C2`, `Z1`, `X`; here `A1`, `WB`, `WC`, `WC2`, `Z1`, `X`) and
three new ones: `V` tells the two outcomes of the test apart, `AP` runs right after a prime, and `S0` steps
over the flag cell after a composite. The same core and the same three states are in the 20-state Legendre
machine in [../Legendre/](../Legendre/).

## The machine

The table is in [opp21.txt](opp21.txt), one state per line: the state name, then the cell for reading 0,
then the cell for reading 1 (`1 L V` = write 1, move left, go to state `V`; `---` = undefined, the machine
halts). `K` is the start state. One cell is undefined: `X` reading 0. The Lean file holds a copy of these
rows (comment lines dropped, spacing normalised), and `tableText_eq` checks that the machine `oppermann21`
prints back as that copy; Lean does not read the table file itself.

In the usual one-line form (states renamed A to U in the order of the file, A is the start state):

```
1LM1RB_0LB0LL_0RD1LI_1RD0RE_1RF1RE_0LJ0LG_1LH1LG_1RC0LH_0RC0LI_1LA1LJ_0LI0LK_1LA1LK_0RN1RO_0RQ1RN_0RP1RO_0RQ1RQ_1LR1RQ_0LU1LS_0RS0LT_0LB1LT_---1RN
```

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy is [../Core12/Machines.lean](../Core12/Machines.lean)
(the same file as in the other folders of this repository).

`Nat.Prime` is Mathlib's. `OppermannConjecture` is copied word for word from `Cryptids/Propositions.lean` of
the same repository:

```lean
def OppermannConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ p : ℕ, p.Prime ∧ n ^ 2 - n < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n ^ 2 + n)
```

## How the machine works

Everything is unary. The tape is `M 0 f W`: a block `M` of m ones, the number under test; a separator; a
flag cell `f`, set when the current block of numbers has shown a prime; and a walker area `W` of ones with
one hole.

The numbers are cut into blocks at the quarter-squares q(j) = ⌊j²/4⌋: block j is the numbers q(j), …,
q(j + 1) − 1. Block 2n is n², …, n² + n − 1 and block 2n + 1 is n² + n, …, (n + 1)² − 1. The first number
of each block is n² or n(n + 1), not a prime for n ≥ 2, so Oppermann's conjecture says that every block from
block 4 on has a prime. At the start of block j the flag is clear and `W` is solid with j − 1 cells (its
hole is the blank past its right end).

- **Test** (12 states, the core): entered by `D` on the last 1 of `M`. It ends with `K` reading a 0: on the
  cell left of `M` if m is prime, with `M` unchanged; inside `M` if m is composite.
- **Next number** (`K` reading 0, and `V`): `K` writes a 1 on that cell, so the block is m + 1 in both
  cases. `V` reads the cell on the left: a blank means prime, a 1 means composite.
- **Walker** (`WB`, `WC`, `WC2`, `Z1`): `WB` runs right to the hole and fills it, `WC` steps one cell left,
  `WC2` opens a hole on the next cell left, `Z1` runs back, and `D` is on the last 1 of `M` again. The hole
  moves two cells per tested number.
- **Prime** (`AP`): `AP` runs right over `M` and the separator. With the flag clear, `WB` sets the flag,
  `WC` reads the separator, `X` reads the last 1 of `M`, and `AP` steps over the separator again. Then the
  walker moves the hole. Unlike the Legendre machine, this one tests no number twice.
- **Composite** (`A1`, `S0`): `A1` runs right over `M`, `S0` steps over the flag cell, then the walker
  moves the hole (with the flag clear, `Z1` stops on the flag cell and `D`, reading 0, steps over the
  separator).
- **The hole at the left end, flag set:** from cell 1 the new hole is the flag cell itself; from cell 0,
  `WC` reads the set flag, `WC2` reads the separator, steps right and clears the flag. In both cases the
  flag is clear and `W` is solid again, now with j cells: the start of block j + 1.
- **The hole at the left end, flag clear:** from cell 1, `WC2` reads the clear flag, steps right and opens
  the hole at cell 0, so the hole moves one cell only; from cell 0, `WC` reads the clear flag, `X` reads
  the separator, and the machine halts.
- **Start**: from the blank tape the machine reaches, after 31 steps, the test of 2 with a clear flag and
  `W` = 11, the start of block 3 (the numbers 2 and 3). The cell `E` reading 0 is used only there.

Block j has ⌊(j + 1)/2⌋ numbers and the hole has j − 1 cells to cross, two per number. With a prime in the
block the flag is set by the time the hole arrives at the left end. Without a prime: if j is odd, the hole
is at cell 0 at the last number of the block, a composite, and the machine halts; if j is even, the hole is
at cell 1 at the last number, moves to cell 0, and the machine halts one test later, at the first number of
the next block, which is not a prime. So the machine halts exactly when some block from block 3 on has no
prime, and blocks 3 to 6 (the numbers 2 to 11) have the primes 2, 5, 7 and 11.

## The proof

- [../Core12/Core.lean](../Core12/Core.lean) (about 700 lines): the primality test, proved once for every
  machine that contains its 21 cells (`Core.test_prime`, `Core.test_composite`).
- [Oppermann21.lean](Oppermann21.lean) (about 1110 lines):
  - the machine and one step lemma per cell, generated from the table file (the generator script is not in
    this repository); `core : Core oppermann21`, each cell by `rfl`;
  - `start_31`, `start_ev`: the blank tape reaches the test of 2, by computation;
  - `prime_exit`, `comp_exit`, `walkW2`, the lemmas on `wf1` (the walker entered with the flag set) and
    `comp_f0_ge2`, `comp_f0_one`, `comp_f0_zero`: the states outside the test;
  - `ev_comp_f0_ge2`, `ev_comp_f0_one`, `ev_comp_f0_zero`, `ev_f1_wf1`, `ev_p0_wf1`, `wf1_ev_ge2`,
    `wf1_ev_one`, `wf1_ev_zero`: from one test to the next, or to the halt;
  - `walk0`, `finish_wf1`, `block_adv`, `block_halt`: one block; the quarter-squares `qs`;
    `halts_iff_no_prime`, `halts_oppermann21_iff` and the two final theorems.

  The outer logic, the events and the block part are adapted from the proof of `oppermann_22`: for the
  outer logic and the events the layout, the lemma names, the statements and parts of the docstrings are
  taken over and the proofs are new; the block part is a port. The file header lists the changes.

There is no `sorry`. The two final theorems use only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `start_31` uses none; `tableText_eq` uses only `propext`. The end of the file checks these
lists with `#guard_msgs`, so the build fails if they change.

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
Parts are adapted from Apache 2.0 sources of the same repository (Copyright 2026 Google LLC): in
`Oppermann21.lean` the outer logic and the events (layout, lemma names, statements and parts of the
docstrings; their proofs are new), the sections "Blocks", "Quarter-squares" and "Start and main theorem"
and the final statements, from
`Cryptids/Oppermann22.lean` and `Cryptids/Semantics/Oppermann22.lean`, and `OppermannConjecture`, from
`Cryptids/Propositions.lean`; in `Core12/Core.lean` the tape and step helpers, from
`Cryptids/ErdosTernary15.lean`. These parts stay under Apache 2.0; the file headers list them and the
changes.

Claude (Anthropic) was used as assistant.
