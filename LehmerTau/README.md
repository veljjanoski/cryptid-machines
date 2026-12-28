# A 133-state Turing machine for Lehmer's conjecture on Ramanujan's τ, proved in Lean

This folder has a Lean 4 proof that a 133-state, 2-symbol Turing machine halts on the blank tape if and
only if Lehmer's conjecture on Ramanujan's τ function is false:

```lean
noncomputable def tau (n : ℕ) : ℂ := (qExpansion 1 (discriminant : ℍ → ℂ)).coeff n

def LehmerConjecture : Prop := ∀ n, 1 ≤ n → tau n ≠ 0

theorem m133_halts_iff : ConjectureMachines.Halts m133 ↔ ¬ LehmerConjecture
```

The full name is `ConjectureMachines.LehmerTau.m133_halts_iff`. Ramanujan's τ(n) is the coefficient of qⁿ
in Δ = q ∏ (1 − qᵏ)²⁴ = q − 24q² + 252q³ − 1472q⁴ + …
[Lehmer's conjecture](https://en.wikipedia.org/wiki/Ramanujan_tau_function)
(1947) says that τ(n) is never 0. It is open, so deciding whether this one machine halts would settle it.

## Earlier machines

- Charlie Reams, 295 states
  ([calr3/tinycryptids](https://github.com/calr3/tinycryptids/tree/main/lehmertau), November 2026), with a
  Lean proof that the machine halts if and only if
  65 σ₁₁(n) + 691 σ₅(n) = 174132 Σ σ₅(i) σ₅(n − i) for some n. By a classical identity the difference of
  the two sides is 756 τ(n); that identity is not part of that Lean proof. The
  [bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids) listed it as the record
  before this machine.

No other machine for this statement was found in
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (open pull requests included),
[ralphrazzouk/busybeaver](https://github.com/ralphrazzouk/busybeaver) or
[GregoryMorse/NP-complete](https://github.com/GregoryMorse/NP-complete) (checked on 2026-12-27).

This machine has in common with Reams's machine:

- **the plan**: for each n, two unary piles are built from divisor sums, and the machine halts exactly if
  they stand in a fixed relation; if not, both are erased and n + 1 is next;
- **the odometer**: every product is counted by one routine. The factors are blocks that are counted
  through like the digits of a mixed-radix counter, and each count adds one cell to a pile at the far end
  of the tape. Constant factors are digits of constant size;
- **the loops**: for each i from 1 to n − 1 two frames, one for i and one for n − i; for each divisor d
  of i all divisors e of n − i, with one run of the odometer per pair (d, e); the term with the divisors of
  n alone is counted separately. The divisors come from a block with a hole that stops at each of them;
- **the step from a readable table to the final one** by merging states whose cells do not clash. This is
  the method of `tools/minimize.py` in calr3/tinycryptids; the merge here was found with a script of its
  own.

What is different: the formula (below: only σ = σ₁, powers of n and small constants, where Reams's has fifth and
eleventh powers of the divisors); no copies are made (Reams's machine copies a divisor five or eleven times
for a power and erases the copies; here a power of n is a row of digits that stand on the tape all the
time, and the divisor is read where the hole of its block stands); the divisor lists come from the
12-state primality test of this repository; the tape is used in two readings (see "The boundary term");
and the statement is about τ itself, with the identity proved in Lean. The table was designed for this
layout and is not derived from Reams's table, and no Lean code of that machine is used.

This machine uses the 12-state primality test in [../Core12/](../Core12/), here as a search for the
divisors of a block, one after the other. It is a variant of the primality kernel of `goldbach_19` by
Teruhashisama
([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47)); the
[README there](../Core12/README.md) says what is changed and names the Goldbach machines before it.

## The formula

Write σ(n) for the sum of the divisors of n, and for i, j ≥ 1

    U₀(n) = Σ_{i + j = n} σ(i) σ(j),        U₂(n) = Σ_{i + j = n} i² σ(i) j² σ(j).

Then, for every n ≥ 1,

    τ(n) = n⁴ (36 U₀(n) + (4n − 3) σ(n)) − 840 U₂(n)

(`tau_eq` in [TauFormula.lean](TauFormula.lean)). This is the formula of D. Niebur (*A formula for
Ramanujan's τ-function*, Illinois J. Math. 19 (1975), 448–449),
τ(n) = n⁴ σ(n) − 24 Σ (35 i⁴ − 52 i³ n + 18 i² n²) σ(i) σ(n − i), with the sum Σ i j σ(i) σ(j) removed
by the identity 60 Σ i j σ(i) σ(j) = 12 n² U₀(n) + n² (n − 1) σ(n). Given this identity the two forms
agree by algebra (make the polynomial symmetric under i ↔ n − i). The identity is not proved in Lean
here; it was checked by computation for n ≤ 40. The proof here does not go through Niebur's formula: it
gets the formula above from Ramanujan's differential equations for E₂, E₄, E₆ and
Δ = (E₄³ − E₆²)/1728, which are in Mathlib.

So τ(n) = 0 exactly if 2 · 2520 U₂(n) = 6 (4n − 3) n⁴ σ(n) + 216 n⁴ U₀(n). The machine builds

    pile 1 = 1 + 2520 U₂(n),        pile 2 = 1 + 6 (4n − 3) n⁴ σ(n) + 216 n⁴ U₀(n)

and halts exactly if pile 2 − 1 = 2 (pile 1 − 1). The difference of the two sides is 6 τ(n).

## The machine

The tables are in this folder:

- [lehmertau133.txt](lehmertau133.txt): the 133-state machine, one state per line: the state name, then
  the cell for reading 0, then the cell for reading 1 (`1 L g` = write 1, move left, go to state `g`). The
  first row is the start state. `HALT` (`x6` reading 0) is the only undefined cell: the machine halts if it
  reads it. In a name with `=` signs, every part that is a state of the 128-state table is a state that
  this state stands for (two or more: they are merged into one state); a first part `Z0`, `Z1`, … is only
  the name of the state in the Lean table. 13 states stand for no state of the 128-state table; the run
  visits them only in the start-up.
- [lehmertau128.txt](lehmertau128.txt): the readable 128-state table. It has no start-up, so it is not a
  machine to run from the blank tape; its runs start at the start of a round. The proof is about this
  table, `m128`, and `m133` is its merge plus the start-up (see "The proof"). Its cells marked `-` are
  never read.

The same rows are in `Table.lean` (`m133`, `m128`); the Lean files do not read the table files. The two
files are written from the Lean tables by a script, and the 133-state table was compared cell by cell with
the table that was tested before the proof.

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy is [../Core12/Machines.lean](../Core12/Machines.lean)
(the same file as in the other folders of this repository). State 0 of `m133` is the first row of the
table file.

`tau` is defined in [TauFormula.lean](TauFormula.lean), as shown at the top: `discriminant` is Mathlib's
`ModularForm.discriminant`, the modular discriminant Δ as a function on the upper half plane, and
`qExpansion 1` is Mathlib's q-expansion for period 1, a power series in q = exp(2πiz). So `tau n` is a
complex number; `tau_eq` says that it is the integer given by the formula above. `tau 0 = 0`, which is why
the conjecture is stated for n ≥ 1.

## How the machine works

Everything is unary. In the round of n the tape is, from left to right,

```
wall  E'  X  F2  F1  digits  pile
```

- **Digits.** A digit is a block of ones with one hole (a 0). The cells left of the hole are the cells
  left to count, so a digit with a left part of r cells has radix r + 1. `E'` has radix 3 and `X` has
  radix 24. The right part of `X` has 4n − 4 cells.
- **Frames.** `F1` is the frame of m and `F2` the frame of j, with m + j = n. A frame of N is a block of
  N + 1 cells with a hole that has a cells on its left, where a + 1 divides N: this is how the primality
  test of [../Core12/](../Core12/) ends. When the hole is filled and the test is started again from that cell, it
  finds the next lower divisor. So the machine goes through all divisors of m, and for each of them
  through all divisors of j. A frame is a digit too: its radix is the divisor at which it stands.
- **The engine** (13 states, [Odometer.lean](Odometer.lean), [Cycle.lean](Cycle.lean)). One run counts
  through all digits as a mixed-radix counter. Each count is a trip to the far right, where the pile gets
  one cell. So a run adds the product of all radices to the pile, and it leaves all digits full again.

One round ([Round.lean](Round.lean)):

- **Pass P** ([PassP.lean](PassP.lean)). Right of the frames stand digits of radix 5 and 7 and two
  pairs, each two digits of radix j and m. With `E'` and `X` a run adds
  3 · 24 · 5 · 7 · d e (m j)² = 2520 d e (m j)² cells, for a divisor d of m and e of j. Over both lists
  this is 2520 (m j)² σ(m) σ(j), and over m = 1, …, n − 1 it is 2520 U₂(n): pile 1.
- **The boundary term** ([Boundary.lean](Boundary.lean)). After pass P the same cells are read in a second
  way: every hole is now a separator and every separator a hole. Then four blocks of n − 1 ones are digits
  of radix n, the right part of `X` is a digit of radix 4n − 3, two small digits have radix 3 and 2, the
  frame of n stands where `F1` was, and pile 1 is the right part of a digit that does not count. A run adds 6 (4n − 3) n⁴ d cells to a new
  pile, for a divisor d of n: in all 6 (4n − 3) n⁴ σ(n).
- **Pass N** ([PassN.lean](PassN.lean)). The frames are set up again and the lists of pass P are gone
  through once more, with the digits of the boundary reading. A run adds 216 n⁴ d e cells; in all
  216 n⁴ U₀(n) more cells for pile 2.
- **The comparison**: one cell of pile 1 against two cells of pile 2. The machine halts exactly if both
  piles end together. Otherwise both piles are erased, every block of n − 1 ones gets one more cell, `X`
  gets four more, and the round of n + 1 starts.

**Start.** From the blank tape the machine reaches the start of the round of n = 4 after 910 steps. The
rounds of n = 1, 2, 3 are not run: τ(1) = 1, τ(2) = −24, τ(3) = 252 (`exists_tau_eq_zero_iff`).

## The proof

- [../Core12/Core.lean](../Core12/Core.lean): the primality test, proved once for every machine that
  contains its 21 cells. `Core.rounds` is what is used here: the search for the next divisor from any
  cell.
- [QSeries.lean](QSeries.lean), [Ramanujan.lean](Ramanujan.lean), [TauFormula.lean](TauFormula.lean): the
  formula for τ. `QSeries`: functions on the upper half plane given by a q-series, closed under sums,
  products and the derivative D = q d/dq. `Ramanujan`: with T = 1 − E₂,
  144 Δ = 9 D⁴(T²) + 24 D⁵T − 18 D⁴T − 210 (D²T)², as an identity of polynomials in E₂, E₄, E₆.
  `TauFormula`: the coefficients of both sides (they are unique by a Mathlib theorem), `tau`, `tau_eq`, and
  `exists_tau_eq_zero_iff`.
- [Table.lean](Table.lean) (generated): `m128`, `m133`, the state map `fmap : Fin 128 → Fin 133`, one
  step lemma per cell of `m128`, and the check by `decide` that every defined cell of `m128` is a cell of
  `m133` with the same write and move and the mapped next state.
- [Sym.lean](Sym.lean): helpers for runs written out step by step. [GenEngine.lean](GenEngine.lean),
  [GenPass.lean](GenPass.lean) (generated): such runs for the pieces of the machine between two loops.
- [Odometer.lean](Odometer.lean), [Cycle.lean](Cycle.lean): the engine. [Frame.lean](Frame.lean): the
  list of the divisors of a frame.
- [Pass.lean](Pass.lean), [PassP.lean](PassP.lean), [Boundary.lean](Boundary.lean),
  [PassN.lean](PassN.lean): the two passes and the boundary term. [Round.lean](Round.lean): one round
  (`round_halt`, `round_next`).
- [Sums.lean](Sums.lean): the sums of the passes are U₂(n) and U₀(n), and
  (pile 2 − 1) − 2 (pile 1 − 1) = 6 τ(n) (`piles_tau`).
- [Seed.lean](Seed.lean): `m133` reaches the start of the round of n = 4 from the blank tape in 910 steps,
  by computation in the kernel.
- [Final.lean](Final.lean): `m128` halts from the round of n = 4 exactly if τ(n) = 0 for some n ≥ 4;
  `m133` runs the same way as `m128` under `fmap`, and the halting cell of `m128` is the halting cell of
  `m133`. [Main.lean](Main.lean): `m133_halts_iff`.

The proof is on the 128-state table and passes to `m133` through `fmap`. There is no `sorry`. The theorem
`m133_halts_iff` uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
`Main.lean` ends with `#print axioms m133_halts_iff` under `#guard_msgs`, so the build fails if the list
changes. About 4,500 lines are new (2,100 of them generated: `Table.lean`, `GenEngine.lean` and
`GenPass.lean`, by scripts that are not in this repository).

## Tests

[check.py](check.py) tests the 133-state table by simulation, with its own reader and simulators:

```
python check.py
python check.py long
```

A round is long: the round of n = 4 takes about 3.5 · 10¹² steps. So besides a plain simulator the script
has one that keeps the tape as runs of equal cells and crosses a run in one operation; the two are
compared with each other on this machine for 20 million steps.

- From the blank tape, 910 steps: the tape is exactly the start of the round of n = 4.
- 126 made-up comparisons, the end of a round with made-up piles: the machine halts exactly in the 14
  cases with pile 2 − 1 = 2 (pile 1 − 1), and otherwise the tape is the start of the next round.
- One whole round of n = 4 from a made-up start tape with smaller blocks (the same table then computes
  the same sums with smaller constants): pile 1 after pass P, pile 2 after the boundary term and after
  pass N, and the start tape of the round of n = 5.
- `long`: the true round of n = 4 from the blank tape: pile 1 = 544,321 and pile 2 = 1,079,809 cells, so
  (pile 2 − 1) − 2 (pile 1 − 1) = −8832 = 6 τ(4), with τ(4) = −1472 computed from the product; then the
  start tape of the round of n = 5 (about a minute).

These tests were written before the proof (in the work folder, with a compiled simulator; `check.py` is
their short form). No real round halts, so the halting branch is tested with made-up piles only. A search
for a smaller machine near this one (changes of one cell of the readable table, each followed by the exact
merge, then pairs of such changes; start-ups found by search; the scripts are not in this repository) gave
this table and then found nothing more.

## Building

Install [elan](https://github.com/leanprover/elan), then, in the root folder of the repository:

```
lake exe cache get
lake build
```

This uses Lean `v4.35.0-rc4` and Mathlib `1f414401` (pinned in `lake-manifest.json`). With the Mathlib cache
in place, the build takes several minutes (`GenPass.lean` is the longest file). Lake warns that the files
do not use Lean's module system, and the linter gives some warnings; they do not affect the proof.

## Licence

MIT ([LICENSE](../LICENSE)), except [../Core12/Machines.lean](../Core12/Machines.lean), which is copied from
google-deepmind/cryptids and stays under Apache 2.0 (Google LLC; text in [LICENSE-APACHE](../LICENSE-APACHE)).
In [../Core12/Core.lean](../Core12/Core.lean) the tape and step helpers are adapted from
`Cryptids/ErdosTernary15.lean` of the same repository (Apache 2.0, Copyright 2026 Google LLC) and stay under
Apache 2.0; the file header there says so.

Claude (Anthropic) was used as assistant.
