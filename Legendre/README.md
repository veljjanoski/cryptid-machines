# A 20-state Turing machine for Legendre's conjecture, proved in Lean

This folder has a Lean 4 proof that a 20-state, 2-symbol Turing machine halts on the blank tape if and
only if Legendre's conjecture is false:

```lean
theorem halts_legendre20_iff_exists_gap :
    ConjectureMachines.Halts legendre20 ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∀ p : ℕ, p.Prime → ¬ (n ^ 2 < p ∧ p < (n + 1) ^ 2)

theorem halts_legendre20_iff_not_legendre :
    ConjectureMachines.Halts legendre20 ↔ ¬ LegendreConjecture
```

The full names are `ConjectureMachines.Legendre20.halts_legendre20_iff_exists_gap` and
`ConjectureMachines.Legendre20.halts_legendre20_iff_not_legendre`. Legendre's conjecture says that for every
n ≥ 1 there is a prime strictly between n² and (n + 1)². It is open, so deciding whether this one machine
halts would settle it.

## Earlier machines

- `legendre_21`, 21 states, by Daniel Veljjanoski, the author of this machine, in
  [google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Legendre21.lean`,
  November 2026), with a Lean proof of the same two statements. The
  [bbchallenge wiki, Cryptids page](https://wiki.bbchallenge.org/wiki/Cryptids) listed it as the record
  before this machine.
- Joseph Jabbour and Ralph Razzouk, 26 states
  ([ralphrazzouk/busybeaver](https://github.com/ralphrazzouk/busybeaver/tree/master/problems/legendre),
  September 2026), with a Lean proof.
- Charlie Reams, 44 states ([calr3/tinycryptids](https://github.com/calr3/tinycryptids/tree/main/legendre),
  November 2026), with a Lean proof; it also uses an interval register with a hole and a flag.

This machine uses:

- the interval logic of `legendre_21`: a walker area with a hole, a flag, and a second test of the first
  prime of each interval;
- a 12-state primality test, in [../Core12/](../Core12/). It is a variant of the primality kernel of
  `goldbach_19` by Teruhashisama
  ([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47)), which
  builds on the Goldbach machines before it: the anonymous 2016 machine, Andrew Yao and Yijun Leng's
  `goldbach_25` (2024), and `goldbach_21` of Maxence Faldor and Moritz Firsching (2026). Twenty of its 21
  cells are cells of that kernel; the [README there](../Core12/README.md) says what is changed.

`legendre_21` has the primality test of `goldbach_21` in 16 of its 21 states, and 5 states for the
intervals. Here the test has 12 states. It is entered at the right end of the number, where the walker
comes back, and its single exit already marks the next number. Outside the test there are 8 states: five
in the roles of the five of `legendre_21` (there `A1`, `B`, `C`, `Z1`, `X`; here `A1`, `WB`, `WC`, `Z1`,
`X`) and three new ones: `V` tells the
two outcomes of the test apart, `AP` runs right after a prime, and `S0` steps over the flag cell after a
composite.

## The machine

The table is in [leg20.txt](leg20.txt), one state per line: the state name, then the cell for reading 0,
then the cell for reading 1 (`1 L K` = write 1, move left, go to state `K`; `---` = undefined, the machine
halts). `A` is the start state. One cell is undefined: `X` reading 0. The Lean file holds a copy of these
rows (comment lines dropped, spacing normalised), and `tableText_eq` checks that the machine `legendre20`
prints back as that copy; Lean does not read the table file itself.

In the usual one-line form (states renamed A to T in the order of the file, A is the start state):

```
1LJ1LA_0LB0LL_0RD1LI_1RD0RE_1RF1RE_0LA0LG_1LH1LG_1RC0LH_0RC0LI_1LM1RB_0LI0LK_1LA1LK_0RN1RO_0RQ1RN_0RP1RO_0RQ1RQ_1LR1RQ_1LT0LS_0LB1LS_---0RQ
```

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`Cryptids/Machines.lean` at commit
`a63a9e0`), so `Halts` means the same as in the statements there: the machine, started in state 0 on the
all-zero tape, reaches an undefined transition. The copy is [../Core12/Machines.lean](../Core12/Machines.lean)
(the same file as in the other folders of this repository).

`Nat.Prime` is Mathlib's. `LegendreConjecture` is copied word for word from `Cryptids/Propositions.lean` of
the same repository:

```lean
def LegendreConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2
```

## How the machine works

Everything is unary. The tape is `M 0 f W`: a block `M` of m ones, the number under test; a separator; a
flag cell `f`, set when the current interval has shown a prime; and a walker area `W` of ones with one hole.
Interval n is the numbers n², …, n² + 2n. At its start the flag is clear and `W` is solid with 2n cells
(its hole is the blank past its right end).

- **Test** (12 states, the core): entered by `D` on the last 1 of `M`. It ends with `K` reading a 0: on the
  cell left of `M` if m is prime, with `M` unchanged; inside `M` if m is composite.
- **Next number** (`K` reading 0, and `V`): `K` writes a 1 on that cell, so the block is m + 1 in both
  cases. `V` reads the cell on the left: a blank means prime, a 1 means composite.
- **Composite** (`A1`, `S0`, walker `WB WC Z1`): `A1` runs right over `M`, `S0` steps over the flag cell,
  `WB` runs to the hole and fills it, `WC` opens a hole one cell further left, `Z1` runs back, and `D` is on
  the last 1 of `M` again (with the flag clear, `Z1` stops on the flag cell and `D`, reading 0, steps over
  the separator). When the hole was at the left end of `W`: with the flag set, `WC` clears the flag, and
  `W` is solid again, now with 2n + 2 cells, the start of interval n + 1; with the flag clear, `WC` reads
  the clear flag, `X` reads the separator, and the machine halts.
- **Prime** (`AP`): `AP` runs right over `M` and the separator. With the flag set, the walker goes on as
  after a composite. With the flag clear (the first prime of the interval), `WB` sets the flag, and `WC` and
  `X` move the separator one cell left: `M` gives its last cell to `W`, so `M` is m again and the same prime
  is tested once more, now with the flag set.
- **Start**: from the blank tape the machine reaches, after 103 steps, the test of 4 with a clear flag and
  `W` = 1111, the start of interval 2. Interval 1 (the numbers 1, 2, 3) runs through these steps; the cell
  `E` reading 0 is used only there.

An interval has 2n + 1 numbers. With a prime it has 2n + 2 tests and `W` gets one more cell, so the hole
reaches the left end at the last number with the flag set. Without a prime the hole reaches the left end at
the last number, n² + 2n, with the flag clear, and that number is composite: the machine halts. So the
machine halts exactly when some interval from n = 2 on has no prime, and the interval of n = 1 has the
primes 2 and 3.

## The proof

- [../Core12/Core.lean](../Core12/Core.lean) (about 700 lines): the primality test, proved once for every
  machine that contains its 21 cells (`Core.test_prime`, `Core.test_composite`).
- [Legendre20.lean](Legendre20.lean) (about 900 lines):
  - the machine and one step lemma per cell, generated from the table file (the generator script is not in
    this repository); `core : Core legendre20`, each cell by `rfl`;
  - `start_103`, `start_ev`: the blank tape reaches the test of 4, by computation;
  - `prime_exit`, `comp_exit`, `walkW` and the six path lemmas after them: the states outside the test;
  - `ev_comp_f0_succ`, `ev_comp_f0_zero`, `ev_f1_succ`, `ev_f1_zero`, `ev_prime_f0`: from one test to the
    next, or to the halt;
  - `walk0`, `walk1`, `cycle_adv`, `cycle_halt`: one interval; `halts_iff_no_prime` and the two final
    theorems.

  The outer logic, the events and the interval part are adapted from the proof of `legendre_21`: for the
  outer logic and the events the layout, the lemma names, the statements and parts of the docstrings are
  taken over and the proofs are new; the interval part is a port. The file header lists the changes.

There is no `sorry`. The two final theorems use only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); `start_103` uses none; `tableText_eq` uses only `propext`. The end of the file checks these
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
`Legendre20.lean` the outer logic and the events (layout, lemma names, statements and parts of the
docstrings; their proofs are new), the sections "Intervals" and "Start and main theorem" and the final
statements, from
`Cryptids/Legendre21.lean` and
`Cryptids/Semantics/Legendre21.lean`, and `LegendreConjecture`, from `Cryptids/Propositions.lean`; in
`Core12/Core.lean` the tape and step helpers, from `Cryptids/ErdosTernary15.lean`. These parts stay under
Apache 2.0; the file headers list them and the changes.

Claude (Anthropic) was used as assistant.
