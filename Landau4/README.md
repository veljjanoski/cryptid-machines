# A 20-state beeping Turing machine for Landau's fourth problem, proved in Lean

This folder has a Lean 4 proof about a 20-state, 2-symbol Turing machine that never halts and has one
designated *beep instruction*: state `WBP` reading 0. It runs from the blank tape. The machine beeps
finitely often (it *quasihalts*) if and only if there are only finitely many primes of the form n² + 1:

```lean
theorem beeps_finite_iff_not_landau :
    ¬ ConjectureMachines.Halts landau4 ∧ ({k : ℕ | BeepAt k}.Finite ↔ ¬ LandauFourth)
```

The full name is `ConjectureMachines.Landau4.beeps_finite_iff_not_landau`. Landau's fourth problem asks
whether there are infinitely many primes n² + 1. It is open, so deciding whether this one machine
quasihalts would settle it.

```lean
def LandauFourth : Prop := {p : ℕ | p.Prime ∧ ∃ n : ℕ, p = n ^ 2 + 1}.Infinite
def BeepAt (k : ℕ) : Prop := BeepFrom init k   -- after k steps from the blank tape, the machine is
                                               -- in state WBP reading 0
```

## Earlier machines

I found no earlier machine for this statement. I checked google-deepmind/cryptids, calr3/tinycryptids,
ralphrazzouk/busybeaver, calr3/open-math-agents, a GitHub code search, and the Cryptids and Beeping Busy
Beaver pages of the [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Cryptids), all on 2026-12-20. One
hint is open: `tools/bbi.py` in calr3/tinycryptids names a file `landau4/landau4_2sym.tm` that is not in
the public repository.

The machine uses the interval logic of `legendre_20` ([../Legendre/](../Legendre/)), which comes from
`legendre_21` in google-deepmind/cryptids, and the 12-state primality test in [../Core12/](../Core12/), with
small changes in the outer states. The test is a variant of the primality kernel of `goldbach_19` by
Teruhashisama ([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47));
see [../Core12/README.md](../Core12/README.md).

## The machine

The table is in [landau4.txt](landau4.txt), one state per line: the state name, then the cell for reading 0,
then the cell for reading 1 (`1 L K` = write 1, move left, go to state `K`; `---` = undefined, the machine
halts). `D` is the start state. One cell is undefined: `X` reading 0; it is never reached. The Lean file
holds a copy of these rows (comment lines dropped), and `tableText_eq` checks that the machine `landau4`
prints back as that copy; Lean does not read the table file itself.

In the usual one-line form (states renamed A to T in the order of the file, A is the start state):

```
0LL0LL_1LJ1LB_0RD1LI_1RD0RE_1RF1RE_0LB0LG_1LH1LG_1RC0LH_0RC0LI_1LM1RA_0LI0LK_1RJ1LK_0RN1RO_0RQ1RN_0RP1RO_1LR1RP_1LR1RP_1LT0LS_0LA1LS_---0RP
```

## What the statement means

`Halts`, `Machine`, `step`, `init` and `Machine.ofRows` are the ones of
[../Core12/Machines.lean](../Core12/Machines.lean) (copied from google-deepmind/cryptids), as in the other
folders. The beep convention is the one of the bbchallenge wiki's Beeping Busy Beaver page: the beep is an
instruction, a pair (state, scanned symbol). `BeepAt k` says that the configuration after `k` steps is in
state `WBP` reading 0, so that the `(k+1)`-th step executes the beep instruction. The theorem says the
machine does not halt, and the set of such `k` is finite exactly when the set of primes n² + 1 is finite.

## How the machine works

Everything is unary. The tape is `M 0 f W`: a block `M` of m ones, the number under test; a separator; a
flag cell `f`; and a walker area `W` of ones with one hole. Interval n is the numbers n² + 1, …, (n + 1)².
At its start the flag is clear and `W` is solid with 2n cells.

- **Test:** the 12-state core of [../Core12/](../Core12/), as in `legendre_20`. `V` tells prime from
  composite.
- **First test of an interval** (flag clear), the number n² + 1: whatever the verdict, the walker area gets
  one more cell, the flag is set, and the same number is tested again. After a composite verdict this goes
  `A1`, `WB`, `WC`, `X`. After a prime verdict it goes `AP`, `WBP`, and the instruction `(WBP, 0)` is the beep.
  `WBP` has exactly the same cells as `WB`; only its role differs: `(WBP, 0)` is the beep instruction.
- **Later tests** (flag set): the hole moves one cell left per test. When it reaches the left end, the flag is
  cleared and the next interval starts.
- **Start:** from the blank tape the machine reaches, after 25 steps, the test of 2 with a clear flag and
  `W` = 11, the start of interval 1. The cells `D` reading 0 and `E` reading 0 are used only there.

So the beep happens only at the first test of an interval, and only if n² + 1 is prime. The machine never
halts, because the only undefined cell is never reached. The first beeps, by direct evaluation, are after 41
steps (the number 2), 318 steps (5) and 12014 steps (17), that is, steps 42, 319 and 12015 counting from 1;
the number 10 gives none.

## The proof

- [../Core12/Core.lean](../Core12/Core.lean): the primality test, proved once for every machine that contains
  its 21 cells.
- [Landau4.lean](Landau4.lean) (about 860 lines):
  - the machines `landau4` and `landau4z`, one step lemma per cell of `landau4z` (generated from the table
    file; the generator script is not in this repository), `core : Core landau4z`;
  - `landau4z`, the same machine with the cell `(WBP, 0)` removed. Any run of it is a run of `landau4` with
    no beep (`lift_nSteps`), so beeps need no step counting;
  - `start_25`: the blank tape reaches the start of interval 1, by computation;
  - `prime_exit`, `comp_exit`, `walkW` and the path lemmas after them: the states outside the test;
  - `ev_comp_f0`, `ev_prime_f0`, `ev_f1_succ`, `ev_f1_zero`: from one test to the next;
  - `seg_exists`: one interval, with no beep if n² + 1 is composite and a beep inside it if it is prime;
  - `cover`, `beep_prime`, `prime_beep`, `beeps_finite_iff`, `primes_finite_iff` and the final theorem.

The outer logic follows the proof of `legendre_20`; the proofs are new. There is no `sorry`. The final
theorem uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`); `start_25` uses none.
The end of the file checks these lists with `#guard_msgs`, so the build fails if they change, and it
evaluates the machine in the kernel to check the three beeps above:
`beepList 13000 init 0 = [41, 318, 12014]`.

## Building

See the build instructions in the [README of this repository](../README.md); the library is `Landau4`.

## Licence

MIT ([LICENSE](../LICENSE)). Parts of `Landau4.lean` are adapted from `Legendre/Legendre20.lean` of this
repository, which in turn adapts Apache 2.0 sources (Copyright 2026 Google LLC) of
google-deepmind/cryptids; those parts stay under Apache 2.0 (text in [LICENSE-APACHE](../LICENSE-APACHE)).
The header of `Landau4.lean` lists them, and that of `Legendre/Legendre20.lean` gives the sources.

Claude (Anthropic) was used as assistant.
