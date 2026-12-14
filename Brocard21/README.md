# A 21-state Turing machine for Brocard's problem

This folder has a 21-state, 2-symbol Turing machine that halts on the blank tape if and only if there are
natural numbers n > 7 and m with n! + 1 = m².

**The statement is proved in Lean.** The proof is not in this folder: it is in
[pull request 110](https://github.com/google-deepmind/cryptids/pull/110) to google-deepmind/cryptids, where
the machine is called `brocard_21` (see "Lean proof" below). This folder has the machine and the simulation
tests ([check.py](check.py)), which were written before the proof.

Brocard's problem asks whether n! + 1 is a square for any n other than 4, 5 and 7 (Brocard 1876,
Ramanujan 1913). So deciding whether this machine halts would settle Brocard's problem.

## Earlier machines

Machines for the same statement in
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids), all with Lean proofs:

- `brocard_27` (27 states, pull request 33, by the author of this repository; it replaced his `brocard_28`
  of pull request 27);
- `brocard_26` (26 states, pull request 67, Raidh Shaaz Waleed, with AI assistance in Antigravity);
- `brocard_23` (23 states, pull request 69; its README says the machine and its proofs were obtained by
  Alex Gu with an internal agent harness using Claude Opus 5.5);
- `brocard_22` (22 states, pull request 100; its README says the machine and its proofs were obtained by
  Alex Gu with an internal agent harness using GPT-6.2-Astra). When this was written, it was the smallest
  machine for this statement in that repository.

The README of `brocard_23` lists the machines before those: Charlie Reams's 61-state machine, the 51-state
machine of Joseph Jabbour and Ralph Razzouk, and the 43-state table of Tandi, Gonzalez-Hendrix and Brown.

## What is taken from `brocard_22`

This machine is `brocard_22` with two states removed, one state added and five cells changed. 34 of its 41
defined cells, and the halting cell, are cells of `brocard_22`:

- all 13 states of the multiplication (`Bp T Cs Q P1 P2 LA R1 R2 R3 A L2 L3`), unchanged;
- `E3`, `E4`, and the cells for reading 1 of `E5`, `Ea`, `Eb`, `Ec`, `Ed`.

The state names are those of the `brocard_23` README; `LA` is our name for the look-ahead state that
`brocard_22` adds. In the state numbers of `brocard_22`: `Eb` 0, `Ec` 1, `Ed` 2, `Ea` 3, `E3` 5, `E4` 6,
`E5` 7, `Bp` 8, `T` 9, `Cs` 10, `Q` 11, `P1` 12, `P2` 13, `R1` 14, `R2` 15, `R3` 16, `A` 17, `L2` 18, `L3` 19,
`LA` 20. Its states 4 (`E2`) and 21 (`Z1`, used only in its start-up) are not in this machine.

The method is that of the earlier machines. From `brocard_27`: n! + 1 is a square exactly when n!/8 is a
triangular number (for n ≥ 4), a unary block is multiplied by the next factor in each round, and a count
modulo 4 separates n = 4, 5, 7 from n ≥ 8. From `brocard_23`: a two-block counter that is pushed once per
copied cell shows whether the block is triangular, and the count modulo 4 is made on the template before
the test. From `brocard_22`: the look-ahead state that lets two walks share their states.

New in this machine:

- `brocard_22` walks to the counter in two parts: the four states `Ea Eb Ec Ed` cross the template and
  count it modulo 4, then the state `E2` crosses the copies. Here the same four states cross both blocks
  (`Ea` reading 0 fills the gap between them and goes on in `Ed`), and `Ed` reading 0 steps into the
  counter. This saves `E2`. It works because, from the round end N = 8 on, the template and the copies are
  both multiples of 4.
- A new start-up: the start state is `Ec`, with one new state `Z` and the cells for reading 0 of `E5`, `Eb`
  and `Ec`. These cells, and `E4` reading 1, are not read in a round whose two blocks are multiples of 4
  (`check.py` lists the cells that its single rounds never read).

The five changed cells and the state `Z` were found by a computer search over all ways to fill them. The
search code is not in this repository.

## The machine

The table is in [brocard21.txt](brocard21.txt), one state per line: the state name, then the cell for
reading 0, then the cell for reading 1 (`1 L Z` = write 1, move left, go to state `Z`; `---` = undefined,
the machine halts). `Ec`, the first line, is the start state. One cell is undefined: `E3` reading 0.

In the one-line format of bbchallenge.org (states `A` to `U` in the order of the file):

```
1LU1RS_---1LT_0RU0LD_0LO0RE_0RF1RE_1RG1RF_0RH0RH_0RI1RH_1RJ1RI_0LK1LC_0LL1LK_0LM1LL_0LN1LM_1LD1LN_1RP1LO_0RQ0RH_1RS1RR_0RP1RA_0RB1RQ_0LC1RT_1RL1LB
```

## How the machine works

A round end is the machine in state `L3` on a 0, with this tape and nothing else on it:

```
1^N  0  1^T  0  1^C  0  1^u  0  1^v
```

The head is on the 0 after the first block. `T` is the template, `C` the copies. The last two blocks are
the counter (u ≥ 0, v ≥ 1); it stands for the number (u + v)(u + v + 1)/2 − u, which is triangular exactly
when u = 0.

By design, a round that starts with T and C both multiples of 4 runs like this:

- **Test** (`Ea Eb Ec Ed`, `E3`): the four states cross `T`, one state per cell. `Ea` meets the 0 after `T`,
  writes 1 and goes on over `C`. `Ed` meets the 0 after `C` and steps onto the first cell of the counter in
  `E3`. If that cell is 0 (u = 0), the machine halts.
- **Merge** (`E3`, `E4`, `E5`): otherwise the machine steps back and erases the last cell of the merged
  block. The new template is T' = T + C.
- **Multiply** (the 13 states of `brocard_22`): the template is copied N + 1 times, so C' = (N + 1)·T', and
  N grows by one. Each copied cell pushes the counter by one, so the count grows by C'.

**Start-up.** From the blank tape the machine reaches the round end (N, T, C) = (5, 18, 72) with count 90
after 9,249 steps. Before that, the machine is in state `L3` on a 0 seven times with other tapes. In the
next three rounds T is not a multiple of 4 (18, 90, 630); the simulation shows that the machine does not
halt in these rounds and that they follow the same arithmetic: (6, 90, 540) with count 630, (7, 630, 4410)
with count 5040, and (8, 5040, 40320) with count 45360, after 1,870,158,929 steps. The count 630 = 7!/8 is
triangular (7! + 1 = 71², so u = 0 at the round end N = 6), and the machine does not halt on it.

**From N = 8 on.** At the round end N = 8, T = 8!/8, C = 8·T and the count is 9!/8. If every later round
runs as described, every later round end has T = N!/8, C = N·T and count (N + 1)!/8, and T and C stay
multiples of 4. The round that starts there halts exactly when (N + 1)!/8 is triangular, that is, when
(N + 1)! + 1 is a square. So the machine tests n = 9, 10, 11, … in turn. 8! + 1 = 40321 is not a square
(200² = 40000, 201² = 40401), which gives the statement for n > 7.

## Lean proof

The proof is in [pull request 110](https://github.com/google-deepmind/cryptids/pull/110) to
google-deepmind/cryptids (open when this was written), in the files
[Cryptids/Brocard21.lean](https://github.com/veljjanoski/cryptids/blob/brocard21/Cryptids/Brocard21.lean) and
[Cryptids/Semantics/Brocard21.lean](https://github.com/veljjanoski/cryptids/blob/brocard21/Cryptids/Semantics/Brocard21.lean).
Its table `artifacts/brocard_21/machine.txt` is the table of this folder with numbers for the state names,
in the same order. The main theorems, with `candidate` = this machine and `reference` = `brocard_22`:

```lean
theorem Brocard21.candidate_equivalent : Halts candidate ↔ Halts reference

theorem Brocard21.Semantics.halts_candidate_iff_exists_square :
    Halts candidate ↔ ∃ n : ℕ, 7 < n ∧ IsSquare (n.factorial + 1)
```

Both use only the axioms `propext` and `Quot.sound`. The proof shows that the blank tape reaches the tape
that `brocard_22` has at the end of its round 7, and that the machine halts exactly when n!/8 is triangular
for some n ≥ 8. `brocard_22` halts in the same case, and the statement about squares follows from its
theorem. The proof was built with that repository's library (Lean `v4.35.0-rc4`) and checked with its
comparator and its verifier.

## Tests

```
python check.py
```

Plain Python 3, no packages, about a minute. The script has its own simulator and reads `brocard21.txt`
from its own folder. It checks:

1. **Blank tape.** The machine reaches the round end N = 8 with T = 8!/8, C = 8·8!/8 and count 9!/8 after
   1,870,158,929 steps, and the next round end is the one the rule gives: (N, T, C) = (9, 45360, 408240)
   with count 453600 = 10!/8, after 187,609,743,185 steps. No halt. The whole tape is compared each time.
   The script jumps over runs of ones; up to N = 7 it repeats the run one step at a time and compares
   every event.
2. **Single rounds**, started from a tape that the script writes itself:
   - N = 1 to 12, 20 and 33, every T and C that is a multiple of 4 up to 48, three counter values each:
     6,048 rounds. The 630 rounds with u = 0 halt; the others end with N + 1, T + C, (N + 1)(T + C) and the
     right count. Six cells are never read in these rounds: `Ec`, `E5` and `Eb` reading 0, `E4` reading 1,
     and both cells of `Z`.
   - T and C of the real round ends N = 8, 9 and 10, with a counter that has u = 0: the machine halts.
3. **Arithmetic.** n! + 1 is a square for n = 4, 5, 7 and for no other n ≤ 8; the values that the round
   rule gives from N = 8 up to N = 60.

`python check.py 10` also runs the round from N = 9 to N = 10 from the blank tape (about 2·10¹³ steps).

Two more tests were run with tools that are not in this repository:

- the blank-tape run up to N = 9 with a second, compiled simulator that makes every step: the same round
  ends at the same step numbers;
- 300 single rounds with random N ≤ 60 and random T and C (multiples of 4 up to 480) and random counters:
  all as the rule says, 85 of them halts.

Not tested: rounds after the last one simulated. The single rounds are small (T and C up to 480), and only
the rounds from the blank tape have the real sizes. The Lean proof covers every round.

## Licence

MIT ([LICENSE](../LICENSE)).

Claude (Anthropic) was used as assistant.
