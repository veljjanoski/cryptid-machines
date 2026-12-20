# A 512-state Turing machine for x³ + y³ + z³ = 114, proved in Lean

This folder has a Lean 4 proof that a 512-state, 2-symbol Turing machine halts on the blank tape if and only
if the equation x³ + y³ + z³ = 114 has a solution in integers:

```lean
theorem halts_iff : ConjectureMachines.Halts M ↔ ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = 114
```

The full name is `Cubes114.halts_iff` (in [Main.lean](Main.lean)). It depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. No solution of x³ + y³ + z³ = 114 is known, so nobody knows whether this machine halts.

The table is [cubes114.tm](cubes114.tm). It has 512 states plus one halt state with no transitions. The `.tm` file uses the builder's state names (start `M497`, halt `HIT_835`). The Lean copy
[Machine.lean](Machine.lean) (`Cubes114.M`) numbers the states 0–512 in a different order: state 0 is the start
state and state 512 is the halt state.

## What the machine does

The statement is first reduced to natural numbers ([Reduction.lean](Reduction.lean)): an integer solution
exists if and only if there are p, q, s ≥ 0 with p³ + q³ = s³ + 114 or s³ = p³ + q³ + 114. (Cubes are 0, 1 or
8 mod 9 and 114 ≡ 6, so a solution with all three numbers non-negative would need x ≡ y ≡ z ≡ 2 mod 3; as
5³ = 125 > 114 that forces x = y = z = 2, and 24 ≠ 114. Lean checks this case directly: each number is at most 4. The other sign patterns give the two
equations above.)

The machine then goes through the pairs (p, q) with q ≤ p in the order (0,0), (1,0), (1,1), (2,0), … For each
pair it forms P = p³ + q³ with a running difference (so no multiplication), and for P − 114 and P + 114 it
looks for a cube s³ equal to them by subtracting 1, 7, 19, 37, … It halts at the first hit.

The tape is a row of twelve registers (a value v is v + 2 ones, one 0 between registers), and every group of
states is a small register-machine instruction (add, subtract, move, test for zero, halve). The table was
built by a generator and the number of states was then cut by merging states whose transitions do not
conflict.

## The proof

The proof does not follow the table state by state. It is in four layers:

1. `Tape*.lean`: the tape-level lemmas for the hops, increments, decrements, zero tests and transfers that
   the gadgets are made of.
2. `Reg.lean`, `Site.lean`, `Sites.lean`, `RM.lean`: the register machine. `Sites.lean` lists the 163
   instruction entry points. `sites_ok` checks, by `decide +kernel` against the real table, that each entry
   point does what its description says. `rreach_sim` then turns every register-machine step into steps of
   the Turing machine.
3. `Eval.lean`, `MacroAdd.lean`, `MacroMore.lean`, `Main1.lean`, `Main2.lean`: the loops (add, subtract,
   halve, move, clear, the cube loop), one pair (p, q), and the step to the next pair or the next row.
   `MacroAdd.lean` and `MacroMore.lean` are generated (see below).
4. `Seed.lean`, `Start.lean`, `Enum.lean`, `Final.lean`, `Final2.lean`, `Main.lean`: the 37 steps from the
   blank tape to the first instruction (kernel-checked), the loader that writes 114 (158 register steps),
   the enumeration of the pairs, and the two directions. `Reduction.lean` is pure mathematics (integer
   solutions ↔ the natural-number pattern). If a solution exists, the machine reaches the halt
   state at the first pair that has one (`halts_of_sol`). If there is none, it never halts: every pair
   leads to the next one through at least one real step (`first_step`, `not_halts_of_no_sol`).

[Machines.lean](Machines.lean) is the copy of the definitions of
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (Apache 2.0, see `LICENSE-APACHE` in
the repository root) that the other folders use; it is the same file as in the other folders.

## Generated files

`Machine.lean`, `Sites.lean`, `MacroAdd.lean` and `MacroMore.lean` were written by Python scripts from the
table (rows, instruction entry points, and loop lemmas whose step counts come from a Python model of the
register machine). Lean checks every number in them again, so the scripts are not part of the proof, and
they are not in this folder.

## Tests

The table was also run against an independent Python reference (the same sequence of pairs, the same cubes,
the same decisions) and against controls: with 114 replaced by k = 6, 7, 10, 19, 20 and 34 the machine halts
at the right pair, and for k ≡ 4 or 5 mod 9 (no solutions) it did not halt within the step limit tested. These
tests are not part of the proof, and the scripts are not published.

## Building

See the root README. The library is `Cubes114` (`import Cubes114`). `Main1.lean` and `Reduction.lean` import `Mathlib.Tactic`.

## Credits

The machine and the proof were made with Claude (Anthropic) as assistant. The definitions in `Machines.lean`
are from Google DeepMind's cryptids repository.
