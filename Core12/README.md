# A 12-state primality test for 2-symbol Turing machines, proved in Lean

This folder is not a machine. It holds a unary primality test that takes 12 states of a 2-symbol Turing
machine, and a Lean 4 proof of what it does, stated for any machine that contains it.
[../Legendre/](../Legendre/), [../Oppermann/](../Oppermann/), [../HardyLittlewood2/](../HardyLittlewood2/),
[../Gilbreath/](../Gilbreath/), [../FeitThompson/](../FeitThompson/), [../LehmerTau/](../LehmerTau/) and
[../BrocardPrimes/](../BrocardPrimes/) use it.

## What it does

The block under test is m ≥ 2 ones, with two 0 cells on its left and a 0 on its right. The test is entered
in state `D` on the last 1 of the block. It tries the divisors m − 1, m − 2, … by repeated subtraction and
ends in state `K` reading a 0:

- **m prime:** on the cell left of the block, and the block is unchanged;
- **m composite:** inside the block, with a 1 on its left. The cell left of the block and the block then
  hold ones except for that 0, which is the (d − 1)-th cell of the block, d the largest divisor of m
  below m.

The lemmas hold whatever the rest of the tape holds, and leave it unchanged. What happens after `K` reads
the 0 is up to the machine: writing a 1 there gives a block of m + 1 ones in both cases.

```lean
theorem Core.test_prime (c : Core M) (b : ℕ) (hp : (b + 2).Prime) (Lc R : ListBlank (Fin 2)) :
    Run M (c.roundCfg 0 b 0 Lc R) (c.exitCfg 0 (b + 1) Lc R)

theorem Core.test_composite (c : Core M) (b : ℕ) (hc : ¬ (b + 2).Prime) (Lc R : ListBlank (Fin 2)) :
    ∃ j s, j + s = b ∧ Run M (c.roundCfg 0 b 0 Lc R) (c.exitCfg (j + 1) s Lc R)
```

Here `b + 2` is m, `roundCfg 0 b 0 Lc R` is the entry, `exitCfg a s Lc R` is `K` on a 0 with `a` ones on
its left and `s + 1` on its right, `Lc` and `R` are the rest of the tape, and `Run M c c'` says that `c'` is
reached from `c` by steps of `M`. `Core.test` also gives the divisor.

## The cells

| State | on 0 | on 1 | Job |
|---|---|---|---|
| M | `0 R G` | `1 L B` | pass start; wrap check |
| G | `1 R G` | `0 R H` | rebuild the counter, open the marker |
| H | `1 R I` | `1 R H` | run right, refill the split |
| I | `0 L A` | `0 L L` | take one unit of the dividend, or see its end |
| L | `1 L F` | `1 L L` | run back, restore the marker |
| F | `1 R M` | `0 L F` | erase back through the counter |
| B | `0 R M` | `0 L B` | erase the counter on a wrap |
| A | `1 L K` | `1 L A` | end of the dividend: run back, restore the marker |
| K | free (the exit) | `1 R D` | divisible, or on to the next divisor |
| N | `0 L B` | `0 L N` | erase the old counter |
| D | free | `0 L E` | next divisor; also the entry |
| E | free | `1 L N` | step over the new marker |

The test uses 21 cells. The three cells marked free are not used inside the test and belong to the
machine around it: the test ends when `K` reads a 0, and `D` and `E` never read a 0 inside it.

To use the core in a machine `M`, give a `Core M`: the twelve states and, for each of the 21 cells, the
equation with the machine's table (by `rfl`). All lemmas then apply.

## Where it comes from

The core is a variant, by Daniel Veljjanoski, of the 14-state primality kernel of `goldbach_19` by
Teruhashisama
([google-deepmind/cryptids, pull request 47](https://github.com/google-deepmind/cryptids/pull/47); open
when this was written). Twenty of the 21 cells are cells of that kernel, under the same state letters. The
one new cell is `K` reading 1 = `1 R D`. The kernel goes from `K` to `D` through two more states, three
cells to the right, and its next divisor is one larger; here `D` follows at once, one cell to the right,
and the next divisor is one smaller. What changes in use: the test is entered at the right end of the
block, the divisors run downward, and there is one exit. That kernel
builds on the Goldbach machines before it: the anonymous 2016 machine, Andrew Yao and Yijun Leng's
`goldbach_25` (2024), and `goldbach_21` of Maxence Faldor and Moritz Firsching (2026).

The proof in [Core.lean](Core.lean) is new. It does not use the Lean files of that pull request.

## Files

- [Machines.lean](Machines.lean): `Halts`, `Machine`, `step` and `init`, copied from
  google-deepmind/cryptids (`Cryptids/Machines.lean` at commit `a63a9e0`; lines 55–272 and 317–770 of the
  original unchanged).
- [Core.lean](Core.lean) (about 700 lines): helpers, `structure Core`, and the lemmas up to `Core.test_prime`
  and `Core.test_composite`. No `sorry`; they use only `propext` and `Quot.sound`.

## Licence

MIT ([LICENSE](../LICENSE)), except [Machines.lean](Machines.lean), which is copied from
google-deepmind/cryptids and stays under Apache 2.0 (Google LLC; text in [LICENSE-APACHE](../LICENSE-APACHE)).
The tape and step helpers at the start of `Core.lean` are adapted from `Cryptids/ErdosTernary15.lean` of
the same repository (Copyright 2026 Google LLC) and stay under Apache 2.0; the file header lists the changes.

Claude (Anthropic) was used as assistant.
