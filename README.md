# Cryptid machines

Small Turing machines that halt on the blank tape if and only if a number-theoretic statement holds, each
with a Lean 4 proof of that equivalence. Such machines are called cryptids on the
[bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Cryptids): deciding whether one of them halts would
settle an open problem.

| Machine | States | The machine halts if and only if | Folder |
|---|---:|---|---|
| Sierpiński | 40 | every odd k < 78557 has some n ≥ 1 with k·2ⁿ + 1 prime | [Sierpinski/](Sierpinski/) |
| Sierpiński | 35 | every odd k < 78557 has some n ≥ 1 with k·2ⁿ + 1 prime | [Sierpinski35/](Sierpinski35/) |
| Legendre | 20 | Legendre's conjecture is false: some n ≥ 1 has no prime between n² and (n + 1)² | [Legendre/](Legendre/) |
| Oppermann | 21 | Oppermann's conjecture is false: some n ≥ 2 has no prime between n² − n and n², or none between n² and n² + n | [Oppermann/](Oppermann/) |
| Riesel | 37 | every odd k < 509203 has some n ≥ 1 with k·2ⁿ − 1 prime | [Riesel/](Riesel/) |
| Brocard | 21 | n! + 1 is a square for some n > 7 | [Brocard21/](Brocard21/) |
| Wieferich | 43 | some Wieferich prime other than 1093 and 3511 exists | [Wieferich/](Wieferich/) |
| x³ + y³ + z³ = 114 | 512 | the equation has an integer solution | [Cubes114/](Cubes114/) |
| Landau (beeping) | 20 | never halts; it beeps finitely often (quasihalts) if and only if there are only finitely many primes n² + 1 | [Landau4/](Landau4/) |
| Union-closed sets | 249 | Frankl's union-closed sets conjecture is false | [UnionClosed/](UnionClosed/) |
| Second Hardy-Littlewood | 38 | the second Hardy-Littlewood conjecture is false: π(x + y) > π(x) + π(y) for some x, y ≥ 2 | [HardyLittlewood2/](HardyLittlewood2/) |
| Gilbreath | 36 | Gilbreath's conjecture is false: in the triangle of absolute differences of the primes, some row after the first does not start with 1 | [Gilbreath/](Gilbreath/) |
| Feit–Thompson | 73 | the Feit–Thompson conjecture is false: (p^q − 1)/(p − 1) divides (q^p − 1)/(q − 1) for some distinct primes p, q | [FeitThompson/](FeitThompson/) |
| Lehmer τ | 133 | Lehmer's conjecture is false: Ramanujan's τ(n) = 0 for some n ≥ 1 | [LehmerTau/](LehmerTau/) |
| Brocard (prime squares) | 27 | Brocard's conjecture is false: some consecutive primes 3 ≤ p < q have fewer than four primes between p² and q² | [BrocardPrimes/](BrocardPrimes/) |

The Landau machine is a beeping Turing machine: it does not halt, and the statement is about how often it
executes one designated instruction (see its README).

Each folder has the machine's table, the Lean proof (Brocard21: a test script and a link to the proof, which
is in a pull request to google-deepmind/cryptids) and a README with the statement, the earlier machines and
the credits.

[Core12/](Core12/) is not a machine: it holds a 12-state primality test and its Lean proof, shared by the
machines that use it (Legendre, Oppermann, Hardy-Littlewood, Gilbreath, Feit–Thompson, Lehmer τ and Brocard
on prime squares).

Two earlier machines, both with Lean proofs, are in their own repositories:
[riesel-machine](https://github.com/veljjanoski/riesel-machine) (45 states, the Riesel problem) and
[odd-perfect-machine](https://github.com/veljjanoski/odd-perfect-machine) (24 states, odd perfect numbers).

## Building

Install [elan](https://github.com/leanprover/elan), then:

```
lake exe cache get
lake build
```

This uses Lean `v4.35.0-rc4` and Mathlib `1f414401` (pinned in `lake-manifest.json`). With the Mathlib cache
in place, the build takes a few minutes. The Brocard21 folder has no Lean files and is not part of the
build.

## Licence

MIT ([LICENSE](LICENSE)). The files `Machines.lean` are copied from
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) and stay under Apache 2.0 (Google
LLC; text in [LICENSE-APACHE](LICENSE-APACHE)). Some proof files have parts adapted from Apache 2.0 sources;
those parts stay under Apache 2.0, and each file header and folder README lists them.

Claude (Anthropic) was used as assistant.
