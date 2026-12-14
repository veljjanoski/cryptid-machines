"""check.py [MAXN]: tests of the 21-state Brocard table (brocard21.txt) by simulation. A test, not a proof.

    python check.py          blank tape up to the round end N = 9 (about a minute)
    python check.py 10       blank tape up to the round end N = 10 (about an hour)

A ROUND END (N, T, C, u, v) is this tape, with the machine in state L3 on the 0 after the first block and
nothing else on the tape:

    1^N  0  1^T  0  1^C  0  1^u  0  1^v          (N, T, C, v >= 1; u >= 0)

The last two blocks are a counter. It stands for the number

    count(u, v) = (u + v)(u + v + 1) / 2 - u,

so u = 0 exactly when the count is a triangular number.

THE RULE. If T and C are multiples of 4, a round that starts at the round end (N, T, C, u, v) must end like this:

    u = 0     the machine halts
    u > 0     the round end (N + 1, T', C', u', v') with T' = T + C, C' = (N + 1) T',
              count(u', v') = count(u, v) + C'

If the machine reaches the round end (8, 8!/8, 8 * 8!/8, u, v) with count 9!/8 and the rule holds for every
round after it, then every later round end has T = N!/8, C = N T (multiples of 4) and count (N + 1)!/8. So the
machine halts if and only if n!/8 is triangular for some n >= 9, that is, n! + 1 is a square for some n >= 9.

What this script runs:
  1. Blank tape. The machine must reach the round end N = 8 with the values above, and each later round end
     up to N = MAXN must be the one the rule gives (the whole tape is compared). The run is made twice up to
     N = 7, by a plain simulator and by one that jumps over runs of ones, and the two must agree.
  2. Planted rounds. The script writes a round-end tape itself, runs the machine from it and compares the
     result with the rule:
       a. N = 1 .. 12, 20, 33, every T and C that is a multiple of 4 up to 48, three counts each
          (the cells that these rounds never read are listed);
       b. the halt at full size: T and C of the real round ends N = 8, 9, 10, with a counter that has u = 0.
  3. Arithmetic: n! + 1 is a square for n = 4, 5, 7 and for no other n <= 8; the values the rule gives from
     N = 8 on are N!/8, N * N!/8 and (N + 1)!/8, all multiples of 4 where needed (up to N = 60).

Not covered: rounds after N = MAXN. The round from N = 10 to N = 11 has about 2 * 10^15 steps.
"""
import os
import sys
from math import factorial, isqrt


def load(path):
    """names, table: cell (state s, symbol b) at index 2 * s + b, as (write, move, next state) or None.
    The first state of the file is the start state."""
    names, cells = [], []
    for line in open(path):
        if line.startswith(';') or not line.strip():
            continue
        name, rest = line.split(None, 1)
        parts = [p.split() for p in rest.split('|')]
        assert len(parts) == 2 and name not in names, line
        names.append(name)
        cells.extend(parts)
    index = {name: i for i, name in enumerate(names)}
    table = []
    for c in cells:
        if c == ['---']:
            table.append(None)
        else:
            assert len(c) == 3 and c[0] in '01' and c[1] in 'LR', c
            table.append((int(c[0]), 1 if c[1] == 'R' else -1, index[c[2]]))
    return names, table


def standard_format(table):
    """the table in the one-line format of bbchallenge.org (states A, B, C, ... in file order)"""
    def cell(r):
        return '---' if r is None else '%d%s%s' % (r[0], 'R' if r[1] == 1 else 'L', chr(65 + r[2]))
    return '_'.join(cell(table[i]) + cell(table[i + 1]) for i in range(0, len(table), 2))


def run(table, tape, head, state, l3, cap, fast=True, seen=None):
    """Run until the machine halts ('halt'), is in state L3 on a 0 after at least one step ('end'), or has
    made cap steps ('cap'). Returns (what, head, state, steps).
    fast: a cell 'reading 1: write 1, move, stay in the same state' is done for a whole run of ones at once.
    seen: a set that gets the index of every cell that is read."""
    steps = 0
    while steps < cap:
        if head >= len(tape) - 2:
            tape.extend(bytes(1 << 20))                      # the last two cells are always 0
        i = 2 * state + tape[head]
        if seen is not None:
            seen.add(i)
        r = table[i]
        if r is None:
            return 'halt', head, state, steps
        if fast and (i & 1) and r[0] == 1 and r[2] == state:
            j = tape.find(0, head) if r[1] == 1 else tape.rfind(0, 0, head)
            assert j >= 0, 'the head left the tape on the left'
            steps += abs(j - head)
            head = j
            continue
        tape[head] = r[0]
        head += r[1]
        state = r[2]
        steps += 1
        assert head >= 1, 'the head left the tape on the left'
        if state == l3 and tape[head] == 0:
            return 'end', head, state, steps
    return 'cap', head, state, steps


def round_tape(n, t, c, u, v):
    return b'\1' * n + b'\0' + b'\1' * t + b'\0' + b'\1' * c + b'\0' + b'\1' * u + b'\0' + b'\1' * v


def read_round(tape, head):
    """(N, T, C, u, v) if the tape is exactly that round end with the head on the 0 after the first block"""
    lo, hi = tape.find(1), tape.rfind(1)
    if lo < 0:
        return None
    vals, p = [], lo
    for _ in range(5):
        q = tape.find(0, p)
        vals.append(q - p)
        p = q + 1
    n, t, c, u, v = vals
    if min(n, t, c, v) < 1 or head != lo + n or tape[lo:hi + 1] != round_tape(*vals):
        return None
    return tuple(vals)


def count(u, v):
    return (u + v) * (u + v + 1) // 2 - u


def counter(cnt):
    """(u, v) with count(u, v) = cnt and u as small as possible"""
    s = (isqrt(8 * cnt + 1) - 1) // 2
    if s * (s + 1) // 2 < cnt:
        s += 1
    u = s * (s + 1) // 2 - cnt
    return u, s - u


def rule(n, t, c, u, v):
    """the round end that must follow (N, T, C, u, v), or None = the machine must halt"""
    assert t % 4 == 0 and c % 4 == 0
    if u == 0:
        return None
    t2 = t + c
    c2 = (n + 1) * t2
    return (n + 1, t2, c2) + counter(count(u, v) + c2)


def blank_events(table, start, l3, fast, stop_n):
    """round ends from the blank tape, as (steps, values or None, head, tape between the first and last 1)"""
    tape, head, state, total, out = bytearray(1 << 20), 1 << 16, start, 0, []
    while True:
        what, head, state, steps = run(table, tape, head, state, l3, 10 ** 18, fast)
        total += steps
        if what != 'end':
            out.append((total, what, head, b''))
            return out
        vals = read_round(tape, head)
        lo, hi = tape.find(1), tape.rfind(1)
        out.append((total, vals, head - lo, bytes(tape[lo:hi + 1]) if hi - lo < 10 ** 5 else b''))
        yield_line = '   step %d: ' % total + ('(N, T, C, u, v) = %s, count %d' % (vals, count(vals[3], vals[4])) if vals
                                             else 'state L3 on a 0, not a round-end tape (start-up)')
        if fast:
            print(yield_line, flush=True)
        if vals and vals[0] >= stop_n:
            return out


def planted(table, l3, n, t, c, u, v, seen=None):
    """one round from the round end (N, T, C, u, v): (as the rule says?, steps)"""
    tape = bytearray(64) + bytearray(round_tape(n, t, c, u, v)) + bytearray(64)
    what, head, state, steps = run(table, tape, 64 + n, l3, l3, 10 ** 18, True, seen)
    want = rule(n, t, c, u, v)
    if want is None:
        return what == 'halt', steps
    return what == 'end' and read_round(tape, head) == want, steps


def main():
    max_n = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    names, table = load(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'brocard21.txt'))
    l3, start = names.index('L3'), 0
    print('brocard21.txt: %d states, start state %s, %d defined cells, undefined: %s' % (
        len(names), names[start], sum(r is not None for r in table),
        ', '.join('(%s, %d)' % (names[i // 2], i % 2) for i, r in enumerate(table) if r is None)))
    print('one-line format:', standard_format(table))
    fails = 0

    print('1. blank tape, every time the machine is in state L3 on a 0:')
    ev = blank_events(table, start, l3, True, max_n)
    rounds = [(s, v) for s, v, _, _ in ev if isinstance(v, tuple)]
    first8 = next((i for i, (s, v) in enumerate(rounds) if v[0] == 8), None)
    f8 = factorial(8) // 8
    ok = ev[-1][1] not in ('halt', 'cap') and first8 is not None \
        and rounds[first8][1] == (8, f8, 8 * f8) + counter(factorial(9) // 8)
    if ok:
        at8 = next(i for i, e in enumerate(ev) if e[1] == rounds[first8][1])
        ok = all(isinstance(e[1], tuple) for e in ev[at8:])   # after N = 8: L3 on a 0 only at round ends
        for (s0, v0), (s1, v1) in zip(rounds[first8:], rounds[first8 + 1:]):
            ok = ok and rule(*v0) == v1
        ok = ok and rounds[-1][1][0] == max_n
    fails += not ok
    print('   %s: the round end N = 8 is (8, 8!/8, 8 * 8!/8) with count 9!/8, at step %s; %d later round end(s) as the rule says, up to N = %d'
          % ('ok' if ok else 'FAIL', rounds[first8][0] if first8 is not None else '-', len(rounds) - 1 - (first8 or 0), rounds[-1][1][0]))
    slow = blank_events(table, start, l3, False, 7)
    same = slow == ev[:len(slow)] and len(slow) > 3
    fails += not same
    print('   %s: the plain simulator gives the same %d events (steps, head and whole tape) up to N = 7, step %d'
          % ('ok' if same else 'FAIL', len(slow), slow[-1][0]))

    bad, rounds_a, halts, total, first, seen = 0, 0, 0, 0, None, set()
    for n in list(range(1, 13)) + [20, 33]:
        for t in range(4, 49, 4):
            for c in range(4, 49, 4):
                for extra in (0, 7, 23):
                    u, v = counter(t + c + extra)
                    good, steps = planted(table, l3, n, t, c, u, v, seen)
                    rounds_a += 1
                    total += steps
                    halts += u == 0
                    if not good:
                        bad += 1
                        first = first or (n, t, c, u, v)
    fails += bad
    print('2a. planted rounds, N = 1 .. 12, 20, 33, T and C multiples of 4 up to 48: %d rounds (%d with u = 0: the halt), %d bad%s, %d steps'
          % (rounds_a, halts, bad, '' if first is None else ' (first: %s)' % (first,), total))
    print('    cells never read in these rounds: %s'
          % ', '.join('(%s, %d)' % (names[i // 2], i % 2) for i in range(len(table)) if i not in seen))

    bad = 0
    for n in (8, 9, 10):
        t = factorial(n) // 8
        v = counter(t + n * t)[1] + counter(t + n * t)[0]        # the counter (0, v) of the next triangular number
        good, steps = planted(table, l3, n, t, n * t, 0, v)
        bad += not good
        print('2b. planted round end (%d, %d, %d, 0, %d): %s after %d steps' % (n, t, n * t, v, 'halts' if good else 'DOES NOT HALT', steps))
    fails += bad

    squares = [n for n in range(1, 9) if isqrt(factorial(n) + 1) ** 2 == factorial(n) + 1]
    ok = squares == [4, 5, 7]
    vals = (8, f8, 8 * f8) + counter(factorial(9) // 8)
    for n in range(8, 61):
        t, c, cnt = vals[1], vals[2], count(vals[3], vals[4])
        ok = ok and t == factorial(n) // 8 and c == n * t and cnt == factorial(n + 1) // 8 and t % 4 == 0 and c % 4 == 0
        m = factorial(n + 1) + 1
        ok = ok and (vals[3] == 0) == (isqrt(m) ** 2 == m)
        if vals[3] == 0:
            break
        vals = rule(*vals)
    fails += not ok
    print('3. arithmetic: n! + 1 is a square for n = %s and for no other n <= 8; the rule from N = 8 to N = 60: %s'
          % (squares, 'T = N!/8, C = N T, count = (N + 1)!/8, u = 0 exactly when (N + 1)! + 1 is a square' if ok else 'FAIL'))
    print('RESULT:', 'all checks pass' if fails == 0 else 'FAILED')
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()
