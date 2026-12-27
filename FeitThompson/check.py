"""check.py [PAIRS]: tests of the 73-state Feit-Thompson table (feitthompson73.txt) by simulation. A test, not a proof.

    python check.py        blank tape up to the third pair test, then 1320 made-up cases (under a minute)
    python check.py 4      the same with four pair tests from the blank tape (3.1e9 steps, about ten minutes)

The script has its own table reader and simulator and uses nothing else of this repository.

Notation: rep(b, n) = 1 + b + ... + b^(n-1). The machine goes through the pairs of primes 3 <= x < y in the
order (3,5) (3,7) (5,7) (3,11) (5,11) (7,11) (3,13) ... For each pair it builds a block Z of rep(y, x) - 1
ones and, right of it, a gap of rep(x, y) + 2 zeros. Then Z "rolls" over the gap, rep(y, x) cells per lap,
and the machine halts exactly if rep(y, x) divides rep(x, y). At that moment the machine is in state `d`
on the last cell of Z.

What is checked:

1. From the blank tape: the machine does not halt, the first PAIRS visits of `d` on a 1 are the pairs above
   in order, and at each visit Z and the gap have exactly the sizes rep(y, x) - 1 and rep(x, y) + 2.
2. Made-up cases: the tape of a pair test at that moment, but with a block of D - 1 ones and a gap of
   N + 2 zeros for made-up numbers D and N. The machine must halt exactly if D divides N. If it does not
   halt, it must reach the test of the next number (state `D`), and for some cases the run is followed to
   the next pair test, which must have the true sizes of the next pair.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def read_table(path):
    """Rows `name | cell for 0 | cell for 1`; `;` starts a comment; HALT and - are undefined cells."""
    names, raw = [], []
    for line in open(path, encoding='utf-8'):
        line = line.split(';')[0].strip()
        if not line:
            continue
        parts = [p.strip() for p in line.split('|')]
        assert len(parts) == 3, line
        names.append(parts[0])
        raw.append(parts[1:])
    idx = {}
    for i, n in enumerate(names):
        for part in n.split('='):
            assert part not in idx, part
            idx[part] = i
        idx[n] = i
    table, halts = [], set()
    for i, cells in enumerate(raw):
        for b, c in enumerate(cells):
            if c == 'HALT':
                halts.add((i, b))
                table.append(None)
            elif c == '-':
                table.append(None)
            else:
                w, d, nxt = c.split()
                assert w in '01' and d in 'LR', c
                table.append((int(w), 1 if d == 'R' else -1, idx[nxt]))
    return names, idx, table, halts


def run(table, tape, s, h, maxsteps, stops):
    """Run until an undefined cell is read ('undef'), a state of `stops` is entered ('stop') or maxsteps."""
    n = 0
    while n < maxsteps:
        c = table[2 * s + tape[h]]
        if c is None:
            return 'undef', s, h, n
        tape[h] = c[0]
        h += c[1]
        s = c[2]
        n += 1
        if s in stops:
            return 'stop', s, h, n
    return 'max', s, h, n


def rep(b, n):
    return (b ** n - 1) // (b - 1)


def is_prime(n):
    return n > 1 and all(n % q for q in range(2, int(n ** 0.5) + 1))


def pair_order(ymax=40):
    ps = [p for p in range(3, ymax) if is_prime(p)]
    return [(x, y) for y in ps for x in ps if x < y]


def sizes(tape, h):
    """Head on the last cell of Z: (length of Z, number of zeros up to the next 1)."""
    a = h
    while tape[a - 1]:
        a -= 1
    b = h + 1
    while not tape[b]:
        b += 1
    return h - a + 1, b - h - 1


def next_pair_test(table, tape, s, h, d_state, budget):
    """Run to the next visit of `d` on a 1. Returns (reason, s, h, steps)."""
    total = 0
    while True:
        reason, s, h, n = run(table, tape, s, h, budget - total, {d_state})
        total += n
        if reason != 'stop' or tape[h] == 1:
            return reason, s, h, total


def blank_run(names, idx, table, halts, npairs):
    size = 1 << 21 if npairs <= 3 else 1 << 26
    tape = bytearray(size)
    s, h = 0, size // 4
    order = pair_order()
    total, ok = 0, True
    for k in range(npairs):
        reason, s, h, n = next_pair_test(table, tape, s, h, idx['d'], 10 ** 13)
        total += n
        x, y = order[k]
        if reason != 'stop':
            print('  FAILED: the run ended with', reason, 'in state', names[s], 'after', total, 'steps')
            return False
        got, want = sizes(tape, h), (rep(y, x) - 1, rep(x, y) + 2)
        print('  pair (%d, %d): Z has %d cells, the gap %d zeros, expected %d and %d; %d steps so far' % (
            x, y, got[0], got[1], want[0], want[1], total), flush=True)
        ok = ok and got == want
    return ok


def planted(x, y, D, N):
    """The tape of a pair test (x, y) when `d` stands on the last cell of Z, with made-up sizes D and N."""
    reg = '00' + '1' * (y - x - 1) + '00' + '1' * x + '00'
    s = reg + '111' + '0' + '1' * (D - 1) + '0' * (N + 2) + '1' * (x - 2) + '00'
    return s, len(reg) + 4 + D - 2


def planted_cases(names, idx, table, halts):
    order = pair_order()
    ok, count, nhalt, followed = True, 0, 0, 0
    for (x, y) in ((3, 5), (3, 7), (5, 7)):
        for D in range(2, 13):
            for N in range(D, D + 40):
                text, head = planted(x, y, D, N)
                pad = 400
                tape = bytearray(pad) + bytearray(int(c) for c in text) + bytearray(2000)
                reason, s, h, n = run(table, tape, idx['d'], pad + head, 10 ** 7, {idx['D']})
                count += 1
                halted = reason == 'undef' and (s, tape[h]) in halts
                if reason == 'undef' and not halted:
                    print('  FAILED: an undefined cell that is not the halting cell was read', (x, y, D, N))
                    ok = False
                want = N % D == 0
                nhalt += halted
                if halted != want or (not want and reason != 'stop'):
                    print('  FAILED: x, y, D, N =', (x, y, D, N), 'halted' if halted else reason, 'expected',
                          'halt' if want else 'no halt')
                    ok = False
                # for a few cases that do not halt: follow the run to the next pair test
                if not halted and reason == 'stop' and (x, y) == (3, 5) and D in (5, 9) and N % 10 == 3:
                    big = bytearray(1 << 16) + tape + bytearray(1 << 16)
                    r2, s2, h2, n2 = next_pair_test(table, big, s, h + (1 << 16), idx['d'], 10 ** 8)
                    nx, ny = order[order.index((x, y)) + 1]
                    good = r2 == 'stop' and sizes(big, h2) == (rep(ny, nx) - 1, rep(nx, ny) + 2)
                    followed += 1
                    if not good:
                        print('  FAILED: after the made-up case', (x, y, D, N), 'the next pair test is wrong')
                        ok = False
    print('  %d made-up cases: %d halt (exactly those with D dividing N), %d reach the next number;' % (
        count, nhalt, count - nhalt))
    print('  %d of them followed to the next pair test, which has the true sizes' % followed)
    return ok


def main():
    npairs = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    names, idx, table, halts = read_table(os.path.join(HERE, 'feitthompson73.txt'))
    undefined = sorted((names[i // 2], i % 2) for i, c in enumerate(table) if c is None)
    print('%d states, start state %s, undefined cells %s, halting cell %s' % (
        len(names), names[0], undefined, sorted((names[i], b) for i, b in halts)))
    ok = len(names) == 73 and len(halts) == 1
    print('1. from the blank tape, %d pair tests:' % npairs)
    ok = blank_run(names, idx, table, halts, npairs) and ok
    print('2. made-up cases:')
    ok = planted_cases(names, idx, table, halts) and ok
    print('RESULT:', 'all checks pass' if ok else 'FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
