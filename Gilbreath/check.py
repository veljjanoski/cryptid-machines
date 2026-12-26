"""check.py [STEPS]: tests of the 36-state Gilbreath table (gilbreath36.txt) by simulation. A test, not a proof.

    python check.py              blank tape for 30,000,000 steps, then 2100 made-up lists (about half a minute)
    python check.py 300000000    a longer run from the blank tape

The script has its own reader, simulator and expected values: the triangle of absolute differences of the
primes is rebuilt from its definition at every test.

A TEST MOMENT is: the machine is in its test state and the whole tape reads

    1^m  0  1^c  0  blocks

with the head on the last cell of 1^m. The test state is learned from the first such moment whose data are
right; it is the state D.

What is checked, from the blank tape, for STEPS steps:
  1. the machine does not halt;
  2. the test moments are the numbers 6, 7, 8, ... in order, each exactly once;
  3. at the test of m: c + 1 = m - (the largest prime < m), and the blocks hold the last entries of the rows
     1, 2, ... of the triangle on the primes < m (the first block has v - 1 cells for the entry v, every other
     block v + 1 cells). So at every prime the machine has computed the new entries correctly, and the first
     entry of the new row was 1.

Then the halting side, on made-up lists, started in the test state at a prime m:
  4. a list whose update gives a last entry other than 1 must make the machine halt during that update;
     a list that gives 1 must lead to the test of m + 1 with the updated list on the tape.
The made-up lists have the parity of the real triangle (every entry even but the last, which is odd, and an
even gap). Then the new last entry is odd, so it is never 0; the machine is not built for a last entry 0
(it would run to the right for ever).

Not covered: anything after STEPS steps on the blank tape; that rests on the Lean proof.
"""
import os
import random
import sys


def read(path):
    """The table: (state, symbol) -> (write, move, next state). HALT and - are undefined cells."""
    table, names = {}, []
    with open(path, encoding='utf-8') as f:
        for raw in f:
            line = raw.split(';')[0].strip()
            if not line:
                continue
            name, cell0, cell1 = [x.strip() for x in line.split('|')]
            names.append(name)
            for sym, cell in ((0, cell0), (1, cell1)):
                if cell not in ('HALT', '-'):
                    w, d, nxt = cell.split()
                    table[(name, sym)] = (int(w), 1 if d == 'R' else -1, nxt)
    return table, names


def prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def diagonal(primes):
    """The last entries of the rows 1, 2, ... of the triangle of absolute differences."""
    row, out = list(primes), []
    while len(row) > 1:
        row = [abs(row[i + 1] - row[i]) for i in range(len(row) - 1)]
        out.append(row[-1])
    return out


def shape(tape, pos):
    """(m, c, block lengths) if the tape is 1^m 0 1^c 0 blocks with the head on the last cell of 1^m."""
    cells = sorted(p for p, v in tape.items() if v)
    if not cells:
        return None
    lo, hi = cells[0], cells[-1]
    s = ''.join('1' if tape.get(p) else '0' for p in range(lo, hi + 1))
    m = len(s) - len(s.lstrip('1'))
    if pos != lo + m - 1 or len(s) < m + 2 or s[m] != '0':
        return None
    rest = s[m + 1:]
    c = len(rest) - len(rest.lstrip('1'))
    if len(rest) <= c or rest[c] != '0':
        return None
    blocks = rest[c + 1:].split('0')
    if any(len(b) < 1 for b in blocks):
        return None
    return m, c, [len(b) for b in blocks]


def expected(m):
    ps = [p for p in range(2, m) if prime(p)]
    d = diagonal(ps)
    return m - ps[-1] - 1, [d[0] - 1] + [v + 1 for v in d[1:]]


def true_run(table, start, steps):
    tape, pos, state = {}, 0, start
    test_state, last_m, first_m, count = None, None, None, 0
    for step in range(steps):
        if state == test_state or test_state is None:
            sh = shape(tape, pos)
            if sh is not None and sh[0] >= 6:     # from the number 6 on the list has two entries
                m, c, blocks = sh
                if (c, blocks) == expected(m):
                    if test_state is None:
                        test_state, first_m = state, m
                    elif m != last_m + 1:
                        return 'FAIL: test of %d after the test of %d (step %d)' % (m, last_m, step), count
                    last_m = m
                    count += 1
                elif test_state is not None:
                    return 'FAIL: wrong data at the test of %d (step %d): %s' % (m, step, sh), count
        cell = table.get((state, tape.get(pos, 0)))
        if cell is None:
            return 'FAIL: halt at step %d in state %s' % (step, state), count
        tape[pos] = cell[0]
        pos += cell[1]
        state = cell[2]
    if test_state is None:
        return 'FAIL: no test moment found', 0
    return 'OK: tests of %d..%d in order, all data right, no halt (test state %s)' % (first_m, last_m, test_state), count


def new_list(g, old):
    out = [g]
    for v in old:
        out.append(abs(out[-1] - v))
    return out


def planted(table, test_state, trials, seed, vmax, lmax):
    rng = random.Random(seed)
    halts = bad = 0
    for t in range(trials):
        m = rng.choice([p for p in range(5, 60) if prime(p)])
        n = rng.randint(1, lmax)
        g = 2 * rng.randint(1, max(1, vmax // 2))
        old = ([2 * rng.randint(1, max(1, vmax // 2))] + [2 * rng.randint(0, vmax // 2) for _ in range(n - 1)]
               + [2 * rng.randint(0, vmax // 2) + 1])
        if t % 3 == 0:                       # make the outcome "last entry 1" common too
            tl = new_list(g, old)
            old[-1] = tl[-2] - 1 if tl[-2] >= 2 and rng.random() < .5 else tl[-2] + 1
        new = new_list(g, old)
        want_halt = new[-1] != 1
        s = '1' * m + '0' + '1' * (g - 1) + '0' + '0'.join(['1' * (old[0] - 1)] + ['1' * (v + 1) for v in old[1:]])
        tape = {i: int(ch) for i, ch in enumerate(s)}
        pos, state, steps, halted, done, ok = m - 1, test_state, 0, False, False, False
        while steps < 10 ** 7:
            if steps and state == test_state:
                sh = shape(tape, pos)
                if sh is not None:            # the next test moment: the update is over
                    done = True
                    ok = (not want_halt and sh[0] == m + 1 and sh[1] == 0
                          and sh[2] == [new[0] - 1] + [v + 1 for v in new[1:]])
                    break
            cell = table.get((state, tape.get(pos, 0)))
            if cell is None:
                halted = True
                break
            tape[pos] = cell[0]
            pos += cell[1]
            state = cell[2]
            steps += 1
        if halted:
            ok = want_halt
            halts += 1
        elif not done:
            ok = False
        bad += not ok
        if not ok and bad <= 3:
            print('  FAIL: m=%d gap=%d old list=%s new list=%s halted=%s' % (m, g, old, new, halted))
    return trials, halts, bad


def main():
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 3 * 10 ** 7
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gilbreath36.txt')
    table, names = read(path)
    undefined = [(n, b) for n in names for b in (0, 1) if (n, b) not in table]
    print('gilbreath36.txt: %d states, %d defined cells, undefined: %s, start state %s' % (
        len(names), len(table), undefined, names[0]))
    msg, count = true_run(table, names[0], steps)
    print('blank tape, %d steps: %s; %d tests' % (steps, msg, count))
    ok = msg.startswith('OK')
    if ok:
        test_state = msg.split('test state ')[1].rstrip(')')
        for vmax, lmax, trials in ((6, 6, 1500), (25, 14, 600)):
            t, h, bad = planted(table, test_state, trials, 11 + vmax, vmax, lmax)
            print('made-up lists (entries up to about %d, at most %d entries): %d cases, %d halt, %d failures: %s' % (
                vmax, lmax + 1, t, h, bad, 'OK' if not bad else 'FAIL'))
            ok = ok and not bad
    print('RESULT:', 'all checks pass' if ok else 'FAILED')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
