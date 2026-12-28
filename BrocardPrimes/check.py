"""check.py [STEPS]: tests of the 27-state table (brocardprimes27.txt) by simulation. A test, not a proof.

    python check.py              blank tape for 10,000,000 steps, then 1204 made-up counts (one to two minutes)
    python check.py 300000000    a longer run from the blank tape (STEPS must be at least 10,000)

The script has its own reader, simulator and expected values.

A TEST MOMENT is: the machine is in state D on the last cell of a solid block 1^m, everything left of the
block is 0, and the two cells right of it (the separator and the first flag g1) are 0. Then come the second
flag g2 and the zone y0, y1, ...

THE TRUE STATE at the test of m: g2 = 1 exactly if m - 1 is a prime, and the zone is

    1^k 0^(4-k) 1^b   (k < 4)        1^(k+b)   (k >= 4)

followed by zeros, where k is the number of primes strictly between s and m, s the largest square of a
prime below m, and b (the junk) is what earlier intervals counted beyond four: b grows by k - 4 at every
square of a prime that is passed.

What is checked, from the blank tape, for STEPS steps:
  1. the machine does not halt;
  2. the first test moment is the number 2 after 12 steps (not a true state: see the README, "The start");
     the second is the number 13 after 1876 steps; after that the test moments are 14, 15, 16, ... in order,
     each exactly once;
  3. every test moment from 13 on shows the true state, with b = 0 at 13;
  4. the run does not stall: the last test moment lies in the second half of the run, and for the default
     STEPS it is the test of 91, with the squares 25 and 49 passed.
So at the square of every prime q >= 5 the zone shows the number of primes between the square of the prime
before q and q^2, and the machine has gone on exactly because that number was at least 4.

Then the halting side, on made-up counts: started at a test moment of the square of a prime (25, 49, 121,
169) with the zone set by hand for a count k and a junk b,
  5. for k = 0, 1, 2, 3 the machine must halt before the next test moment;
     for k >= 4 it must reach the test of the next number with the zone 0000 1^(k+b-4) and g2 = 0;
and at a test moment of any other number from 10 on:
  6. a prime must lead to the next number with the count k + 1 and g2 = 1, a number that is neither a prime
     nor the square of a prime to the next number with the zone unchanged and g2 = 0.

Last, if Table.lean is in this folder: the rows of the table file are the rows that the Lean file prints
back and proves equal to its machine (`tableText_eq`).

Not covered: anything after STEPS steps on the blank tape; that rests on the Lean proof.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TABLE = 'brocardprimes27.txt'


def read(path):
    """The table: (state, symbol) -> (write, move, next state). HALT cells are undefined."""
    table, names, rows = {}, [], []
    with open(path, encoding='utf-8') as f:
        for raw in f:
            line = raw.split(';')[0].strip()
            if not line:
                continue
            rows.append(line)
            name, cell0, cell1 = [x.strip() for x in line.split('|')]
            names.append(name)
            for sym, cell in ((0, cell0), (1, cell1)):
                if cell != 'HALT':
                    w, d, nxt = cell.split()
                    assert w in ('0', '1') and d in ('L', 'R')
                    table[(name, sym)] = (int(w), 1 if d == 'R' else -1, nxt)
    assert all(q in names for (w, d, q) in table.values()), 'a cell names a state that is not in the table'
    return table, names, rows


def prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def prime_square(n):
    r = int(round(n ** 0.5))
    return r * r == n and prime(r)


def zone_cells(k, b):
    """The zone cells that hold 1 for the count k and the junk b."""
    if k < 4:
        return list(range(k)) + list(range(4, 4 + b))
    return list(range(k + b))


def moment(ones, pos):
    """If this is a test moment (see the top of the file): (m, g2, zone cells holding 1). Else None."""
    if pos not in ones or (pos + 1) in ones or (pos + 2) in ones:
        return None
    left = min(ones)
    if any(c not in ones for c in range(left, pos)):
        return None
    return pos - left + 1, (1 if (pos + 3) in ones else 0), sorted(c - (pos + 4) for c in ones if c > pos + 3)


def run(table, state, ones, pos, max_steps, on_moment):
    """Run until a halt ('halt'), max_steps ('steps') or on_moment(m, g2, zone, steps) returns True ('stop').
    The configuration at the start is not reported as a moment."""
    steps = 0
    while steps < max_steps:
        sym = 1 if pos in ones else 0
        if state == 'D' and sym == 1 and steps > 0:
            mo = moment(ones, pos)
            if mo is not None and on_moment(mo[0], mo[1], mo[2], steps):
                return 'stop', steps
        cell = table.get((state, sym))
        if cell is None:
            return 'halt', steps
        w, d, state = cell
        if w:
            ones.add(pos)
        else:
            ones.discard(pos)
        pos += d
        steps += 1
    return 'steps', steps


def blank_run(table, start, max_steps):
    seen = []          # (m, steps)
    fail = []
    model = {'k': 1, 'b': 0}          # the true state at 13

    def on_moment(m, g2, zone, steps):
        seen.append((m, steps))
        n = len(seen)
        if n == 1:
            if (m, steps) != (2, 12):
                fail.append('the first test moment is %d after %d steps, expected 2 after 12' % (m, steps))
            return bool(fail)
        if n == 2:
            if (m, steps) != (13, 1876):
                fail.append('the second test moment is %d after %d steps, expected 13 after 1876' % (m, steps))
                return True
        elif m != seen[-2][0] + 1:
            fail.append('test moments out of order: %d after %d' % (m, seen[-2][0]))
            return True
        if n > 2:                      # the step from m - 1 to m in the model
            p = m - 1
            if prime(p):
                model['k'] += 1
            elif prime_square(p):
                if model['k'] < 4:
                    fail.append('the machine went on at %d with a count of %d' % (p, model['k']))
                    return True
                model['b'] += model['k'] - 4
                model['k'] = 0
        s = max(q * q for q in range(2, m) if prime(q) and q * q < m)
        true_k = sum(1 for x in range(s + 1, m) if prime(x))
        if model['k'] != true_k:
            fail.append('internal: model count %d, true count %d at %d' % (model['k'], true_k, m))
        elif g2 != (1 if prime(m - 1) else 0):
            fail.append('g2 = %d at the test of %d' % (g2, m))
        elif zone != zone_cells(model['k'], model['b']):
            fail.append('zone %s at the test of %d, expected count %d, junk %d' % (zone, m, model['k'], model['b']))
        return bool(fail)

    res, steps = run(table, start, set(), 0, max_steps, on_moment)
    return res, seen, fail, steps


def one_number(table, m, k, b):
    """Start at the test moment of m with the true g2, the count k and the junk b.
    Returns ('halt',) or ('next', m', g2, zone)."""
    ones = set(range(1, m + 1)) | {m + 4 + c for c in zone_cells(k, b)}
    if prime(m - 1):
        ones.add(m + 3)
    out = []

    def on_moment(m2, g2, zone, steps):
        out.append((m2, g2, zone))
        return True

    res, steps = run(table, 'D', ones, m, 10 ** 8, on_moment)
    if res == 'stop':
        return ('next',) + out[0]
    return (res,)          # 'halt', or 'steps': no halt and no test moment within 10^8 steps


def main():
    max_steps = int(sys.argv[1]) if len(sys.argv) > 1 else 10_000_000
    table, names, rows = read(os.path.join(HERE, TABLE))
    ok = True
    print('table: %d states, %d defined cells, start state %s' % (len(names), len(table), names[0]))
    if len(names) != 27 or len(table) != 50:
        print('FAIL: expected 27 states and 50 defined cells')
        ok = False

    res, seen, fail, steps = blank_run(table, names[0], max_steps)
    squares = [m for m, _ in seen[:-1] if prime_square(m)]        # the last test seen may not be finished
    if res == 'halt' or fail or len(seen) < 3:
        print('FAIL: blank tape:', res, fail[:3], seen[:3])
        ok = False
    elif 2 * seen[-1][1] < steps:
        print('FAIL: blank tape: no test moment after step %d (the test of %d)' % (seen[-1][1], seen[-1][0]))
        ok = False
    elif max_steps == 10_000_000 and (seen[-1][0] != 91 or squares != [25, 49]):
        print('FAIL: blank tape: after 10,000,000 steps the last test is %d (expected 91), squares passed %s '
              '(expected [25, 49])' % (seen[-1][0], squares))
        ok = False
    else:
        print('blank tape, %d steps: no halt; test moments 2 (step 12), then 13 (step 1876) .. %d in order; '
              'the true state at each from 13 on; squares of primes passed: %s' % (steps, seen[-1][0], squares))

    n4 = n5 = 0
    for m in (25, 49, 121, 169):
        for k in range(0, 10):
            for b in (0, 1, 2, 5):
                got = one_number(table, m, k, b)
                want = ('halt',) if k < 4 else ('next', m + 1, 0, zone_cells(0, k + b - 4))
                n4 += 1
                if got != want:
                    print('FAIL: square %d, count %d, junk %d: got %s, expected %s' % (m, k, b, got, want))
                    ok = False
    for m in list(range(10, 64)) + [97, 98, 120, 122, 127, 128]:
        if prime_square(m):
            continue
        for k in (0, 1, 2, 3, 4, 7):
            for b in (0, 1, 3):
                got = one_number(table, m, k, b)
                if prime(m):
                    want = ('next', m + 1, 1, zone_cells(k + 1, b))
                else:
                    want = ('next', m + 1, 0, zone_cells(k, b))
                n5 += 1
                if got != want:
                    print('FAIL: number %d, count %d, junk %d: got %s, expected %s' % (m, k, b, got, want))
                    ok = False
    print('made-up counts: %d cases at the square of a prime (halt exactly for a count below 4), '
          '%d cases at other numbers' % (n4, n5))

    lean = os.path.join(HERE, 'Table.lean')
    lean_done = os.path.exists(lean)
    if lean_done:
        text = open(lean, encoding='utf-8').read()
        part = text[text.index('theorem tableText_eq'):]
        lean_rows = []
        for line in part.split('\n'):
            line = line.strip()
            if line.startswith('"'):
                lean_rows.append(line[1:line.rindex('"')].replace('\\n', ''))
        if lean_rows == rows:
            print('Table.lean: the %d rows printed back by the Lean file are the rows of the table file' % len(rows))
        else:
            print('FAIL: the rows in Table.lean differ from the table file')
            ok = False
    else:
        print('Table.lean not found next to this script: the comparison with the Lean file is skipped')
    if not ok:
        print('RESULT: FAILED')
    elif lean_done:
        print('RESULT: all checks pass')
    else:
        print('RESULT: the simulation checks pass (the comparison with Table.lean was skipped)')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
