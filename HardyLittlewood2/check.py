"""check.py [STEPS]: tests of the 38-state table (hl2_38.txt) and its readable form (hl2_50.txt) by simulation.
A test, not a proof.

    python check.py              blank tape for 20,000,000 steps, then 2000 made-up lists (about half a minute)
    python check.py 200000000    a longer run from the blank tape

The script has its own reader, simulator, tape decoder and criterion, written from the definitions.

Let q = 1, 3, 5, 7, 11, ... be 1 and the odd primes. A TEST of the number m is the moment the 50-state
machine leaves the state E1 for the state D. The tape must then be, with nothing else on it,

    1^m  0  1^c  00  A-blocks  00  B-blocks

where c = m - (the last term of q below m) - 1, a gap g of q is a block of g + 1 ones, blocks are separated
by 00, the A-blocks are the gaps newest first and the B-blocks the same gaps oldest first. The last A-block
(the oldest gap, 2) is 1 0 1: its second cell is the parked cursor. The head is on the last cell of 1^m.

What is checked:
  1. Blank tape, STEPS steps. The two machines run in step on one tape: the same symbol written and the same
     move at every step, neither halts, and each state of hl2_50.txt always sits on the same state of
     hl2_38.txt.
  2. In that run the tape is decoded at every test and compared with the description above; the tests
     are the numbers 6, 7, 8, ... in order. (The start-up passes E1 a few times before the tape has this
     form; those moments, all in the first 5000 steps, are skipped. The first test must be that of 6.)
     When STEPS is at least 1,000,000, there must be a test and every state of hl2_50.txt must be visited.
  3. Made-up lists of gaps (2000), started at a prime m in the test state: the machine must halt exactly when
     some i has  (new gap + the i - 1 newest old gaps) < (the i oldest gaps),  and if it does not halt, the
     tape after the check must be the list with the new gap added. Both machines must do the same.

Not covered: anything after STEPS steps on the blank tape; that rests on the Lean proof.
"""
import os
import random
import sys

SIZE = 1 << 20
MID = SIZE // 2
HALT = 'HALT'


def read(path):
    """(names in order, name -> [cell for 0, cell for 1]); a cell is (write, move, next), HALT or None."""
    names, states = [], {}
    with open(path, encoding='utf-8') as f:
        for raw in f:
            line = raw.split(';')[0].strip()
            if not line:
                continue
            name, cell0, cell1 = [x.strip() for x in line.split('|')]
            row = []
            for cell in (cell0, cell1):
                if cell == 'HALT':
                    row.append(HALT)
                elif cell == '-':
                    row.append(None)
                else:
                    w, d, nxt = cell.split()
                    row.append((int(w), d, nxt))
            names.append(name)
            states[name] = row
    return names, states


def primes_below(n):
    sieve = bytearray([1]) * n
    sieve[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(n) if sieve[i]]


def decode(tape, lo, hi):
    """(first cell, m, c, A-blocks, B-blocks) of the tape between its first and last 1."""
    text = ''.join('1' if x else '0' for x in tape[lo:hi + 1])
    s = text.strip('0')
    first = lo + text.index('1')
    m = len(s) - len(s.lstrip('1'))
    rest = s[m:]
    assert rest[:1] == '0', s
    rest = rest[1:]
    c = len(rest) - len(rest.lstrip('1'))
    rest = rest[c:]
    assert rest[:2] == '00', s
    blocks = rest[2:].split('00')
    assert len(blocks) % 2 == 0, s
    half = len(blocks) // 2
    return first, m, c, blocks[:half], blocks[half:]


def check_layout(tape, lo, hi, pos, q):
    first, m, c, a, b = decode(tape, lo, hi)
    assert pos == first + m - 1, ('head', m, pos - first)
    qs = [x for x in q if x < m]
    gaps = [y - x for x, y in zip(qs, qs[1:])]
    assert len(gaps) >= 1 and c == m - qs[-1] - 1, ('C', m, c)
    assert b == ['1' * (g + 1) for g in gaps], ('B', m, b)
    want_a = ['1' * (g + 1) for g in reversed(gaps)]
    want_a[-1] = '10' + '1' * (gaps[0] - 1)
    assert a == want_a, ('A', m, a)
    return m


def lockstep(design, merged, max_steps):
    dnames, dstates = design
    mnames, mstates = merged
    tape = bytearray(SIZE)          # one tape: the two machines must write the same thing
    pos = lo = hi = MID
    ds, ms = dnames[0], mnames[0]
    cls, seen = {}, set()
    q = [1] + primes_below(5000)[1:]
    tests = 0
    last_m = first_m = None
    steps = 0
    while steps < max_steps:
        assert cls.setdefault(ds, ms) == ms, ('one state of hl2_50 on two states of hl2_38', ds, cls[ds], ms)
        seen.add(ds)
        sym = tape[pos]
        td, tm = dstates[ds][sym], mstates[ms][sym]
        assert td is not None and tm is not None, ('a cell marked - was read', ds, ms, sym, steps)
        assert td != HALT and tm != HALT, ('halt on the blank tape', ds, ms, steps)
        assert td[:2] == tm[:2], ('different write or move', ds, ms, sym, steps)
        was_e1 = ds == 'E1'
        tape[pos] = td[0]
        pos += 1 if td[1] == 'R' else -1
        lo, hi = min(lo, pos), max(hi, pos)
        ds, ms = td[2], tm[2]
        steps += 1
        if was_e1:
            assert ds == 'D', ds
            try:
                m = check_layout(tape, lo, hi, pos, q)
            except AssertionError:
                # the start-up passes E1 a few times before the tape is a true layout; never after
                assert last_m is None and steps < 5000, ('tape wrong at a test', steps)
                continue
            if last_m is None:
                first_m = m
            else:
                assert m == last_m + 1, ('tests out of order', last_m, m)
            last_m = m
            tests += 1
    return steps, tests, first_m, last_m, cls, seen


def run(states, state, tape, pos, stop, max_steps=10 ** 7):
    """Until the halting cell ('halt'), a step out of the state `stop` ('stop') or the step limit ('limit')."""
    for step in range(max_steps):
        t = states[state][tape[pos]]
        if t is None:
            return 'undefined', step
        if t == HALT:
            return 'halt', step
        was = state
        tape[pos] = t[0]
        pos += 1 if t[1] == 'R' else -1
        state = t[2]
        if was == stop:
            return 'stop', step + 1
    return 'limit', max_steps


def planted(design, merged, cls, trials, seed=7):
    dstates, mstates = design[1], merged[1]
    rng = random.Random(seed)
    halts = 0
    for t in range(trials):
        m = rng.choice([5, 7, 11, 13, 17])
        k = rng.randint(1, 7)
        gaps = [2] + [rng.randint(2, 8) for _ in range(k - 1)]
        g = rng.randint(2, 10) if t % 2 else max(2, gaps[0] + rng.randint(-1, 1))
        # the tape, written from the description: C holds g - 1 cells; A newest first; B oldest first
        a = ['1' * (x + 1) for x in reversed(gaps)]
        a[-1] = '10' + '1' * (gaps[0] - 1)
        s = '1' * m + '0' + '1' * (g - 1) + '00' + '00'.join(a) + '00' + '00'.join('1' * (x + 1) for x in gaps)
        top = bottom = 0
        want = False
        newest_first = [g] + gaps[::-1]
        for i in range(len(gaps)):
            top += newest_first[i]
            bottom += gaps[i]
            if top < bottom:
                want = True

        def fresh():
            tape = bytearray(4096)
            for i, ch in enumerate(s):
                tape[1000 + i] = ch == '1'
            return tape

        # hl2_50 runs until it halts or leaves E1 (the check is over); hl2_38 has no state of its own for E1,
        # so it runs for the same number of steps and must agree
        td = fresh()
        reason, n = run(dstates, 'D', td, 1000 + m - 1, 'E1')
        assert (reason == 'halt') == want and reason in ('halt', 'stop'), ('hl2_50', m, g, gaps, reason, n)
        tmg = fresh()
        reason2, n2 = run(mstates, cls['D'], tmg, 1000 + m - 1, None, max_steps=n + 1 if want else n)
        if want:
            assert (reason2, n2) == ('halt', n), ('hl2_38 should halt at the same step', m, g, gaps, reason2, n2, n)
            halts += 1
        else:
            assert reason2 == 'limit', ('hl2_38 should not halt', m, g, gaps, reason2, n2)
            assert tmg == td, ('tapes differ after the check', m, g, gaps)
            # and the tape after the check is the list with the new gap added, by the description
            a2 = ['1' * (x + 1) for x in reversed(gaps + [g])]
            a2[-1] = '10' + '1' * (gaps[0] - 1)
            s2 = '1' * (m + 1) + '0' + '00' + '00'.join(a2) + '00' + '00'.join('1' * (x + 1) for x in gaps + [g])
            got = ''.join('1' if x else '0' for x in td).strip('0')
            assert got == s2, ('tape after the check', m, g, gaps, got, s2)
    return halts


def main():
    max_steps = int(sys.argv[1]) if len(sys.argv) > 1 else 2 * 10 ** 7
    here = os.path.dirname(os.path.abspath(__file__))
    design = read(os.path.join(here, 'hl2_50.txt'))
    merged = read(os.path.join(here, 'hl2_38.txt'))
    for label, (names, states) in (('hl2_50.txt', design), ('hl2_38.txt', merged)):
        cells = [states[n][b] for n in names for b in (0, 1)]
        print('%s: %d states, %d defined cells, %d halting cell, %d cells marked -, start state %s' % (
            label, len(names), sum(c not in (None, HALT) for c in cells), cells.count(HALT), cells.count(None),
            names[0]), flush=True)
    steps, tests, first_m, last_m, cls, seen = lockstep(design, merged, max_steps)
    print('1. blank tape: same run for %d steps, no halt; %d of %d states of hl2_50 seen, on %d states of hl2_38'
          % (steps, len(seen), len(design[0]), len(set(cls.values()))))
    if max_steps >= 10 ** 6:
        assert len(seen) == len(design[0]), ('states of hl2_50 never visited', sorted(set(design[0]) - seen))
        assert tests > 0, 'no test reached'
    assert tests == 0 or first_m == 6, ('the first test is not the test of 6', first_m)
    print('2. tape decoded and right at each of %d tests in a row, m = %s .. %s' % (tests, first_m, last_m), flush=True)
    halts = planted(design, merged, cls, 2000)
    print('3. made-up lists: 2000 cases, both machines halt exactly when the criterion says (%d halt)' % halts)
    print('RESULT: all checks pass')


if __name__ == '__main__':
    try:
        main()
    except AssertionError as e:
        print('RESULT: FAILED', e.args)
        sys.exit(1)
