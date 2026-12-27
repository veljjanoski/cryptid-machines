"""check.py [long]: tests of the 133-state Lehmer tau table (lehmertau133.txt) by simulation. A test, not a proof.

    python check.py         start-up, 126 made-up comparisons, one whole round with small constants
    python check.py long    also the true round of n = 4 from the blank tape (about a minute more)

The script has its own table reader and two simulators of its own, and uses nothing else of this repository.

* The plain simulator makes one step at a time.
* The run simulator keeps the tape as runs of equal cells and lets a cell of the form "same state, same
  direction" cross a whole run at once. It counts the steps. Check 2 compares the two simulators on this
  machine.

The round of n (see README.md) builds two piles: P1 = 1 + Tb RP U2(n) and
P2 = 1 + 3 Ts n^4 sigma(n) + 3 Tb n^4 U0(n), where U0(n) = sum of sigma(i) sigma(j) and
U2(n) = sum of i^2 sigma(i) j^2 sigma(j) over i + j = n, i, j >= 1. The numbers Tb = 3 (x + 1), Ts = 2 (y + 1)
and RP = 5 (c2 + 1) come from three blocks on the tape (x, y, c2 cells). The machine itself writes x = 23,
c2 = 6 and y = 4 n - 4, which gives P1 = 1 + 2520 U2 and P2 = 1 + 6 (4 n - 3) n^4 sigma + 216 n^4 U0, and then
(P2 - 1) - 2 (P1 - 1) = 6 tau(n). With other block sizes the same table computes the same formulas with
other constants; that is how a whole round is tested in reach of a script.

What is checked:

1. From the blank tape, 910 plain steps: the tape is exactly the start of the round of n = 4.
2. The two simulators agree on the tape, the head and the state after the same number of steps (more
   than 20 million) from the blank tape.
3. 126 made-up comparisons (the end of a round with made-up piles A and B): the machine halts exactly if
   B - 1 = 2 (A - 1), and otherwise the tape is the start of the next round.
4. One whole round of n = 4 from a made-up start with x = 1, y = 3, c2 = 1: pile 1 after the first pass,
   pile 2 after the boundary term and after the second pass, and the start tape of the round of n = 5.
5. (long) The true round of n = 4 from the blank tape: the same four points, and
   (P2 - 1) - 2 (P1 - 1) = 6 tau(4) = -8832, with tau computed from the product q prod (1 - q^k)^24.
"""
import itertools
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REAL = dict(x=23, y=12, c2=6)
SMALL = dict(x=1, y=3, c2=1)


# ---------------------------------------------------------------- the table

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
            if c in ('HALT', '-'):
                if c == 'HALT':
                    halts.add((i, b))
                table.append(None)
            else:
                w, d, nxt = c.split()
                assert w in '01' and d in 'LR', c
                table.append((int(w), 1 if d == 'R' else -1, idx[nxt]))
    return names, idx, table, halts


# ---------------------------------------------------------------- tapes as runs

def push(stack, sym, n):
    if stack:
        if stack[-1][0] == sym:
            stack[-1][1] += n
        else:
            stack.append([sym, n])
    elif sym:                                   # an empty stack is the blank rest of the tape
        stack.append([sym, n])


def pop1(stack):
    if not stack:
        return 0
    top = stack[-1]
    if top[1] == 1:
        stack.pop()
    else:
        top[1] -= 1
    return top[0]


class RunTape:
    """`left`: the runs left of the head; `right`: the runs from the head cell on. The nearest run is last."""

    def __init__(self, bits=(), head=0):
        self.left, self.right = [], []
        for b in bits[:head]:
            push(self.left, b, 1)
        for b in reversed(bits[head:]):
            push(self.right, b, 1)

    def sym(self):
        return self.right[-1][0] if self.right else 0

    def runs(self):
        """(runs from the first 1 to the last 1, offset of the head from the first 1)."""
        out = [list(r) for r in self.left]
        for r in reversed(self.right):
            if out and out[-1][0] == r[0]:
                out[-1][1] += r[1]
            else:
                out.append(list(r))
        head = sum(r[1] for r in self.left)
        if out and out[0][0] == 0:
            head -= out[0][1]
            out.pop(0)
        if out and out[-1][0] == 0:
            out.pop()
        return [tuple(r) for r in out], head

    def ones(self):
        return [n for s, n in self.runs()[0] if s == 1]


def run_fast(table, T, s, hooks=(), skip=False, maxsteps=10 ** 18):
    """Returns (reason, state, steps): 'hook' (before the cell is executed), 'undef', 'away' or 'max'."""
    left, right = T.left, T.right
    steps = 0
    while steps < maxsteps:
        b = right[-1][0] if right else 0
        if not skip and (s, b) in hooks:
            return 'hook', s, steps
        skip = False
        c = table[2 * s + b]
        if c is None:
            return 'undef', s, steps
        w, d, s2 = c
        if d == 1:
            if s2 == s:                         # the whole run under the head, at once
                if not right:
                    return 'away', s, steps
                n = right.pop()[1]
                push(left, w, n)
                steps += n
            else:
                pop1(right)
                push(left, w, 1)
                steps += 1
        else:
            if s2 == s and left and left[-1][0] == b:
                n = left.pop()[1]               # the head cell and the whole run left of it
                pop1(right)
                push(right, w, n + 1)
                steps += n + 1
            elif s2 == s and not left and b == 0:
                return 'away', s, steps
            else:
                pop1(right)
                push(right, w, 1)
                steps += 1
            push(right, pop1(left), 1)
        s = s2
    return 'max', s, steps


def run_plain(table, tape, s, h, nsteps):
    for _ in range(nsteps):
        c = table[2 * s + tape[h]]
        if c is None:
            return 'undef', s, h
        tape[h] = c[0]
        h += c[1]
        s = c[2]
    return 'max', s, h


def runs_of_bits(bits, head):
    """The same form as RunTape.runs() for a list of cells and a head index."""
    first = next(i for i, b in enumerate(bits) if b)
    last = max(i for i, b in enumerate(bits) if b)
    return [(k, len(list(g))) for k, g in itertools.groupby(bits[first:last + 1])], head - first


# ---------------------------------------------------------------- the tape of a round

def build(n, form, frames=None, pairs=None, c=SMALL, piles=(1,)):
    """The blocks of a round, from left to right (README.md, "How the machine works").
    form 'P': the start of a round; form 'N' with frames='B': the tape at the comparison of the piles."""
    B, pos = [], {}

    def put(name, bits):
        pos[name] = len(B)
        B.extend(bits)
    put('wall', [1, 0, 1, 1]); put('', [0])
    put('E', [1, 1, 0, 1]); put('', [0])
    put('X', [1] * c['x'] + [0] + [1] * c['y']); put('a', [0])
    if frames == 'B':
        put('lone', [1]); put('c1', [0]); put('F1', [1] * (n - 1) + [0, 1])
        pos['h1'] = pos['F1'] + n - 1
    else:
        j, m = n - 1, 1
        put('F2', [1] * (j - 1) + [0, 1]); put('', [0])
        put('F1', [1] * (m - 1) + [0, 1])
    put('Fs', [0]); put('t', [1, 1]); put('q', [1 if form == 'P' else 0]); put('', [1])
    put('N1H', [0]); put('N1R', [1] * (n - 1)); put('N1s', [0])
    put('N2', [1] * c['c2'] + [0] + [1] * (n - 1)); put('s1', [0])
    for k in (1, 2):
        if k == 2:
            put('s2', [0 if form == 'P' else 1])
        if form == 'N':
            put('Q%d' % k, [1, 0] + [1] * (n - 1) + [0, 1])
        else:
            a, b = pairs[k - 1]
            put('Q%d' % k, [1] * (a - 1) + [0, 1, 0] + [1] * (b - 1) + [0, 1])
    for i, p in enumerate(piles):
        put('sep%d' % (i + 1), [0]); put('ph%d' % (i + 1), [0]); put('pile%d' % (i + 1), [1] * p)
    return B, pos


def start_tape(n, c):
    return build(n, 'P', pairs=((n - 1, 1), (n - 1, 1)), c=c)[0]


def sigma(n):
    return sum(d for d in range(1, n + 1) if n % d == 0)


def wanted(n, c):
    Tb, Ts, RP = 3 * (c['x'] + 1), 2 * (c['y'] + 1), 5 * (c['c2'] + 1)
    U0 = sum(sigma(m) * sigma(n - m) for m in range(1, n))
    U2 = sum((m * (n - m)) ** 2 * sigma(m) * sigma(n - m) for m in range(1, n))
    p1 = 1 + Tb * RP * U2
    pb = 1 + Ts * 3 * n ** 4 * sigma(n)
    return p1, pb, pb + Tb * 3 * n ** 4 * U0


def tau(n):
    """Ramanujan's tau from q * prod (1 - q^k)^24, by multiplying out."""
    poly = [1] + [0] * n
    for k in range(1, n + 1):
        for _ in range(24):
            for i in range(n, k - 1, -1):
                poly[i] -= poly[i - k]
    return poly[n - 1]


# ---------------------------------------------------------------- the checks

def check_startup(names, idx, table):
    size = 4000
    tape = bytearray(size)
    reason, s, h = run_plain(table, tape, 0, size // 2, 910)
    got = runs_of_bits(list(tape), h)
    want = runs_of_bits(start_tape(4, REAL), 1)
    ok = reason == 'max' and s == idx['z0'] and got == want
    print('1. start-up: after 910 steps the state is %s; the tape is the start of the round of n = 4: %s' % (
        names[s], ok))
    return ok


def check_simulators(names, idx, table):
    T = RunTape()
    reason, s, steps = run_fast(table, T, 0, maxsteps=20 * 10 ** 6)
    size = 1 << 16
    tape = bytearray(size)
    r2, s2, h = run_plain(table, tape, 0, size // 2, steps)
    ok = reason == 'max' and r2 == 'max' and s == s2 and T.runs() == runs_of_bits(list(tape), h)
    print('2. the two simulators after %d steps from the blank tape: same state, head and tape: %s' % (steps, ok))
    return ok


def check_compare(names, idx, table, halts):
    c = SMALL
    bad = nhalt = count = 0
    z0 = {(idx['z0'], 0), (idx['z0'], 1)}
    for n in (4, 5):
        for A in range(1, 8):
            for Bp in range(1, 18, 2):
                Bt, pos = build(n, 'N', frames='B', c=c, piles=(A, Bp))
                Bt[pos['q']] = 1
                Bt[pos['h1']] = 1
                Bt[pos['a'] - 1] = 0
                T = RunTape(Bt, pos['a'])
                reason, s, steps = run_fast(table, T, idx['d0'], hooks=z0, maxsteps=10 ** 8)
                count += 1
                if Bp - 1 == 2 * (A - 1):
                    ok = reason == 'undef' and (s, T.sym()) in halts
                    nhalt += 1
                else:
                    ok = reason == 'hook' and T.runs() == runs_of_bits(start_tape(n + 1, dict(c, y=c['y'] + 2)), 1)
                bad += not ok
    print('3. %d made-up comparisons: %d must halt, the others must give the next start tape; wrong: %d' % (
        count, nhalt, bad))
    return bad == 0


def check_round(names, idx, table, c, n, T, s, label):
    """One round from the start tape of n (state z0 on the wall's 0). Returns (ok, state)."""
    t0 = time.time()
    nf = {(idx['nf'], 0), (idx['nf'], 1)}
    z0 = {(idx['z0'], 0), (idx['z0'], 1)}
    p1, pb, p2 = wanted(n, c)
    total = 0
    reason, s, st = run_fast(table, T, s, hooks=nf, skip=True)
    total += st
    ok1 = reason == 'hook' and T.sym() == 1 and T.ones()[-1] == p1
    reason, s, st = run_fast(table, T, s, hooks={(idx['gb'], 0)}, skip=True)
    total += st
    ok2 = reason == 'hook' and T.ones()[-2:] == [p1, pb]
    reason, s, st = run_fast(table, T, s, hooks=nf, skip=True)
    total += st
    ok3 = reason == 'hook' and T.sym() == 0 and T.ones()[-2:] == [p1, p2]
    reason, s, st = run_fast(table, T, s, hooks={(idx['ma'], 0)}, skip=True)
    total += st
    reason, s, st = run_fast(table, T, s, hooks=z0, skip=True)
    total += st
    ok4 = reason == 'hook' and T.runs() == runs_of_bits(start_tape(n + 1, dict(c, y=c['y'] + 4)), 1)
    print('%s round of n = %d: pile 1 = %d: %s; pile 2 after the boundary term = %d: %s; pile 2 = %d: %s;' % (
        label, n, p1, ok1, pb, ok2, p2, ok3))
    print('   start tape of the round of n = %d: %s; (P2 - 1) - 2 (P1 - 1) = %d; %d steps, %.0f s' % (
        n + 1, ok4, (p2 - 1) - 2 * (p1 - 1), total, time.time() - t0), flush=True)
    return ok1 and ok2 and ok3 and ok4, s


def main():
    long_run = len(sys.argv) > 1 and sys.argv[1] == 'long'
    names, idx, table, halts = read_table(os.path.join(HERE, 'lehmertau133.txt'))
    undefined = sorted((names[i // 2], i % 2) for i, c in enumerate(table) if c is None)
    print('%d states, start state %s, undefined cells %s' % (len(names), names[0], undefined))
    ok = len(names) == 133 and len(halts) == 1 and len(undefined) == 1
    ok = check_startup(names, idx, table) and ok
    ok = check_simulators(names, idx, table) and ok
    ok = check_compare(names, idx, table, halts) and ok
    T = RunTape(start_tape(4, SMALL), 1)
    ok = check_round(names, idx, table, SMALL, 4, T, idx['z0'], '4. made-up (x = 1, y = 3, c2 = 1)')[0] and ok
    if long_run:
        T = RunTape()
        reason, s, steps = run_fast(table, T, 0, maxsteps=910)
        good = steps == 910 and s == idx['z0'] and T.runs() == runs_of_bits(start_tape(4, REAL), 1)
        print('5. blank tape, run simulator: the start of the round of n = 4 after %d steps: %s' % (steps, good))
        r, s = check_round(names, idx, table, REAL, 4, T, s, '   true')
        p1, pb, p2 = wanted(4, REAL)
        t = (p2 - 1) - 2 * (p1 - 1) == 6 * tau(4)
        print('   6 tau(4) = %d from the product formula: %s' % (6 * tau(4), t))
        ok = ok and good and r and t
    print('RESULT:', 'all checks pass' if ok else 'FAILED')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
