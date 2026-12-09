"""check.py TABLE C0: tests of a Riesel table by simulation. A test, not a proof.

    python check.py riesel37.txt 254598
    python check.py riesel38.txt 254600

A TEST ENTRY (k, n, c) is this tape, with the machine in state Q on the 0 between the two blocks and nothing
else on the tape:

    counter(c)  0  1^k  0  1^(k * 2^n)

counter(c) is c in binary, 18 bits in 24 cells. From the right: bits 0 and 1, then, for each three further
bits, a marker cell 1 and the three bits to its left (the last group has one bit).

THE RULE. A round that starts at the entry (k, n, c) must end like this:

    (k, n) = (1, 1)                  the entry (3, 1, c - 1)     k = 1 is passed, see README.md
    k * 2^n - 1 is composite         the entry (k, n + 1, c)
    k * 2^n - 1 is prime, c >= 1     the entry (k + 2, 1, c - 1)
    k * 2^n - 1 is prime, c = 0      the machine halts

If the first entry is (1, 1, C0) and the rule holds for every round, the machine halts if and only if every
odd k from 3 to 2 * C0 + 1 has an n >= 1 with k * 2^n - 1 prime.

What this script runs:
  1. Blank tape. The machine must reach the entry (1, 1, C0), and each of the next entries must be the one
     the rule gives (the whole tape is compared).
  2. Planted rounds. The script writes an entry tape itself, runs the machine from it and compares the
     result with the rule:
       a. k = 3, n = 1 (5 is prime) for every counter value c from C0 down to 0;
       b. every odd k up to 25 with n = 1 .. 4, with c = 0 and with the counter value the real run has at
          that k (and five more values of c for the short rounds).
  3. The odd k below 509203 that the machine does not test: the least n with k * 2^n - 1 prime, by trial
     division.

Not covered: rounds with large k. One round for k near 500000 is far too long to simulate.
"""
import sys

G, A, NBITS = 3, 2, 18          # group size, plain low bits, counter bits
LIMIT = 509203
LEFT = 64                       # blank cells kept left of everything


def is_prime(m):
    if m < 2:
        return False
    d = 2
    while d * d <= m:
        if m % d == 0:
            return False
        d += 1
    return True


def load(path):
    """the table as a list: cell (state s, symbol b) at index 2 * s + b, as (write, move, next state) or None"""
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
    return table, index


def counter_cells(c):
    assert 0 <= c < 2 ** NBITS
    bits = [(c >> i) & 1 for i in range(NBITS)]
    right = bits[:A]                                 # from the right
    for i in range(A, NBITS, G):
        right.append(1)                              # marker
        right.extend(bits[i:i + G])
    return right[::-1]


NC = len(counter_cells(0))                           # 24


def entry_tape(k, n, c):
    """(tape, head): the entry (k, n, c), the counter's first cell at index LEFT"""
    return [0] * LEFT + counter_cells(c) + [0] + [1] * k + [0] + [1] * (k * 2 ** n), LEFT + NC + 1 + k


def same(t1, t2):
    """equal tapes, zeros at the right end ignored"""
    a, b = len(t1), len(t2)
    while a and t1[a - 1] == 0:
        a -= 1
    while b and t2[b - 1] == 0:
        b -= 1
    return a == b and t1[:a] == t2[:b]


def run(table, q, tape, head, state, cap):
    """run until the machine halts ('halt'), is in state Q on a 0 after at least one step ('entry'), or has
    made cap steps ('cap'). Returns (what, head, state, steps)."""
    steps = 0
    q0 = 2 * q
    while steps < cap:
        i = 2 * state + tape[head]
        if i == q0 and steps:
            return 'entry', head, state, steps
        r = table[i]
        if r is None:
            return 'halt', head, state, steps
        tape[head] = r[0]
        head += r[1]
        state = r[2]
        steps += 1
        if head == len(tape):
            tape.extend([0] * 1024)
        assert head >= 0, 'the head left the tape on the left'
    return 'cap', head, state, steps


def rule(k, n, c):
    """the entry that must follow (k, n, c), or None = the machine must halt"""
    if (k, n) == (1, 1):
        return (3, 1, c - 1)
    if not is_prime(k * 2 ** n - 1):
        return (k, n + 1, c)
    return (k + 2, 1, c - 1) if c >= 1 else None


def blank_run(table, q, c0, entries, cap=10 ** 9):
    tape, head, state, total, seen, seed_reads, first = [0] * 4096, 2048, 0, 0, [], 0, 0
    want, shift = (1, 1, c0), None
    while len(seen) < entries:
        what, head, state, steps = run(table, q, tape, head, state, cap - total)
        total += steps
        if what != 'entry':
            return 'FAIL: %s after %d steps, before entry %d' % (what, total, len(seen) + 1)
        if shift is None:                            # the first entry fixes where the counter is
            exp, h = entry_tape(*want)
            sh = head - h
            if sh < 0 or not same(tape[sh:], exp):
                seed_reads += 1                      # a step of the start-up that reads (Q, 0)
                if seed_reads > 8:
                    return 'FAIL: the entry (1, 1, %d) is not reached' % c0
                i = 2 * state + tape[head]           # make this one step by hand, then go on
                r = table[i]
                tape[head], head, state = r[0], head + r[1], r[2]
                total += 1
                assert 0 <= head < len(tape)
                continue
            if any(tape[:sh + LEFT]):
                return 'FAIL: cells left of the counter are not blank at the first entry'
            shift, first = sh, total
        else:
            exp, h = entry_tape(*want)
            if head - h != shift or not same(tape[shift:], exp) or any(tape[:shift + LEFT]):
                return 'FAIL: entry %d is not %s (after %d steps)' % (len(seen) + 1, want, total)
        seen.append(want)
        want = rule(*want)
    return 'ok: the entry (1, 1, %d) after %d steps (%d earlier read(s) of (Q, 0)); %d entries in all, the last is (k, n, c) = %s, %d steps' % (
        c0, first, seed_reads, len(seen), seen[-1], total)


def round_ok(table, q, k, n, c, cap=10 ** 8):
    tape, head = entry_tape(k, n, c)
    what, head, state, steps = run(table, q, tape, head, q, cap)
    want = rule(k, n, c)
    if want is None:
        return what == 'halt', steps
    exp, h = entry_tape(*want)
    return what == 'entry' and head == h and same(tape, exp), steps


def main():
    path, c0 = sys.argv[1], int(sys.argv[2])
    table, index = load(path)
    q = index['Q']
    states = len(table) // 2
    print('%s: %d states, %d defined cells, undefined: %s' % (
        path, states, sum(c is not None for c in table),
        ', '.join('(%s, %d)' % (name, b) for name, s in index.items() for b in (0, 1) if table[2 * s + b] is None)))
    fails = 0

    res = blank_run(table, q, c0, 30)
    fails += not res.startswith('ok')
    print('1. blank tape:', res)

    bad, total, first = 0, 0, None
    for c in range(c0, -1, -1):
        ok, steps = round_ok(table, q, 3, 1, c)
        total += steps
        if not ok:
            bad += 1
            first = first if first is not None else c
    fails += bad
    print('2a. rounds (3, 1, c) for c = %d .. 0 (c = 0: the halt): %d rounds, %d bad%s, %d steps' % (
        c0, c0 + 1, bad, '' if first is None else ' (first: c = %d)' % first, total))

    bad, rounds, total, first = 0, 0, 0, None
    for k in range(1, 26, 2):
        for n in range(1, 5):
            real = c0 - (k - 1) // 2                 # the counter of the real run at this k
            for c in sorted({0, real} | ({1, 2, 7, 8, 2 ** 17} if k * 2 ** n <= 64 else set())):
                if (k, n) == (1, 1) and c == 0:
                    continue                         # not a tape of the real run
                ok, steps = round_ok(table, q, k, n, c)
                rounds += 1
                total += steps
                if not ok:
                    bad += 1
                    first = first or (k, n, c)
    fails += bad
    print('2b. rounds (k, n, c) for odd k <= 25, n <= 4: %d rounds, %d bad%s, %d steps' % (
        rounds, bad, '' if first is None else ' (first: %s)' % (first,), total))

    print('3. the machine tests odd k = 3 .. %d. Not tested by the machine:' % (2 * c0 + 1))
    fails += 2 * c0 + 1 > LIMIT - 2
    for k in [1] + list(range(2 * c0 + 3, LIMIT, 2)):
        n = next((n for n in range(1, 65) if is_prime(k * 2 ** n - 1)), None)
        fails += n is None
        print('   k = %d: ' % k + ('no prime with n <= 64' if n is None else '%d * 2^%d - 1 = %d, prime' % (k, n, k * 2 ** n - 1)))
    print('RESULT:', 'all checks pass' if fails == 0 else 'FAILED')
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()
