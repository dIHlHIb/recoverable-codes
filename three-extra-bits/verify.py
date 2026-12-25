"""Reproduce the eight exact maxima. Python 3.10+, standard library only."""

from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SIZES = dict(enumerate((28, 29, 32, 34, 36, 38, 40, 43), 5))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def decoder(words, n, k):
    """All resolutions of all intervals. Bit i of a mask permits output i."""
    length = len(words)
    possible = [(1 << length) - 1] * (1 << n)
    incidences = 0
    for lo, first in enumerate(words):
        require(0 <= first < 1 << n, "word outside cube")
        free = 0
        for hi in range(lo, min(lo + k + 1, length)):
            free |= first ^ words[hi]
            resolutions = [first & ~free]
            for bit in range(n):
                if free & (1 << bit):
                    resolutions += [v | (1 << bit) for v in resolutions]
            incidences += len(resolutions)
            allowed = (1 << (hi + 1)) - (1 << lo)
            for v in resolutions:
                possible[v] &= allowed
                if possible[v] == 0:
                    return None
    return incidences, [mask.bit_length() - 1 for mask in possible]


def lower(k, size, digits):
    words = [0]
    for c in digits:
        words.append(words[-1] ^ (1 << int(c, 16)))
    require(len(words) == size, "wrong length")
    result = decoder(words, k + 3, k)
    require(result is not None, "decoder conflict")
    visits, answers = result
    require(all(answers[w] == i for i, w in enumerate(words)), "inverse")
    return visits


class Cliques:
    """Look up an incompatible set. Every successful lookup is checked directly."""

    def __init__(self, m, k, sets):
        self.k = k
        self.sets = sets
        self.used = set()
        self.all_ids = (1 << len(sets)) - 1
        # Bit t in both[i][j] means set number t contains cuts i and j.
        # Pairs at distance <= k are already incompatible.
        both = [[bytearray((len(sets) + 7) // 8) for _ in range(m + 1)]
                for _ in range(m + 1)]
        for t, cuts in enumerate(sets):
            require(len(cuts) == k + 4 and tuple(sorted(set(cuts))) == cuts
                    and 1 <= cuts[0] and cuts[-1] <= m, "invalid set of cuts")
            for i, j in combinations(cuts, 2):
                if j > i + k:
                    both[i][j][t // 8] |= 1 << (t % 8)
        self.both = [[int.from_bytes(v, "little") for v in row] for row in both]

    def excludes(self, left, right):
        k = self.k
        ids = self.all_ids
        # Discard any set with a pair that could still share a bit.
        for i in range(1, len(left) - k - 1):
            for j in range(right[i] + k + 1, len(left)):
                if i + k <= left[j]:
                    ids &= ~self.both[i][j]
                    if not ids:
                        return False
        if not ids:
            return False
        cuts = self.sets[(ids & -ids).bit_length() - 1]
        require(all(i > left[j] - k or j <= right[i] + k
                    for i, j in combinations(cuts, 2)), "unproved conflict")
        self.used.add(cuts)
        return True


def upper(k, size, cliques):
    """Return counts of expanded states and the two kinds of rejected children."""
    m = size - 2 * k  # size + 1 values in the putative longer list
    # Adjacent tests force rectangles [h-1,h) x [h,h] for every cut.
    left = [h - 1 for h in range(m + 1)]  # cut zero unused
    right = list(range(m + 1))
    rows = [1] * m + [0]
    cols = [0] + [1] * m
    pairs = [(x, x + g) for g in range(min(m, 2 * k + 2), 1, -1)
             for x in range(m + 1 - g)]
    counts = [0, 0, 0]

    def visit(start):
        for idx in range(start, len(pairs)):
            x, y = pairs[idx]
            if not any(left[i] <= x and right[i] >= y
                       for i in range(x + 1, y + 1)):
                break
        else:
            raise ValueError(f"unexcluded branch at k={k}: {left}, {right}")
        counts[0] += 1
        for h in range(x + 1, y + 1):
            a, b = left[h], right[h]
            new_a, new_b = min(x, a), max(y, b)
            # These slices are precisely the newly charged rows and columns.
            if 3 in rows[new_a:a] or 3 in cols[b + 1:new_b + 1]:
                counts[1] += 1
                continue
            left[h], right[h] = new_a, new_b
            if cliques.excludes(left, right):
                counts[2] += 1
            else:
                for i in range(new_a, a):
                    rows[i] += 1
                for i in range(b + 1, new_b + 1):
                    cols[i] += 1
                visit(idx + 1)  # enlarging rectangles keeps all earlier pairs
                for i in range(new_a, a):
                    rows[i] -= 1
                for i in range(b + 1, new_b + 1):
                    cols[i] -= 1
            left[h], right[h] = a, b

    visit(0)
    return counts


def generate():
    """Search all (k+4)-subsets and print only the ones actually used."""
    for k, size in SIZES.items():
        m = size - 2 * k
        index = Cliques(m, k, list(combinations(range(1, m + 1), k + 4)))
        upper(k, size, index)
        for cuts in sorted(index.used):
            print(k, *cuts)


def verify():
    pool = {k: [] for k in SIZES}
    for line in (HERE / "upper.txt").read_text(encoding="ascii").splitlines():
        k, *cuts = map(int, line.split())
        pool[k].append(tuple(cuts))
    walks = (HERE / "walks.txt").read_text(encoding="ascii").splitlines()
    require(len(walks) == len(SIZES), "missing or extra rows")
    print(" k   M   incidences   expanded   budget   clique   sets")
    for (k, size), line in zip(SIZES.items(), walks):
        key, length, digits = line.split()
        require((int(key), int(length)) == (k, size), "wrong row")
        visits = lower(k, size, digits)
        index = Cliques(size - 2 * k, k, pool[k])
        states, capacity, conflict = upper(k, size, index)
        require(len(index.used) == len(pool[k]), "unused or duplicate set")
        print(f"{k:2}  {size:2}   {visits:10}   {states:8}   {capacity:6}"
              f"   {conflict:6}   {len(index.used):4}")


if __name__ == "__main__":
    if sys.argv[1:] == ["--generate"]:
        generate()
    elif not sys.argv[1:]:
        verify()
        from tests import run
        run()
    else:
        raise SystemExit("usage: python3 -B verify.py [--generate]")
