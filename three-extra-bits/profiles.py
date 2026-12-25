"""Finite column rule from the paper. Exhaustive search is for tiny inputs."""
from itertools import accumulate, combinations
from operator import xor


def covers(column, x, y, k):
    times, start, end = column
    return (start <= x and end >= y
            and not any(x-k < t <= x or y < t <= y+k for t in times)
            and sum(x < t <= y for t in times) % 2 == 1)


def cost(columns, k, m):
    return max(len(columns) - k,
               max(sum(a <= x for _, a, _ in columns) - x
                   for x in range(m + 1)),
               max(sum(b >= y for _, _, b in columns) + y - m
                   for y in range(m + 1)))


def construct(columns, k, m):
    """Return binary words using k+cost coordinates for a given cover."""
    q = len(columns)
    c = cost(columns, k, m)
    ids = range(q)
    left = sorted(ids, key=lambda j: columns[j][1])[c:]
    right = sorted(ids, key=lambda j: -columns[j][2])[c:]
    fill = list(range(q, k + c))
    center = [0] * m
    for j, (times, _, _) in enumerate(columns):
        for t in times:
            center[t - 1] |= 1 << j
    steps = ([1 << j for j in left + fill] + center
             + [1 << j for j in fill + right[::-1]])
    return list(accumulate([0] + steps, xor))


def candidates(k, m):
    for size in range(1, 2 + (m - 1) // (k + 1)):
        for s in combinations(range(1, m + 1), size):
            if all(j - i > k for i, j in zip(s, s[1:])):
                for a in range(s[0]):
                    for b in range(s[-1], m + 1):
                        yield s, a, b


def find_cover(k, m, d):
    """Decide D_k(m) <= d for positive inputs. Return a cover or None."""
    pairs = list(combinations(range(m + 1), 2))
    options = {p: [] for p in pairs}
    for col in candidates(k, m):
        hit = frozenset((x, y) for x, y in pairs if covers(col, x, y, k))
        for p in hit:
            options[p].append((col, hit))

    def visit(chosen, remaining):
        if not remaining:
            return chosen
        p = min(remaining, key=lambda z: (len(options[z]), z))
        for col, hit in options[p]:
            more = chosen + [col]
            if cost(more, k, m) <= d:
                result = visit(more, remaining - hit)
                if result is not None:
                    return result
        return None

    return visit([], set(pairs))
