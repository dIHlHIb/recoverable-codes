"""Small examples and adversarial checks, separate from the certificate proof."""
from itertools import combinations
from math import comb

from profiles import construct, cost, covers, find_cover
from verify import Cliques, HERE, decoder, lower, require, upper


def short_witnesses(lists, k, m):
    """Record all cuts uniquely witnessing each short central pair."""
    result = set()
    for x, y in combinations(range(m + 1), 2):
        if y - x <= 2*k + 2:
            for times in lists:
                inside = [h for h in times if x-k < h <= y+k]
                if len(inside) == 1 and x < inside[0] <= y:
                    result.add((x, y, inside[0]))
    return result


def check_splices(lists, k, m):
    before = short_witnesses(lists, k, m)
    for h in range(1-k, m+k+1):
        owners = [j for j, times in enumerate(lists) if h in times]
        require(owners, "empty step")
        while len(owners) > 1:
            i, j = owners.pop(), owners[-1]
            rows = [lists[i], lists[j]]
            pre = sorted(([t for t in row if t < h] for row in rows),
                         key=lambda p: p[-1] if p else -k)
            post = sorted(([t for t in row if t > h] for row in rows),
                          key=lambda p: p[0] if p else m+k+1)
            lists[i] = pre[1] + post[0]
            lists[j] = pre[0] + [h] + post[1]
    require(before <= short_witnesses(lists, k, m), "lost short witness")
    require(all(t-s > k for row in lists for s, t in zip(row, row[1:])),
            "lost spacing")


def examine(words, n, k):
    """Normalize an arbitrary valid small list, then rebuild from profiles."""
    m = len(words) - 1 - 2*k
    if m < 1:
        return 0, 0
    masks = [u ^ v for u, v in zip(words, words[1:])]
    columns = []
    erased = 0
    lists = []
    for j in range(n):
        times = []
        for t, mask in enumerate(masks, 1 - k):
            if mask >> j & 1:
                if times and t - times[-1] <= k:
                    times.pop()
                    erased += 1
                else:
                    times.append(t)
        lists.append(times)
        s = tuple(t for t in times if 1 <= t <= m)
        if s:
            a = max((t + k for t in times if t <= 0), default=0)
            b = min((t - k - 1 for t in times if t > m), default=m)
            columns.append((s, a, b))
    check_splices(lists, k, m)
    require(cost(columns, k, m) <= n - k, "excessive cost")
    for x, y in combinations(range(m + 1), 2):
        require(any(covers(c, x, y, k) for c in columns), "uncovered pair")
    rebuilt = construct(columns, k, m)
    require(len(rebuilt) == len(words) and decoder(rebuilt, n, k), "rebuild")
    return int(any(z.bit_count() > 1 for z in masks)), erased


def tiny_cube(n, k):
    # XOR by the first word is a cube automorphism. No other symmetry used.
    total = multi = erased = 0

    def visit(words):
        nonlocal total, multi, erased
        total += 1
        v, w = examine(words, n, k)
        multi += v
        erased += w
        best = len(words)
        for other in range(1 << n):
            if other not in words:
                trial = words + [other]
                if decoder(trial, n, k):
                    best = max(best, visit(trial))
        return best

    maximum = visit([0])
    print(f"n={n} k={k}: {total} lists starting at 0, maximum {maximum}, "
          f"{multi} multi-bit lists with m>=1, {erased} cancellations")
    return maximum


def boundary(d, k, loss):
    """Build pruned trees from binary leaf addresses. Test actual facing windows."""
    T = comb(2*d, d)

    def leaves(a, b, prefix=""):
        if min(a, b) == 0:
            yield prefix
        else:
            yield from leaves(a-1, b, prefix+"0")
            yield from leaves(a, b-1, prefix+"1")

    paths = list(leaves(d, d))
    for cut in ((), (2*d,), (T-d, d))[loss]:
        u, v = paths[cut-1:cut+1]
        require(u[:-1] == v[:-1] and u[-1]+v[-1] == "01", "non-siblings")
        paths[cut-1:cut+1] = [u[:-1]]
    m = len(paths) - 1
    require(m == T-1-loss, "tree size")
    nodes = {}
    for i, path in enumerate(paths):
        for depth in range(len(path)):
            nodes.setdefault(path[:depth], []).append(i)
    interval = {}
    for prefix, indices in nodes.items():
        cut = next(i for i in indices if paths[i][len(prefix)] == "1")
        interval[cut] = (min(indices), max(indices))
    r = max(0, m-k-d)
    ids = (list(range(1, r+1)) if loss < 2 else
           list(range(1, d)) + list(range(d+1, r+2)))
    targets = ids if loss < 2 else ids[::-1]
    chains = {i: (i,) for i in interval}
    for i, h in zip(ids, targets):
        j = m+1-h
        require(i+k <= interval[j][0] and j > interval[i][1]+k, "invalid link")
        chains[i] += chains.pop(j)
    cols = [(s, interval[s[0]][0], interval[s[-1]][1]) for s in chains.values()]
    require(cost(cols, k, m) <= d, "boundary cost")
    words = construct(cols, k, m)
    require(len(words) == 2*k+T-loss, "boundary length")
    fixed_left, fixed_right = [], []
    for i, w in enumerate(words):
        def fixed(block):
            varied = 0
            for z in block:
                varied |= w ^ z
            return ~varied
        fixed_left.append(fixed(words[max(0, i-k):i+1]))
        fixed_right.append(fixed(words[i:i+k+1]))
    for x, y in combinations(range(len(words)), 2):
        require((words[x] ^ words[y]) & fixed_left[x] & fixed_right[y],
                "unseparated boundary windows")


def must_reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise ValueError("invalid input accepted")


def run():
    for n, k, maximum in [(3, 1, 8), (3, 2, 6), (4, 2, 10)]:
        require(tiny_cube(n, k) == maximum, "tiny maximum")
    for k in (1, 2):
        for d in (1, 2):
            for m in range(1, 7):
                cols = find_cover(k, m, d)
                require((cols is not None) == (m < comb(2*d, d)), "tiny rule")
                if cols:
                    words = construct(cols, k, m)
                    require(len(words) == 2*k+m+1 and decoder(words, k+d, k),
                            "profile witness")
    # Central pair (0,5) in an eight-word list requires three changes.
    triple = [((1, 3, 5), 0, 5), ((2,), 0, 4), ((4,), 1, 5)]
    require([c for c in triple if covers(c, 0, 5, 1)] == triple[:1], "parity")
    require(decoder(construct(triple, 1, 5), 3, 1), "triple walk")
    print("24 small profile decisions and triple-change example passed")
    for d in (3, 4, 5):
        K = comb(2*d, d) - 1 - 2*d
        for k in (K, K+1, K+d+1):
            boundary(d, k, 0)
        if d >= 4:
            for k in range(K-d, K):
                boundary(d, k, 1 if k == K-1 else 2)
    print("18 boundary constructions passed")
    for row in (HERE / "walks.txt").read_text(encoding="ascii").splitlines():
        k, size, digits = row.split()
        must_reject(lower, int(k), int(size), digits[0] + digits[0] + digits[2:])
    must_reject(upper, 12, 43, Cliques(19, 12, []))
    must_reject(Cliques, 19, 12, [(1,) * 16])
    print("10 corrupted or incomplete inputs rejected")
