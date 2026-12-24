"""Enumerate the internal coordinate identifications of neighboring exact blocks.
Use letters for changed coordinates. No word generation. Local isolation
and both extreme crossing faces are tested. Count over all partial bijections.
"""
def orders(n, prefix=()):
    if len(prefix)==n:
        yield prefix
        return
    for letter in range(n):
        if letter not in prefix:
            yield from orders(n,prefix+(letter,))
    fresh=n+sum(a>=n for a in prefix)
    yield from orders(n,prefix+(fresh,))

def witness(schedule,k,left,right):
    # disjoint windows ending at left and starting at right
    L=schedule[max(0,left-k):left]
    R=schedule[right:right+k]
    mid=schedule[left:right]
    return any(mid.count(v)%2 and v not in L and v not in R for v in mid)

for k in range(1,7):
    A=tuple(range(k))
    count=eligible=covered=0
    for B in orders(k):
        count+=1
        seq=A+(-1,)+B
        if any(x in seq[i+1:i+k+1] for i,x in enumerate(seq)):continue
        eligible+=1
        def contained(t):
            # Cut t removes t transitions from A and takes t-1 of B.
            # A side must leave every fresh B-letter fixed, and vice versa.
            return set(B[:t-1])<=set(A) and set(A[t:])<=set(B)
        if not contained(1) or not contained(k):continue
        covered+=1
        if k>=2:
            assert A==B
            assert all(contained(t) for t in range(1,k+1))
    if k>=2:assert covered==1
    # Distinct bridges are allowed. Across two flips of the middle block
    # each potential separating coordinate reappears inside a full window.
    triple=A+(-1,)+A+(-2,)+A
    if k>=2:
        assert not witness(triple,k,k+1,k+3)
    pair=A+(-1,)+A
    assert all(witness(pair,k,i,j) for i in range(len(pair)) for j in range(i+1,len(pair)+1))
    print(k,count,eligible,covered,flush=True)
