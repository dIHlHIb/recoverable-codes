"""Independent unrestricted search by appending binary words. Integer masks
encode explicit resolutions. Identify permutable equal columns only.
"""
from functools import lru_cache
from math import comb
def check(seq,n,k):
    d=n-k
    assert len(seq)<=2*k+comb(2*d,d)
    left=[]
    for i in range(k,len(seq)-k):
        ones=lambda t: {(j,(t>>j)&1) for j in range(n)}
        A=set.intersection(*(ones(t) for t in seq[i-k:i+1]))
        B=set.intersection(*(ones(~t) for t in seq[i:i+k+1]))
        assert len(A)<=d and len(B)<=d and not A&B
        assert all(S&B for S in left)
        left.append(A)
def run(k,n,budget):
    M=3*(k+1);U=1<<n
    @lru_cache(None)
    def cube(value,free):
        return sum(1<<i for i in range(U) if not ((i^value)&~free))
    nodes=[0]*(M+1); complete=True
    def dfs(seq,required,used,seen):
        nonlocal complete
        if sum(nodes)>=budget:
            complete=False
            return
        i=len(seq)
        check(seq,n,k)
        nodes[i]+=1
        if i==M:
            if k>=2:assert seen.bit_count()>=13*(1<<(k-2))
            return
        equal=[j for j in range(1,n) if all(((w>>j)^(w>>(j-1)))&1==0 for w in seq)]
        for v in range(U):
            if not complete:return
            if used>>v&1 or any((v>>(j-1))&3==2 for j in equal):continue
            free=0;add=0
            for a in range(i,max(-1,i-k-1),-1):
                if a<i:free|=v^seq[a]
                face=cube(v,free)
                # Since every new interval ends at i, it suffices to exclude
                # the union of previous intervals ending strictly before a.
                if face&required[a]:break
                add|=face
            else:
                dfs(seq+[v],required+[seen|add],used|(1<<v),seen|add)
    dfs([0],[0,1],1,1)
    print(k,n,'complete',complete,'prefixes by length',nodes,flush=True)
    if k==1:assert nodes[-1]>0
for k in range(1,4):
    run(k,k+2,30000)
