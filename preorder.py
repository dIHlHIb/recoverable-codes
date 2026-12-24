"""Build the ordered tree by recursion with leaf counts. Schedule via
preorders rather than deadline sorting. For each gap, check a specific
witness at the first common ancestor or a specified tail coordinate."""
from collections import defaultdict
from math import comb

def shape(a,b,lo=0):
    if not a*b:return lo+1,[],[],[[]]
    j,F,B,U=shape(a-1,b,lo)
    n,G,C,V=shape(a,b-1,j)
    return n,[j]+F+G,[j]+C+B,[[j]+w for w in U+V]
def verify(d,slack):
    t,X,Y,anc=shape(d,d)
    assert t==comb(2*d,d)
    k=max(1,t-1-d)+slack
    pad=max(k+d+1-t,0)
    reuse=max(0,t-1-d-k)
    xlate={i:i for i in range(1,t)}
    for i in range(reuse):xlate[t-1-i]=reuse-i
    occur=defaultdict(list)
    for i in range(1,t):occur[xlate[i]].append(i)
    X=list(dict.fromkeys(map(xlate.get,X)))
    Y=list(dict.fromkeys(map(xlate.get,Y)))
    for s,x in enumerate(X[d:],1):occur[x].insert(0,s-k)
    for s,x in enumerate(Y[d:],1):occur[x].append(t+k-s)
    for i in range(pad):occur[-i]=[i+1-pad,t+i]
    assert len(occur)==k+d
    step={s:v for v,seq in occur.items() for s in seq}
    assert len(step)==sum(map(len,occur.values()))==2*k+t-1
    for seq in occur.values():assert all(y-x>k for x,y in zip(seq,seq[1:]))
    tested=0
    for left in range(-k,t+k):
        for right in range(left+1,t+k):
            if right<=0:v=step[right]
            elif left>=t-1:v=step[left+1]
            else:
                a,b=max(left,0),min(right,t-1)
                v=xlate[next(h for h in anc[a] if a<h<=b)]
            mid=0
            for s in occur[v]:
                assert not left-k<s<=left and not right<s<=right+k
                mid+=left<s<=right
            assert mid==1
            tested+=1
    M=k*2+t
    print(d,k,k+d,M,tested,flush=True)
    if d==3 and k in (13,16):print("flips",*(step[s] for s in sorted(step)))
for d in range(1,6):
    if d>=2:
        for e in range(-d,0):verify(d,e)
    for e in (0,1,7):verify(d,e)
