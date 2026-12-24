"""Exact family by deadline sorting. Directly construct Boolean words,
check the two maximal resolution faces for every pair of endpoints."""
from math import comb

def build(k,d):
    t=comb(2*d,d)
    u=max(0,k+d+1-t)
    r=max(0,t-1-d-k)
    assert 0<=r<=d and k>=1
    span={}
    def split(a,b,L,R):
        if L==R:return
        j=L+comb(a+b-1,a-1)
        span[j]=(L,R)
        split(a-1,b,L,j-1)
        split(a,b-1,j,R)
    split(d,d,0,t-1)
    front=sorted(range(1,t-r),key=lambda v:(span[v][0],v))
    back=sorted(range(r+1,t),key=lambda v:(-span[v][1],v))
    fill=list(range(t,t+u))
    return [1+(v-1)%(t-1-r) if v<t else v for v in
            front[d:]+fill+list(range(1,t))+fill+back[d:][::-1]]

def test(k,d):
    T=build(k,d)
    M=2*k+comb(2*d,d)
    assert len(T)==M-1 and set(T)==set(range(1,k+d+1))
    W=[0]
    for j in T:W.append(W[-1]^(1<<(j-1)))
    assert len(set(W))==M
    L=[W[i]^W[max(0,i-k)] for i in range(M)]
    R=[W[i]^W[min(M-1,i+k)] for i in range(M)]
    assert all(L[i].bit_count()==min(i,k) and R[i].bit_count()==min(M-1-i,k) for i in range(M))
    count=0
    for i,x in enumerate(W):
        for j in range(i+1,M):
            assert (x^W[j])&~(L[i]|R[j]),(i,j)
            count+=1
    print(d,k,k+d,M,count,flush=True)
    if d==3 and k in (13,16):print('flips',*T)
if __name__=='__main__':
    for d in range(1,6):
        for k in range(max(1,comb(2*d,d)-1-2*d),comb(2*d,d)-1-d):
            test(k,d)
        for extra in (0,1,7):
            test(max(1,comb(2*d,d)-1-d)+extra,d)
