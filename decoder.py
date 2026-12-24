"""Direct binary formulas per position; enumerate every legal resolution."""
from collections import defaultdict
from itertools import product
def word(k,m,i,cyclic):
    b=k.bit_length()
    H=i>>b
    result=H^(H>>1)
    for j in range(b):
        width=2<<j
        p=1+(k//width)+(k%width>width//2)
        before=(i+width//2)//width
        if cyclic:
            half=(1<<(b+m-1))//width
            assert half>=p*(p-1)
            r=half%p
            large=min(before%half,r*(p+1))
            small=before%half-large
            bits=[large//(p+1)+(a<large%(p+1))+
                  (small//p+(a<small%p) if a<p else 0)+
                  (before//half)*(half//p if a<p else r) for a in range(p+1)]
        else:
            bits=[before//p+(a<before%p) for a in range(p)]
        for t in bits:result=(result<<1)+(t%2)
    return result
def cases(k,m,cyclic):
    size=1<<(m+k.bit_length())
    words=[word(k,m,i,cyclic) for i in range(size)]
    intervals={}
    legal={}
    for start in range(size):
        v=words[start];free=[];w=v;I=set()
        for span in range(k+1):
            last=(start+span)%size
            if not cyclic and last<start:break
            I.add(last)
            if span:
                x=w^words[last]
                assert x and not x&(x-1) and x not in free
                free.append(x);w=words[last]
            cube={v}
            for x in free:cube|={y^x for y in cube}
            assert len(cube)==2**span
            for y in cube:
                legal[y]=legal.get(y,I)&I
                assert legal[y]
            intervals[start,span]=cube
    decode={v:min(a) for v,a in legal.items()}
    assert all(decode[x]==i for i,x in enumerate(words))
    for (i,p),cube in intervals.items():
        assert set(map(decode.get,cube))=={(i+j)%size for j in range(p+1)}
    # Explicit non-overflow sum check on all small ordered interval pairs.
    count=0
    if not cyclic and k<=5:
        for (i,p),a in intervals.items():
            for (j,r),b in intervals.items():
                if p+r>k or i+j+p+r>=size:continue
                sums={decode[x]+decode[y] for x in a for y in b}
                assert sums==set(range(i+j,i+j+p+r+1))
                count+=1
    print(k,m,int(cyclic),size,len(intervals),len(legal),count,flush=True)
for k in range(1,10):cases(k,2,False)
for k in range(1,5):cases(k,k.bit_length()+2,True)
