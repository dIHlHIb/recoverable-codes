"""Online Gray walk and direct intersections of all resolution faces."""
def walk(k,m,cycle):
    b=k.bit_length()
    B=1<<b;M=B<<m
    labels={}
    for j in range(b):
        s=2<<j
        p=(k+s//2+s-1)//s
        if not cycle:order=list(range(p))
        else:
            half=M//(2*s)
            rounds,extra=divmod(half,p)
            assert rounds>=extra
            order=list(range(p+1))*extra+list(range(p))*(rounds-extra)
        labels[j]=order
    off=0;pos=[]
    for j in range(b):
        pos.append(off)
        off+=1+max(labels[j])
    assert off<=k+(2 if cycle else 1)*b-1
    if not cycle:assert off==k+b-1
    state=0;words=[]
    for i in range(M+1):
        if i%B:
            j=(i&-i).bit_length()-1
            t=i//(2<<j)
            state^=1<<(pos[j]+labels[j][t%len(labels[j])])
        u=(i//B)%(1<<m)
        words.append(state+((u^(u>>1))<<off))
    if cycle:assert words[0]==words[-1]
    assert len(set(words[:-1]))==M
    return words[:-1]
def test(k,m,cycle):
    w=walk(k,m,cycle);N=len(w)
    faces=[]
    for i,v in enumerate(w):
        z=f=0;seen=0
        for p in range(k+1):
            if not cycle and i+p>=N:break
            a=(i+p)%N
            f|=w[a]^v;seen|=1<<a
            assert f.bit_count()==p
            for start,mask,indices in faces:
                if not indices&seen:
                    assert (start^v)&~(mask|f)
            faces.append((v,f,seen))
    print(k,m,int(cycle),N,len(faces),flush=True)
for k in range(1,10):test(k,2,False)
for k in range(1,5):test(k,k.bit_length()+2,True)
