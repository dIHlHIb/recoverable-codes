"""Exact determinant check with Vandermonde evaluations and Laplace expansion.
Use the recursive extremal triangle with row/column labels for 1<=d<=4."""
from math import comb,prod
from itertools import combinations,count
def V(Y):
    return prod(Y[j]-Y[i] for j in range(len(Y)) for i in range(j))
def det(rows):
    if len(rows)==1:return rows[0][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in rows[1:]])
               for j,x in enumerate(rows[0]))
def build(a,b):
    if not a or not b:return [([],[])]
    root=next(ids)
    return [([root]+x,y) for x,y in build(a-1,b)]+[(x,[root]+y) for x,y in build(a,b-1)]
for d in range(1,5):
    ids=count(1)
    P=build(d,d)
    D=comb(2*d,d)
    assert len(P)==D
    R=range(2*d)
    rows=list(combinations(R,d))
    def vec(z):
        return [det([[t**h for t in z] for h in I]) for I in rows]
    A=[];B=[]
    for x,y in P:
        x=x+[next(ids) for _ in range(d-len(x))]
        y=y+[next(ids) for _ in range(d-len(y))]
        A.append((x,vec(x)));B.append((y,vec(y)))
    dual=[(rows.index(tuple(j for j in R if j not in I)),(-1)**(sum(I)-d*(d-1)//2)) for I in rows]
    for i,(x,X) in enumerate(A):
        for j,(y,Y) in enumerate(B):
            z=sum(X[r]*sign*Y[h] for r,(h,sign) in enumerate(dual))
            assert z==V(x+y) and (z==0)==(i<j)
    print(d,D,D**2,flush=True)
for k in range(1,4097):
    b=k.bit_length()
    s=[2**(j+1) for j in range(b)]
    p=[(2*k+w*3-1)//(2*w) for w in s]
    assert sum(p)==k+b-1
    assert all((t-1)*w<k+w//2<=t*w for t,w in zip(p,s))
print("pool sizes correct through",k)
