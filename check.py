"""Reproduce the certificates locally without launching children."""
import io,runpy
from contextlib import redirect_stdout
from pathlib import Path
if not __debug__:raise SystemExit("Enable assertions by running without -O")
def rows(name):
    output=io.StringIO()
    with redirect_stdout(output):
        runpy.run_path(str(Path(__file__).with_name(name+".py")),run_name="__main__")
    return output.getvalue().splitlines()
def numbers(lines):
    return [list(map(int,s.split())) for s in lines if s[0].isdigit()]
direct=rows("tree")
table=numbers(direct)
assert len(table)==29 and table==numbers(rows("preorder"))
assert sum(x[-1] for x in table)==2348650
example=[2,3,5,7,6,8,9,11,13,16,12,14,15,
         1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,1,2,3,
         6,5,8,9,7,4,12,11,14,15,13,1,2]
assert [int(x) for x in direct[direct.index("3 13 16 46 1035")+1].split()[1:]]==example
# Direct check independent of the constant-weight XOR shortcut.
words=[0]
for x in example:words.append(words[-1]^(1<<(x-1)))
assert len(set(words))==46
for i,w in enumerate(words):
    for j in range(i+1,46):
        sep=w^words[j]
        for z in words[max(0,i-13):i]:sep&=~(z^w)
        for z in words[j+1:j+14]:sep&=~(z^words[j])
        assert sep
print("k=13: 46 words on 16 bits, 1035 separated pairs")
# Definition of recovery: intersect the allowed outputs of each received word.
allowed={};incidences=0
for i in range(46):
    free=0
    for j in range(i,min(46,i+14)):
        free|=words[i]^words[j]
        span=((1<<(j-i+1))-1)<<i
        part=free
        while True:
            z=(words[i]&~free)|part
            allowed[z]=allowed.get(z,-1)&span
            assert allowed[z]
            incidences+=1
            if not part:break
            part=(part-1)&free
print("k=13: one decoder for",len(allowed),"words,",incidences,"incidences")
print("two constructions: 29 cases, 2348650 pairs each")
assert all("complete True" in s for s in rows("packing"))
assert all(x[-1]==1 for x in numbers(rows("identifications")) if x[0]>=2)
assert rows("skew")[-1]=="pool sizes correct through 4096"
print("packing, signed sets, determinants and pool sizes passed")
f=numbers(rows("faces"))
d=numbers(rows("decoder"))
assert f==[x[:5] for x in d] and len(d)==13
assert [sum(col) for col in zip(*d)][-3:]==[3771,18646,17476]
print("3771 intervals, 18646 reachable words, 17476 no-overflow pairs")
print("PASS")
