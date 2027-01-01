"""Run with python3 -I -B u16_star_audit.py /path/to/source.py in a fresh directory."""
import sys, hashlib, io, contextlib, time, json
from pathlib import Path
from itertools import combinations, product
from collections import Counter
if not __debug__: sys.exit("Assertions required")
start=time.monotonic()
src=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(src).hexdigest()=="544cb78b363ff7ec54aec0e0e8f24366142513b8685875eec2000c284eea4512"
print(sys.version)
paths=[[1,2,4,13,21,17,29,26,25,22,5,12,10,6,3,7,8,18,19,20,30,33,9,23,24,32,34,35,38,11,36,43,45,47,49,57,14,15,27,28,31,37,41,42,46,50,52,54,59,56,65,67,71,70,72,87,16,39,40,44,48,51,53,55,58,60,61,63,62,64,66,68,69,77,73,74,76,75,78,79,80,81,82,83,88,84,85,86,89,92,90,93,91,94,95,100,96,101,97,99,98,102,103],[44,55,74,76,67,56,87,72,92,89,90,14,81,50,42,40,11,1,13,15,46,16,27,41,37,28,52,59,10,12,65,25,26,21,17,22,5,4,2,6,3,7,8,18,19,20,29,30,31,33,36,53,54,102,98,96,9,23,24,32,34,35,38,39,43,45,47,48,49,51,57,58,60,61,62,63,64,66,68,69,77,70,71,73,75,78,79,80,82,85,83,88,84,86,93,94,91,95,100,101,97,99,103],[2,4,19,20,8,3,18,7,33,30,29,17,1,13,21,26,5,6,22,25,12,10,9,23,24,32,34,35,38,11,36,43,45,47,49,57,14,15,27,28,31,37,41,42,46,50,52,54,59,56,65,67,71,70,72,87,16,39,40,44,48,51,53,55,58,60,61,63,62,64,66,68,69,77,73,74,76,75,78,79,80,81,82,83,88,84,85,86,89,92,90,93,91,94,95,100,96,101,97,99,98,102,103]]
F=frozenset
def faces(t,k):
    return {F(x) for x in combinations(t,k)}
def closure(t):
    return set().union(*(faces(t,k) for k in (1,2,3)))
def check(T,edge,limit,expected):
    # Encode the entire proper face closure of each tetrahedron.
    keys=set().union(*(closure(t) for t in T))
    bits={s:1<<i for i,s in enumerate(keys)}
    def encode(S): return sum(bits[x] for x in S)
    masks=[encode(closure(t)) for t in T]
    tables=[]
    for t in T:
        d={}
        for k,w in [(1,1),(2,-1),(3,-2)]:
            for shared in combinations(faces(t,3),k):
                d[encode(set().union(*(closure(f) for f in shared)))]=w
        tables.append(d)
    root=[i for i,t in enumerate(T) if edge<=t]
    assert len(root)==4
    used=sum(1<<i for i in root)
    covered=0
    for i in root: covered |= masks[i]
    layer={used:(covered,3)}
    sizes=[]
    for n in range(4,limit+1):
        wins=sum(c<0 for _,c in layer.values())
        sizes.append(len(layer))
        print(sorted(edge),n,len(layer),wins)
        assert len(layer)==expected[n-4]
        assert wins==(2 if n==16 else 0)
        if n==limit: break
        nxt={}
        for m,(cover,c) in layer.items():
            for i,mask in enumerate(masks):
                if m>>i&1: continue
                w=tables[i].get(mask&cover)
                if w is None or c+w>4: continue
                u=m|(1<<i)
                val=(cover|mask,c+w)
                assert nxt.setdefault(u,val)==val
            if len(nxt)>20000 or time.monotonic()-start>120:
                sys.exit("INCOMPLETE resource guard")
        layer=nxt
    return sizes
sizes=[[1,8,2,20,5,60,18,216,121,1052,754,4885,3680],
       [1,8,2,20,6,72,19,229,124,1092,777,5082,3749],
       [1,8,2,20,4,48,12,148,59,583,396,2724,2026]]
for j,p in enumerate(paths,4):
    assert sorted(p)==list(range(1,104))
    g={"p":p}
    with contextlib.redirect_stdout(io.StringIO()) as log:
        exec(src.decode().replace("Z=16","SHELLING=tuple(SHELLING[i-1] for i in p)\nZ=16"),g)
    h=g["profile"]
    assert len(h)==104 and max(h)==368 and h[-1]==0
    assert min(h[:16])==352 and h[16]==348
    T=sorted(g["K"],key=sorted)
    assert {F((x+1)%16 for x in t) for t in T}==set(T)
    deg=Counter(e for t in T for e in faces(t,2))
    assert min(deg.values())==4
    assert {e for e,d in deg.items() if d==4}=={F([i,(i+k)%16]) for i in range(16) for k in [4,5,6]}
    edge=F([0,j])
    assert set(g["order"][:4])=={t for t in T if edge<=t}
    B=g["order"][:16]
    bd=[f for f,d in Counter(f for t in B for f in faces(t,3)).items() if d==1]
    assert len(bd)==16 and len(g["vertices"](B))==len(g["vertices"](bd))==10
    assert len(set().union(*(faces(t,2) for t in B))-set().union(*(faces(t,2) for t in bd)))==9
    check(T,edge,16,sizes[j-4])
    with open("orbit%d.json"%j,"x") as out:
        json.dump(dict(order=[sorted(t) for t in g["order"]],profile=h,receipt=log.getvalue(),layers=sizes[j-4]),out)
    print("ORBIT",j,"COMPLETE PASS")
# Cone off the boundary of the star. Replace each exterior tetrahedron
# by a punctured 4-cross-polytope boundary with its own four new vertices.
S={F([0,1,2+i,2+(i+1)%4]) for i in range(4)}
bd=sorted([f for f,d in Counter(f for t in S for f in faces(t,3)).items() if d==1],key=sorted)
Q=set(S)
for k,f in enumerate(bd):
    old=f|{6}
    for t in product(*[(x,7+4*k+i) for i,x in enumerate(sorted(old))]):
        if F(t)!=old: Q.add(F(t))
g["check_manifold"](Q)
deg=Counter(e for t in Q for e in faces(t,2))
assert len(Q)==124 and len(g["vertices"](Q))==39 and min(deg.values())==4
assert {t for t in Q if F([0,1])<=t}==S
check(sorted(Q,key=sorted),F([0,1]),6,[1,8,0])
print("BLOCKED STAR PASS")
print("U16_STAR_AUDIT := COMPUTATION_PASS")
print("GLOBAL_POINCARE := OPEN")

