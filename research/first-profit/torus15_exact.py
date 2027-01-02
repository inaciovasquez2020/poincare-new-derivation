#!/usr/bin/env python3
"""Exact search for residue-injective sets in the Freudenthal triangulation.
Python 3.9+ standard library. Run python3 torus15_exact.py.
No random steps or coordinate cutoffs. A resource stop is INCOMPLETE.

For an alleged violation t > 2b-6, b>=4, remove vertices in at most
two tetrahedra. Each removal preserves violation down to b=3, where
t=0 rules it out. A surviving core has minimum tetrahedral incidence 3.
Split into components joined by tetrahedra. Each component is a core.
Translate its lexicographically smallest point to zero. For a deficient
selected point, every completion supplies three incident tetrahedra,
so branch on all their unions. If there is no deficient point, record
the current core, and keep growing via a crossing tetrahedron (needed
for every proper connected extension). Each step adds a new residue.
Memoization is on exact point sets. The deficit 2b-t adds over components.

The quotient is by the translation kernel of x+2y+4z mod 15.
Every vertex has the 14 distinct nonzero neighbor residues exactly once.
A lift of a ball therefore has distinct residues. An interior vertex
forces its full 24-tetrahedron star and all 15 vertices. The bound then
forces equality and the ball is the star, of profit zero.
"""
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
import sys
if not __debug__:
    raise SystemExit('Enable assertions')
start = monotonic()
O = (0,0,0)
def add(p,q):
    return tuple(a+b for a,b in zip(p,q))
def sub(p,q):
    return tuple(a-b for a,b in zip(p,q))
def r(p):
    x,y,z=p
    return (x+2*y+4*z)%15
unit=((1,0,0),(0,1,0),(0,0,1))
templates=set()
for a,b,c in permutations(unit):
    path=(O,a,add(a,b),(1,1,1))
    for p in path:
        templates.add(frozenset(sub(q,p) for q in path))
neighbors=frozenset.union(*templates)-{O}
assert len(templates)==24 and len(neighbors)==14
assert set(map(r,neighbors))==set(range(1,15))

# Independent quotient construction and local covering check.
K={frozenset((k,(k+x)%15,(k+x+y)%15,(k+7)%15))
   for k in range(15) for x,y,z in permutations((1,2,4))}
for v in range(15):
    proj={frozenset((v+r(p))%15 for p in t) for t in templates}
    assert len(proj)==24 and proj=={t for t in K if v in t}
E=Counter(frozenset(e) for t in K for e in combinations(t,2))
F=Counter(tuple(sorted(f)) for t in K for f in combinations(t,3))
assert len(K)==90 and len(E)==105 and len(F)==180 and set(F.values())=={2}
assert set(E.values())=={4,6}
# Common neighbors missing from each edge link obstruct contraction.
assert all(len(set().union(*(t-e for t in K if e<=t)))<13 for e in E)
def rank(rows):
    piv={}
    for a in rows:
        while a:
            k=a.bit_length()
            if k not in piv:
                piv[k]=a
                break
            a ^= piv[k]
    return len(piv)
index={e:i for i,e in enumerate(E)}
b1=len(E)-rank((1<<u)|(1<<v) for u,v in E)-rank(
    sum(1<<index[frozenset(e)] for e in combinations(f,2)) for f in F)
assert b1==3
print('Python',sys.version.split()[0], 'edge degrees',sorted(Counter(E.values()).items()),'b1 mod 2',b1)

@lru_cache(None)
def star(p):
    return tuple(frozenset(add(p,q) for q in t) for t in templates)
seen=set()
cores=Counter()
def visit(S):
    if S in seen:
        return
    seen.add(S)
    if len(seen)>100000 or monotonic()-start>60:
        raise SystemExit('INCOMPLETE: resource guard')
    colors={r(p) for p in S}
    assert min(S)==O and len(colors)==len(S)
    possible=set()
    inside=set()
    choice=None
    for p in sorted(S):
        options=[]
        d=0
        for t in star(p):
            missing=t-S
            if not missing:
                inside.add(t)
                d+=1
                options.append(t)
            elif all(q>O and r(q) not in colors for q in missing):
                possible.add(t)
                options.append(t)
        if len(options)<3:
            return
        if d<3 and (choice is None or len(options)<len(choice)):
            choice=options
    if choice is None:
        cores[len(S),len(inside)] += 1
        assert any(all(q==p or sub(q,p) in neighbors for q in S) for p in S)
        assert len(inside)<=2*len(S)-6
        children={S|t for t in possible}
    else:
        children={S|a|b|c for a,b,c in combinations(choice,3)}
    for A in sorted(children,key=lambda a:sorted(a)):
        if len(A)<=15 and len({r(p) for p in A})==len(A):
            assert S<A
            visit(A)
visit(frozenset([O]))
print('states',len(seen),'core histogram (vertices, tetrahedra): count',sorted(cores.items()))
assert cores==Counter({(13,16):3,(14,20):6,(15,24):1})
assert {b:max(t for v,t in cores if v==b) for b,t in cores}=={13:16,14:20,15:24}
print('EXHAUSTIVE PASS: t <= 2b-6 for b >= 4 with distinct residues')
