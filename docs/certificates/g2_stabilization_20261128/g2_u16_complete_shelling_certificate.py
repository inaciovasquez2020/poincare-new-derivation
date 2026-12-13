#!/usr/bin/env python3
"""Standalone independent certificate replay: U(16) -> boundary of 4-simplex.
No search, external dependencies, or Lean verification. Exact finite sets.
"""
from itertools import combinations
from collections import Counter
import hashlib
BASES=((0,1,4,6),(0,1,4,9),(0,1,6,14),(0,1,8,9),(0,1,8,10),(0,1,10,14),(0,2,9,13))
SHELLING = ((0, 1, 4, 9), (0, 1, 4, 6), (1, 4, 6, 13), (0, 4, 6, 7), (4, 6, 7, 12), (4, 6, 12, 13), (1, 3, 4, 13), (1, 6, 13, 14), (3, 4, 11, 13), (6, 10, 12, 13), (0, 1, 8, 9), (6, 7, 10, 12), (0, 4, 7, 9), (0, 2, 8, 9), (0, 7, 9, 15), (5, 6, 13, 14), (1, 3, 4, 9), (1, 3, 13, 14), (0, 1, 6, 14), (0, 6, 7, 14), (3, 4, 7, 9), (3, 4, 7, 12), (3, 4, 11, 12), (3, 11, 13, 14), (3, 7, 10, 12), (3, 7, 9, 10), (7, 9, 10, 15), (6, 7, 10, 15), (1, 3, 9, 10), (1, 3, 10, 14), (6, 7, 14, 15), (3, 10, 11, 14), (0, 1, 10, 14), (0, 10, 11, 14), (0, 7, 11, 14), (0, 1, 8, 10), (6, 10, 13, 15), (7, 11, 13, 14), (5, 7, 13, 14), (5, 6, 13, 15), (9, 10, 13, 15), (0, 9, 13, 15), (0, 8, 10, 11), (0, 5, 13, 15), (0, 7, 8, 11), (0, 7, 8, 15), (7, 8, 11, 13), (5, 7, 8, 13), (4, 8, 11, 13), (0, 2, 9, 13), (4, 5, 8, 13), (2, 9, 10, 13), (4, 5, 12, 13), (1, 2, 9, 10), (0, 5, 12, 13), (0, 2, 12, 13), (4, 8, 10, 11), (4, 5, 8, 10), (2, 10, 12, 13), (1, 5, 8, 10), (1, 2, 5, 10), (1, 5, 7, 8), (2, 4, 5, 10), (1, 7, 8, 15), (2, 3, 10, 12), (1, 2, 5, 7), (0, 2, 3, 12), (2, 5, 7, 14), (2, 7, 14, 15), (2, 4, 10, 11), (2, 3, 10, 11), (0, 2, 3, 8), (2, 4, 5, 14), (0, 3, 5, 12), (2, 4, 14, 15), (0, 3, 5, 15), (1, 2, 7, 15), (2, 4, 11, 15), (4, 11, 12, 15), (3, 5, 11, 12), (3, 5, 6, 15), (3, 5, 6, 11), (4, 12, 14, 15), (1, 2, 11, 15), (2, 3, 6, 11), (1, 2, 9, 11), (0, 3, 8, 15), (4, 5, 12, 14), (2, 3, 6, 8), (2, 6, 8, 9), (1, 11, 12, 15), (3, 6, 8, 15), (2, 6, 9, 11), (5, 6, 9, 11), (1, 9, 11, 12), (5, 6, 9, 14), (1, 8, 12, 15), (6, 8, 9, 14), (1, 8, 9, 12), (5, 9, 11, 12), (5, 9, 12, 14), (6, 8, 14, 15), (8, 12, 14, 15))
Z=16
F=frozenset
def require(condition, message):
    if not condition: raise RuntimeError(message)
def faces(t):return {F(x) for x in combinations(sorted(t),3)}
def simp(t):return {F(x) for n in range(1,len(t)+1) for x in combinations(sorted(t),n)}
def vertices(tets):return set().union(*tets)
def phi(tets):return 4*(len(tets)-len(vertices(tets)))
def hash_facets(tets):return hashlib.sha256('\n'.join(' '.join(map(str,x)) for x in sorted(tuple(sorted(t)) for t in tets)).encode()).hexdigest()
def check_manifold(tets):
    require(all(len(t)==4 for t in tets),'degenerate facet')
    counts=Counter(f for t in tets for f in faces(t))
    require(set(counts.values())=={2},'face incidence')
    for v in vertices(tets):
        tris={t-{v} for t in tets if v in t}
        e=Counter(F(x) for t in tris for x in combinations(sorted(t),2))
        require(set(e.values())=={2},'vertex link edge incidence')
        require(len(vertices(tris))-len(e)+len(tris)==2,'vertex link Euler')
        seen={next(iter(tris))}; todo=list(seen)
        while todo:
            t=todo.pop()
            new={s for s in tris-seen if len(s&t)==2}
            seen.update(new);todo.extend(new)
        require(seen==tris,'vertex link disconnected')
        for w in vertices(tris):
            edges={t-{w} for t in tris if w in t}
            degree=Counter(x for e in edges for x in e)
            require(set(degree.values())=={2},'vertex link local degree')
            seen={next(iter(degree))};todo=list(seen)
            while todo:
                a=todo.pop();new={b for e in edges if a in e for b in e}-seen
                seen.update(new);todo.extend(new)
            require(seen==set(degree),'vertex link local cycle disconnected')
K={F((v+j)%16 for v in t) for t in BASES for j in range(16)}
order=[F(t) for t in SHELLING]
require(len(K)==104 and len(order)==103 and len(set(order))==103 and set(order)<K,'fixture or shelling size')
check_manifold(K)
q=set(K); B=set(); counts=Counter(); profile=[phi(q)]
for i,t in enumerate(order):
    if i==0: a,b=t,F({Z})
    else:
        facecounts=Counter(f for x in B for f in faces(x))
        bd={f for f,n in facecounts.items() if n==1}
        shared=faces(t)&bd
        require(1<=len(shared)<=3,f'{i}: wrong shared face count')
        closure=set().union(*(simp(x) for x in B))
        require(simp(t)&closure==set().union(*(simp(f) for f in shared)),f'{i}: non-shelling attachment')
        a=F.intersection(*shared); b=(t-a)|{Z}
    require(a and b and not a&b and len(a|b)==5,f'{i}: move labels')
    old={x for x in q if a<=x}
    require(old=={a|(b-{v}) for v in b},f'{i}: source star mismatch')
    require(not any(b<=x for x in q),f'{i}: replacement simplex present')
    new={b|(a-{v}) for v in a}
    require(len(new)==len(a) and not (new&(q-old)),f'{i}: duplicates')
    q=(q-old)|new; B.add(t);counts[len(a)]+=1
    bd={f for f,n in Counter(f for x in B for f in faces(x)).items() if n==1}
    require(q==(K-B)|{f|{Z} for f in bd},f'{i}: cone invariant')
    check_manifold(q);profile.append(phi(q))
last=next(iter(K-B)); finalv=last|{Z}
require(q=={F(t) for t in combinations(sorted(finalv),4)},'not simplex boundary')
require(counts=={4:1,3:12,2:78,1:12},'move counts')
require(profile[-1]==0,'defect not zero')
print('INPUT_SHA256 :=',hash_facets(K))
print('FINAL_SHA256 :=',hash_facets(q))
print('MOVES :=',sum(counts.values()))
print('MOVE_COUNTS_14_23_32_41 :=',[counts[i] for i in (4,3,2,1)])
print('MANIFOLD_CHECKPOINTS :=',len(profile))
print('MAX_PHI :=',max(profile))
print('PHI_PROFILE :=',profile)
print('FINAL_VERTICES :=',sorted(finalv))
print('FINAL_FACETS :=',sorted(tuple(sorted(t)) for t in q))
print('U16_COMPLETE_SIMPLIFICATION := COMPUTATION_PASS')
