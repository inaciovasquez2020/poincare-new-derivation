#!/usr/bin/env python3
"""Exact shellable-ball descent on Lutz S^3_{13,56}, followed by another shellable-ball replacement.
Source: F.H. Lutz, Small examples of non-constructible simplicial balls and spheres,
SIAM J. Discrete Math. 18 (2004), p. 107, vertex-13 star and Table 2.
Fixed witness, no search. Replay checks each elementary move.
"""
from collections import Counter
from itertools import combinations
import random,time,hashlib,json
F=frozenset
RAW='''1 7 9 13;1 7 11 13;1 9 10 13;1 10 11 13;2 5 7 13;2 5 8 13;2 6 11 13;2 6 12 13;2 7 11 13;2 8 12 13;3 5 8 13;3 5 9 13;3 6 10 13;3 6 12 13;3 8 12 13;3 9 10 13;5 7 9 13;6 10 11 13;
1 2 6 9;1 2 6 12;1 2 9 12;1 3 5 8;1 3 5 11;1 3 8 11;2 3 4 7;2 3 4 10;2 3 7 10;
1 5 8 10;1 5 10 11;1 6 7 9;1 6 7 12;1 7 8 10;1 7 8 11;1 7 10 12;1 9 10 12;
2 4 5 7;2 4 5 10;2 5 8 10;2 6 9 11;2 7 8 10;2 7 8 11;2 8 9 11;2 8 9 12;
3 4 6 7;3 4 6 10;3 5 9 11;3 6 7 12;3 7 10 12;3 8 9 11;3 8 9 12;3 9 10 12;
4 5 6 7;4 5 6 10;5 6 7 9;5 6 9 11;5 6 10 11'''
K=F(F(map(int,t.split())) for t in RAW.split(';'))
key=lambda t:tuple(sorted(t))
def V(q):return set().union(*q)
def phi(q):return 4*(len(q)-len(V(q)))
def faces(t,k):return {F(c) for c in combinations(sorted(t),k)}
def sub(t):return set().union(*(faces(t,k) for k in range(1,len(t)+1)))
def bd(B):return {f for f,n in Counter(f for t in B for f in faces(t,3)).items() if n==1}
def manifold(q):
 assert all(len(t)==4 for t in q)
 assert set(Counter(f for t in q for f in faces(t,3)).values())=={2}
 for v in V(q):
  tris={t-{v} for t in q if v in t};edges=Counter(e for t in tris for e in faces(t,2))
  assert set(edges.values())=={2} and len(V(tris))-len(edges)+len(tris)==2
  seen={next(iter(tris))};todo=list(seen)
  while todo:
   t=todo.pop();new={s for s in tris-seen if len(t&s)==2};seen|=new;todo+=list(new)
  assert seen==tris
  for w in V(tris):
   es={t-{w} for t in tris if w in t};deg=Counter(x for e in es for x in e)
   assert set(deg.values())=={2}
   seen={next(iter(deg))};todo=list(seen)
   while todo:
    a=todo.pop();new={b for e in es if a in e for b in e}-seen;seen|=new;todo+=list(new)
   assert seen==set(deg)
def flip(q,a,b):
 assert a and b and not a&b and len(a|b)==5
 old={t for t in q if a<=t};assert old=={a|(b-{v}) for v in b}
 assert not any(b<=t for t in q)
 new={b|(a-{v}) for v in a};assert not(new&(q-old))
 return F((q-old)|new)
def replay(q,order,z):
 assert z not in V(q); original=q;B=set();cl=set();boundary=set();moves=[];profile=[phi(q)]
 for t in order:
  assert t in original-B
  if not B:a,b=t,F([z])
  else:
   shared=faces(t,3)&boundary;assert 1<=len(shared)<=3
   assert sub(t)&cl==set().union(*(sub(f) for f in shared))
   a=F.intersection(*shared);b=(t-a)|{z}
  q=flip(q,a,b);B.add(t);cl|=sub(t);boundary^=faces(t,3)
  assert boundary==bd(B) and q==F((original-B)|{f|{z} for f in boundary})
  manifold(q);moves.append((key(a),key(b)));profile.append(phi(q))
 i=len(V(B)-V(boundary));b=len(V(boundary));e=len({x for t in B for x in faces(t,2)}-{x for f in boundary for x in faces(f,2)})
 assert phi(q)-phi(original)==4*(b+2*i-2-e)
 return q,moves,profile,(b,i,e)

WITNESS = [{'center': 14, 'shelling': [[1, 7, 8, 10], [1, 7, 10, 12], [3, 7, 10, 12], [1, 5, 8, 10], [1, 9, 10, 12], [2, 5, 8, 10], [2, 7, 8, 10], [1, 9, 10, 13], [2, 4, 5, 10], [1, 5, 10, 11], [2, 3, 7, 10], [3, 6, 7, 12], [1, 10, 11, 13], [3, 9, 10, 12], [1, 6, 7, 12], [2, 3, 4, 10], [3, 9, 10, 13], [2, 3, 4, 7], [2, 4, 5, 7], [3, 4, 6, 7], [4, 5, 6, 7], [4, 5, 6, 10], [3, 4, 6, 10], [5, 6, 10, 11], [3, 6, 10, 13], [3, 6, 12, 13], [6, 10, 11, 13]]}, {'center': 15, 'shelling': [[1, 2, 6, 9], [1, 2, 6, 12], [2, 6, 9, 11], [2, 8, 9, 11], [1, 2, 9, 12], [1, 6, 12, 14], [1, 9, 12, 14], [6, 12, 13, 14], [3, 8, 9, 11], [2, 8, 9, 12], [2, 6, 12, 13], [2, 8, 12, 13], [3, 5, 9, 11], [2, 7, 8, 11], [2, 6, 11, 13], [5, 6, 9, 11], [3, 8, 9, 12], [2, 7, 11, 13], [3, 8, 12, 13], [3, 12, 13, 14], [6, 11, 13, 14], [3, 9, 12, 14], [3, 9, 13, 14], [5, 6, 11, 14], [3, 5, 9, 13], [1, 9, 13, 14], [1, 11, 13, 14], [1, 7, 11, 13], [3, 5, 8, 13], [1, 7, 9, 13], [1, 5, 11, 14], [2, 5, 8, 13], [1, 7, 8, 11], [1, 6, 7, 9], [5, 6, 7, 9], [5, 7, 9, 13], [1, 6, 7, 14], [1, 3, 8, 11], [1, 3, 5, 11], [5, 6, 7, 14], [2, 5, 7, 13], [1, 3, 5, 8], [2, 5, 7, 14], [1, 5, 8, 14], [1, 7, 8, 14], [2, 5, 8, 14]]}]

if __name__ == '__main__':
 assert (len(V(K)),len({e for t in K for e in faces(t,2)}),len({f for t in K for f in faces(t,3)}),len(K))==(13,69,112,56)
 manifold(K);q=K;counts=Counter();profile=[phi(q)]
 def digest(q):return hashlib.sha256('\n'.join(' '.join(map(str,key(t))) for t in sorted(q,key=key)).encode()).hexdigest()
 print('INPUT_SHA256 :=',digest(q))
 for j,w in enumerate(WITNESS):
  old=q;q,moves,p,stats=replay(q,[F(t) for t in w['shelling']],w['center']);assert phi(q)<phi(old)
  counts.update(len(a) for a,b in moves);profile.extend(p[1:]);print('STAGE',j,'PHI',phi(old),'->',phi(q),'MOVES',len(moves),'BOUNDARY_INTERIOR_VERTICES_INTERIOR_EDGES',stats)
  print('ORIGINAL_KNOT_EDGES_PRESENT :=',[tuple(e) for e in [(1,2),(1,3),(2,3)] if any(set(e)<=t for t in q)])
 assert q==F(faces(F(V(q)),4)) and len(q)==5 and phi(q)==0
 print('FINAL_SHA256 :=',digest(q));print('MOVE_COUNTS_14_23_32_41 :=',[counts[i] for i in (4,3,2,1)])
 print('TOTAL_MOVES :=',sum(counts.values()));print('MANIFOLD_CHECKPOINTS :=',len(profile));print('MAX_PHI :=',max(profile));print('FINAL_FACETS :=',sorted(map(key,q)));print('FIXED_WITNESS := COMPUTATION_PASS_ZERO')
