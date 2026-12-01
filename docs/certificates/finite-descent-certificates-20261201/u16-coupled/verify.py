#!/usr/bin/env python3
"""Exact U16 known-path support audit and two-expansion prefix classification.
Python >=3.8, no dependencies. Scope: fixed 1->4, 2->3, 2->3, 3->2 order.
"""
from itertools import combinations as C
from collections import Counter, defaultdict
import hashlib, json, sys, time
from pathlib import Path
START=time.monotonic(); LIMIT=60; CAP=100000
BASES=((0,1,4,6),(0,1,4,9),(0,1,6,14),(0,1,8,9),(0,1,8,10),(0,1,10,14),(0,2,9,13))
K0=frozenset(frozenset((v+j)%16 for v in t) for t in BASES for j in range(16))
O=set(range(16)); fresh=16
PATH=[((0,1,4,6),(16,)),((0,1,6),(14,16)),((0,4,6),(7,16)),((0,6),(7,14,16)),((2,3,8),(0,6)),((2,8),(0,6,9)),((3,8),(0,6,15)),((1,5,7),(2,8)),((1,7),(2,8,15)),((0,4,16),(1,7)),((0,16),(1,7,14)),((4,16),(1,6,7)),((16,),(1,6,7,14))]
def ordered(S):return sorted(tuple(sorted(t)) for t in S)
def digest(K):return hashlib.sha256('\n'.join(' '.join(map(str,t)) for t in ordered(K)).encode()).hexdigest()
def incidence(K,k):
 d=defaultdict(set)
 for t in K:
  for f in C(sorted(t),k):d[frozenset(f)].add(t)
 return d
def boundary(K):return {f for f,ts in incidence(K,3).items() if len(ts)==1}
def phi(K):return sum(abs(d-4) for d in Counter(v for t in K for v in t).values())
def apply(K,A,B):
 A,B=map(frozenset,(A,B));assert len(A|B)==5 and not A&B
 old={t for t in K if A<=t};assert old=={A|(B-{b}) for b in B}
 assert not any(B<=t for t in K)
 return frozenset((K-old)|{B|(A-{a}) for a in A}),old

def moves(K,k):
 ix=incidence(K,k); other=incidence(K,5-k)
 for A,old in ix.items():
  if len(old)!=5-k:continue
  B=frozenset().union(*old)-A
  if len(B)!=5-k or B in other:continue
  if old!={A|(B-{b}) for b in B}:continue
  yield A,B

def guard(n):
 if n>CAP or time.monotonic()-START>LIMIT:
  print('RESULT := INCOMPLETE_RESOURCE_GUARD',flush=True);sys.exit(124)
assert len(K0)==104 and digest(K0)=='4e4e4e280195ff124ceb19c5ca0934a3f5829b94ed9a45ca25537d89bf907ccb'
assert len(incidence(K0,2))==120 and min(map(len,incidence(K0,2).values()))==4
assert set(map(len,incidence(K0,3).values()))=={2}
assert not list(moves(K0,3)) and not list(moves(K0,2))
K=K0; touched=set(); profiles=[phi(K)]; trace=[]
for A,B in PATH:
 L,old=apply(K,A,B);touched.update(old&K0)
 assert set(map(len,incidence(L,3).values()))=={2}
 removed_original=incidence(K,2).keys()-incidence(L,2).keys()
 trace.append(dict(move=[len(A),len(B)],A=A,B=B,old_edges_deleted=ordered(e for e in removed_original if e<=O)))
 K=L;profiles.append(phi(K))
assert profiles[-1]==348 and max(profiles)==368
assert touched==K0-K and len(touched)==14 and len(K-K0)==13
E=K0-touched;R=K-E
assert E<=K and len(E)==90
F=boundary(touched);assert F==boundary(R) and len(F)==26
# Interface in the actual simplicial complexes: all common simplices, not just faces.
for Q in (touched,R):
 for j in (1,2,3):
  common=set(incidence(Q,j))&set(incidence(E,j))
  expected=set(incidence(F,j)) if j<3 else F
  assert common==expected
bad={e:len(ts) for e,ts in incidence(F,2).items() if len(ts)!=2}
assert bad=={frozenset((8,15)):4}
cover=[]
for k in range(1,4):
 cover=[a for a in C(range(16),k) if all(set(a)&t for t in touched)]
 if cover:break
assert k==3 and len(cover)==9
# Exhaust all 104 initial insertions, not only symmetry representatives.
counts=Counter(); per_seed=[]; templates=Counter(); witness=None
initial_edges=incidence(K0,2)
edge_histogram=Counter(map(len,initial_edges.values()))
assert edge_histogram=={4:48,5:32,6:16,7:16,8:8}
for seed in sorted(K0,key=lambda t:tuple(sorted(t))):
 c=Counter(); by_edge=Counter();I,_=apply(K0,seed,{fresh});assert phi(I)==360
 for A,B in moves(I,3):
  c['first_expansions']+=1
  assert A<=seed and fresh in B
  J,_=apply(I,A,B)
  assert not any(a<=O for a,b in moves(J,2))
  for D,G in moves(J,3):
   c['second_expansions']+=1
   H,_=apply(J,D,G)
   for U,V in moves(H,2):
    if not U<=O:continue
    c['first_original_edge_deletions']+=1; by_edge[U]+=1
    assert U<=seed and U<=A and U<=D and len(initial_edges[U])==4
    L,_=apply(H,U,V)
    assert phi(L)==364 and set(map(len,incidence(L,3).values()))=={2}
    templates[(len(A&D),len(B&G),len((A|B)&(D|G)))]+=1
    if witness is None:witness=[(tuple(sorted(x)),tuple(sorted(y))) for x,y in [(seed,{fresh}),(A,B),(D,G),(U,V)]]
   guard(counts['second_expansions']+c['second_expansions'])
 assert by_edge=={frozenset(e):4 for e in C(seed,2) if len(initial_edges[frozenset(e)])==4}
 counts.update(c); per_seed.append([sorted(seed),dict(c)])
assert counts=={'first_expansions':416,'second_expansions':2496,'first_original_edge_deletions':768}
assert counts['first_original_edge_deletions']==4*4*edge_histogram[4]
assert witness is not None
receipt=dict(result='COMPUTATION_PASS',fixture='U16',fixture_sha256=digest(K0),scope='one insertion, two successive expansions, first original-edge contraction',counts=dict(counts),seed_count=len(per_seed),initial_edge_incidence_histogram=dict(edge_histogram),activation_prefixes_per_degree_four_seed_edge=4,per_seed_histogram=dict(Counter(str(tuple(c.get(s,0) for s in ('first_expansions','second_expansions','first_original_edge_deletions'))) for _,c in per_seed)),templates={str(k):v for k,v in sorted(templates.items())},first_witness=witness,known_path=dict(moves=len(PATH),phi_profile=profiles,touched_original=len(touched),added=len(R),exterior_preserved=len(E),boundary_faces=len(F),bad_boundary_edges=[(sorted(e),n) for e,n in bad.items()],minimum_star_cover_size=k,minimum_star_covers=cover,trace=trace),elapsed_seconds=time.monotonic()-START,guards={'seconds':LIMIT,'prefixes':CAP},python=sys.version,global_poincare='OPEN')
print(json.dumps(receipt,indent=2));Path(__file__).with_name('VERIFICATION.json').write_text(json.dumps(receipt,indent=2)+'\n')
