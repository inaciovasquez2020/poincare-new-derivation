import itertools as it, collections as co, hashlib, json, time, sys
from pathlib import Path
C=it.combinations
BASES=((0,1,4,6),(0,1,4,9),(0,1,6,14),(0,1,8,9),(0,1,8,10),(0,1,10,14),(0,2,9,13))
K0={tuple(sorted((v+j)%16 for v in t)) for t in BASES for j in range(16)}
assert len(K0)==104
assert hashlib.sha256('\n'.join(' '.join(map(str,t)) for t in sorted(K0)).encode()).hexdigest()=='4e4e4e280195ff124ceb19c5ca0934a3f5829b94ed9a45ca25537d89bf907ccb'
assert len({e for t in K0 for e in C(t,2)})==120
assert min(co.Counter(v for t in K0 for v in t).values())==26
assert set(co.Counter(f for t in K0 for f in C(t,3)).values())=={2}
v=0; x=16; T=list(C(range(17),4)); bit={t:1<<i for i,t in enumerate(T)}
M={k:{s:0 for s in C(range(17),k)} for k in (1,2,3)}
for t,b in bit.items():
 for k in M:
  for s in C(t,k):M[k][s]|=b
pc=getattr(int,'bit_count',lambda n:bin(n).count('1'))
def mask(ts):return sum(bit[tuple(sorted(t))] for t in ts)
def decode(z):
 while z:
  b=z&-z; yield T[b.bit_length()-1]; z^=b
O=mask(K0); V=M[1][(v,)]; exterior=O&~V
assert all(exterior&M[2][e] for e in C(range(1,16),2))
assert min(pc(O&m) for m in M[2].values() if O&m)>=4
# Exact boundary/exterior obstruction, independent of path search.
L={t[1:] for t in K0 if v in t}
assert len(L)==26 and {a for f in L for a in f}==set(range(1,16))
LE={e for f in L for e in C(f,2)}
cliques=[t for t in C(range(1,16),4) if set(C(t,2))<=LE]
assert cliques==[(7,8,9,15)]
assert {f for f in C(cliques[0],3) if f in L}=={(7,8,15),(7,9,15)}
assert {f for f in L if {8,9}<=set(f)}=={(1,8,9),(2,8,9)}
assert not any(set(f)<=set(t) for f in [(7,8,9),(8,9,15)] for t in K0 if v not in t)
cone=(O&~V)|mask(f+(x,) for f in L)
assert pc(cone)==104
# Enumerate all initial insertions incident to center; translation symmetry covers all centers.
seeds=sorted(t for t in K0 if v in t)
assert len(seeds)==26
start=time.monotonic(); LIMIT=120; MAX_STATES=200000
seen=set(); total=0; terminals=co.Counter(); by_depth=co.Counter(); witness=None; best=None; bestgain=-999; stop=None; endstates=set(); final_costs=co.Counter()
# radial expansions add only a fresh-to-old edge, never delete an edge not incident to v.
def options(z):
 star=list(decode(z&V)); faces=co.defaultdict(list); edges=co.defaultdict(list)
 for t in star:
  r=tuple(a for a in t if a!=v)
  for a in r: edges[a].append(t)
  for e in C(r,2):faces[e].append(t)
 for a,ts in sorted(edges.items()):
  if len(ts)!=3:continue
  A=(v,a); B=tuple(sorted(set().union(*map(set,ts))-set(A)))
  if len(B)!=3 or z&M[3][B]:continue
  old=mask(ts)
  if old!=mask(set(A)|(set(B)-{b}) for b in B):continue
  yield (z^old)|mask(set(B)|(set(A)-{b}) for b in A),('32',A,B)
 for e,ts in sorted(faces.items()):
  assert len(ts)==2
  A=(v,)+e;B=tuple(sorted(set().union(*map(set,ts))-set(A)))
  assert len(B)==2
  if z&M[2][B]:continue
  assert x in B
  yield (z^mask(ts))|mask(set(B)|(set(A)-{b}) for b in A),('23',A,B)
def phi(z):return sum(abs(pc(z&m)-4) for m in M[1].values() if z&m)
# explicit path search, finite monotone fill. bound only expansions by final profitability, not intermediate phi.
for seed in seeds:
 if stop or witness:break
 z=(O^bit[seed])|mask(f+(x,) for f in C(seed,3)); path=[('14',seed,(x,))]
 stack=[(z,0,path)]
 while stack:
  if total%128==0 and (time.monotonic()-start>LIMIT or total>=MAX_STATES):stop='INCOMPLETE_RESOURCE_GUARD';break
  z,u,path=stack.pop()
  if z in seen:continue
  seen.add(z);total+=1;by_depth[len(path)]+=1
  assert exterior&z==exterior
  # Noncenter fill grows exactly one tetrahedron per radial step (including insertion).
  assert pc(z&~V)==pc(exterior)+len(path)
  gain=352-phi(z)
  if gain>bestgain:bestgain=gain;best=(path,pc(z&V),phi(z))
  if gain>0:witness=path;break
  if pc(z&V)==4:
   B=tuple(sorted(set().union(*map(set,decode(z&V)))-{v}))
   assert len(B)==4
   assert z&V==mask((v,)+f for f in C(B,3))
   if not z&bit[B]:
    y=(z&~V)|bit[B];terminals['center_removed']+=1
    endstates.add(y);final_costs[phi(y)]+=1
    assert y==cone
    if phi(y)<352:witness=path+[('41',(v,),B)];break
   else:terminals['target_present']+=1
   continue
  opts=list(options(z)); assert all(m[0]!='23' or u<12 for _,m in opts)
  allowed=opts
  if not allowed:terminals['no_allowed_move']+=1
  for y,m in reversed(allowed):stack.append((y,u+(m[0]=='23'),path+[m]))
 if not stop and not witness:terminals['seed_completed']+=1

def replay(path):
 K=set(K0); profile=[]
 for typ,A,B in path:
  A,B=set(A),set(B);assert len(A|B)==5 and not A&B
  old={t for t in K if A<=set(t)};assert old=={tuple(sorted(A|(B-{b}))) for b in B}
  assert not any(B<=set(t) for t in K)
  K=(K-old)|{tuple(sorted(B|(A-{a}))) for a in A}
  assert set(co.Counter(f for t in K for f in C(t,3)).values())=={2}
  deg=co.Counter(a for t in K for a in t)
  profile.append({'phi':sum(abs(d-4) for d in deg.values()),'center_degree':deg[v],'tets':len(K)})
 return profile
if best is not None:
 assert replay(best[0])[-1]['phi']==best[2]
if witness:
 prof=replay(witness);assert prof[-1]['phi']<352; status='WITNESS_FOUND'
else:prof=None;status=stop or 'EXHAUSTED_ONE_INSERTION_FIXED_CENTER_RADIAL_FAMILY'
if not stop and not witness:
 assert total==136256 and terminals['seed_completed']==26
 assert terminals['center_removed']==26 and len(endstates)==1 and final_costs=={352:26}
 assert bestgain==0
receipt=dict(status=status,fixture='U16',initial_phi=352,center=0,seed_count=len(seeds),state_count=total,depth_counts=dict(sorted(by_depth.items())),terminal_counts=terminals,elapsed=time.monotonic()-start,limits={'seconds':LIMIT,'states':MAX_STATES,'expansions':12},best=best,final_center_removal_phi_counts=dict(final_costs),distinct_center_removal_endpoints=len(endstates),unique_boundary_four_clique=cliques[0],boundary_triangles_on_8_9=sorted(f for f in L if {8,9}<=set(f)),witness=witness,profile=prof,global_poincare='OPEN')
print(json.dumps(receipt,indent=2));Path(__file__).with_name('VERIFICATION.json').write_text(json.dumps(receipt,indent=2)+'\n')
if stop:sys.exit(124)
