import itertools as it,networkx as nx,collections,time
L='xyzXYZ';words=[]
for x in 'xyz':
 w=set(''.join(t) for t in it.permutations(L+x));w={s for s in w if all(a!=b.swapcase() for a,b in zip(s,s[1:]+s[:1])) and s==min(s[i:]+s[:i] for i in range(7))}
 def graph(s):
  G=nx.Graph();G.add_nodes_from(L);G.add_edges_from((a,b.swapcase()) for a,b in zip(s,s[1:]+s[:1]));return G
 words.append(sorted(s for s in w if nx.is_connected(graph(s)) and not list(nx.articulation_points(graph(s)))))
def canon(s):
 j=s.index(min(s));return s[j:]+s[:j]
def blocks(rot,adj):
 # start at a boundary between different neighbors
 j=next(i for i in range(len(rot)) if adj[rot[i]]!=adj[rot[i-1]])
 r=rot[j:]+rot[:j]
 return {k:tuple(v) for k,v in it.groupby(r,key=adj.__getitem__)} if len(set(adj.values()))==sum(adj[rot[i]]!=adj[rot[i-1]] for i in range(len(rot))) else None
cache={};passed=[]; tested=0; count=0
for rs in it.product(*words):
 adj={v:{} for v in L};match={v:{} for v in L}
 for ri,s in enumerate(rs):
  for i,a in enumerate(s):
   b=s[(i+1)%7].swapcase();e=ri*7+i;adj[a][e]=b;adj[b][e]=a
   eprev=ri*7+(i-1)%7;match[a][e]=eprev;match[a.swapcase()][eprev]=e
 es=frozenset(tuple(sorted((v,u))) for v in L for u in adj[v].values())
 if es not in cache:
  G=nx.Graph();G.add_nodes_from(L);G.add_edges_from(sorted(es));ok,emb=nx.check_planarity(G);assert ok and nx.node_connectivity(G)>=3
  cache[es]={v:tuple(emb.neighbors_cw_order(v)) for v in L}
 emb=cache[es];opts=[]
 for v in 'xyz':
  u=v.upper();local=[]
  pools=[tuple(it.permutations(e for e,w in adj[v].items() if w==t)) for t in emb[v]]
  for pp in it.product(*pools):
   rv=tuple(it.chain.from_iterable(pp));ru=tuple(match[v][e] for e in reversed(rv));bu=blocks(ru,adj[u]);
   if bu is None or canon(tuple(bu))!=canon(emb[u]):continue
   bv=dict(zip(emb[v],pp))
   if u in bv and bv[u]!=bu[v][::-1]:continue
   local.append({v:bv,u:bu})
  opts.append(local)
 if all(opts):
  for oo in it.product(*opts):
   d={k:v for o in oo for k,v in o.items()};tested+=1
   if all(d[v][u]==d[u][v][::-1] for v,u in es):passed.append(rs);break
 count+=1
assert count==13824
print('WORDS',list(map(len,words)),'TRIPLES',count,'GRAPHS',len(cache),'COMPATIBLE',len(passed),'COMPATIBILITY_PRODUCTS_TESTED',tested)
# orbit using simultaneous signed permutation and relator orientation to normalize positive abelianization

def inv(s):return s[::-1].swapcase()
def canonical(rs):
 cand=[]
 for perm in it.permutations('xyz'):
  for signs in it.product((1,-1),repeat=3):
   f={};dest=[]
   for old,new,sgn in zip('xyz',perm,signs):
    f[old]=new if sgn==1 else new.upper();f[old.upper()]=f[old].swapcase()
   rr=['']*3
   for i,s in enumerate(rs):
    t=''.join(f[a] for a in s)
    if signs[i]<0:t=inv(t)
    rr['xyz'.index(perm[i])]=min(t[j:]+t[:j] for j in range(7))
   cand.append(tuple(rr))
 return min(cand)
classes=collections.Counter(map(canonical,passed));print('CLASSES',classes)
print('PSTAR CLASS',canonical(('ZYXyxzx','ZyzYxyX','ZYXzxzy')))

# Check the classification and independently replay both finite quotients.
assert len(passed)==32 and len(classes)==2
assert sorted(classes.values())==[8,24]
assert classes[canonical(('ZYXyxzx','ZyzYxyX','ZYXzxzy'))]==24
assert classes[canonical(('XYxyZxz','XYzyZxy','XzxZyzY'))]==8
from collections import deque
import sys
print('PYTHON',sys.version.split()[0],'NETWORKX',nx.__version__)
def verify_group(label, relators, generators, identity, mul, inv, limit):
 d=dict(zip('xyz',generators)); d.update({k.upper():inv(v) for k,v in list(d.items())})
 for r in relators:
  a=identity
  for k in r:a=mul(a,d[k])
  assert a==identity, (label,r,a)
 seen={identity};q=deque([identity]);n=0
 while q:
  a=q.popleft()
  for b in d.values():
   n+=1;c=mul(a,b)
   if c not in seen:seen.add(c);q.append(c)
   assert len(seen)<=limit, 'INCOMPLETE: group size bound exceeded'
 assert len(seen)==limit
 print(label,'RELATORS_PASS',len(relators),'GROUP_ORDER',len(seen),'TRANSITIONS',n)
 return seen
I=tuple(range(5))
verify_group('A5',('XYxyZxz','XYzyZxy','XzxZyzY'),((1,2,3,4,0),(2,0,4,1,3),(2,4,3,1,0)),I,lambda a,b:tuple(a[b[i]] for i in I),lambda a:tuple(a.index(i) for i in I),60)
p=29
ms=((0,28,1,13),(2,14,16,11),(24,28,4,18))
assert all((a*d-b*c)%p==1 for a,b,c,d in ms)
def mm(a,b):
 w,x,y,z=a;e,f,g,h=b
 return ((w*e+x*g)%p,(w*f+x*h)%p,(y*e+z*g)%p,(y*f+z*h)%p)
seen=verify_group('SL2_F29',('ZYXyxzx','ZyzYxyX','ZYXzxzy'),ms,(1,0,0,1),mm,lambda a:(a[3],-a[1]%p,-a[2]%p,a[0]),p*(p*p-1))
assert len({min(a,tuple(-x%p for x in a)) for a in seen})==12180
print('PSL2_F29_ORDER',12180)
print('NORMALIZED_LENGTH_21_OBSTRUCTION := COMPUTATION_PASS')
