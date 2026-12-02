import itertools as it, collections as co, json, sys, time
from pathlib import Path
start=time.monotonic(); LIMIT=40
# Exact Z[phi], phi^2=phi+1; coordinates scaled by two.
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1]
def neg(a):return -a[0],-a[1]
def dot(a,b):
    z=(0,0)
    for x,y in zip(a,b):z=add(z,mul(x,y))
    return z
Z=(0,0); O=(1,0); P=(0,1); Q=(-1,1)
V=set()
for i in range(4):
    for s in [-2,2]:V.add(tuple((s,0) if j==i else Z for j in range(4)))
for signs in it.product([-1,1],repeat=4):V.add(tuple((s,0) for s in signs))
for p in it.permutations(range(4)):
    if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2:continue
    for signs in it.product([-1,1],repeat=3):
        a=(Z,)+tuple(x if s==1 else neg(x) for x,s in zip((O,P,Q),signs));V.add(tuple(a[i] for i in p))
V=sorted(V); assert len(V)==120 and all(dot(v,v)==(4,0) for v in V)
E={e for e in it.combinations(range(120),2) if dot(V[e[0]],V[e[1]])==(0,2)}
N=[set() for _ in V]
for a,b in E:N[a].add(b);N[b].add(a)
F={(a,b,c) for a,b in E for c in N[a]&N[b] if c>b}
K=frozenset((a,b,c,d) for a,b,c in F for d in N[a]&N[b]&N[c] if d>c)
assert (len(E),len(F),len(K))==(720,1200,600)

def idx(K,k):
    D=co.defaultdict(list)
    for t in K:
        for f in it.combinations(t,k):D[f].append(t)
    return D

def tet(*a):return tuple(sorted(a))
def degree(K):return co.Counter(v for t in K for v in t)
def phi(K):return sum(abs(d-4) for d in degree(K).values())
def verify(K):assert set(map(len,idx(K,3).values()))=={2}
verify(K); assert set(map(len,idx(K,2).values()))=={5};assert set(degree(K).values())=={20};assert phi(K)==1920
# Every clique tetrahedron is a supporting facet: its vertex sum is a normal.
# All dot values are compared exactly by squaring rational integer terms.
def positive(z):
    a,b=z; u=2*a+b; v=b
    if v==0:return u>0
    if u>=0 and v>0:return True
    if u<=0 and v<0:return False
    return (5*v*v>u*u) if v>0 else (u*u>5*v*v)
for t in K:
    n=tuple(__import__('functools').reduce(add,(V[i][j] for i in t),Z) for j in range(4)); h=dot(n,V[t[0]])
    assert all(dot(n,V[i])==h for i in t)
    assert all(positive(add(h,neg(dot(n,v)))) for i,v in enumerate(V) if i not in t)

def upsites(K):
    edges=idx(K,2)
    for abc,ts in sorted(idx(K,3).items()):
        d,e=sorted(next(v for v in t if v not in abc) for t in ts)
        if (d,e) not in edges:yield abc+(d,e)
def downsites(K):
    faces=idx(K,3)
    for de,ts in sorted(idx(K,2).items()):
        if len(ts)==3:
            abc=tuple(sorted(set(v for t in ts for v in t)-set(de)))
            if len(abc)==3 and abc not in faces:yield abc+de

def apply(K,site,rev=False):
    a,b,c,d,e=site
    old={tet(a,b,c,d),tet(a,b,c,e)};new={tet(a,b,d,e),tet(a,c,d,e),tet(b,c,d,e)}
    if rev:old,new=new,old
    assert old<=K and not new&K
    return frozenset((K-old)|new)
U=list(upsites(K)); assert len(U)==1200
first=U[0]; L=apply(K,first); assert list(downsites(L))==[first]
# Regular 600-cell flag transitivity reduces the first move to one representative.
# Search all second moves and all 3-contraction tails from that representative.
second_count=0; nodes=[0,0,0,0]; witness=None; best=0; status='EXHAUSTED_TWO_EXPANSION_THREE_CONTRACTION';
def search(M,path,depth):
    global best
    if time.monotonic()-start>LIMIT:raise TimeoutError
    nodes[depth]+=1
    best=max(best,depth)
    if depth==3:return path
    for s in downsites(M):
        out=search(apply(M,s,True),path+[s],depth+1)
        if out is not None:return out
    return None
try:
    for s in upsites(L):
        second_count+=1
        tail=search(apply(L,s),[],0)
        if tail is not None:
            witness=[first,s]+tail;status='WITNESS_FOUND';break
except TimeoutError:status='INCOMPLETE_TIMEOUT'
if witness:
    M=K; profile=[phi(M)]
    for i,s in enumerate(witness):
        M=apply(M,s,i>=2);verify(M);profile.append(phi(M))
    assert profile==[1920,1924,1928,1924,1920,1916]
else:profile=None
receipt=dict(result='COMPUTATION_PASS' if status!='INCOMPLETE_TIMEOUT' else status,search_status=status,python=sys.version,elapsed=time.monotonic()-start,vertices=len(V),edges=len(E),triangles=len(F),tetrahedra=len(K),supporting_facets=len(K),edge_incidence=5,vertex_degree=20,phi=1920,initial_legal_expansions=len(U),initial_legal_contractions=len(list(downsites(K))),first_expansion=list(first),first_expansion_legal_contractions=len(list(downsites(L))),second_expansions_examined=second_count,contraction_nodes_by_depth=nodes,witness=witness,defect_profile=profile,global_poincare='OPEN')
print(json.dumps(receipt,indent=2));root=Path(__file__).resolve().parent;(root/'VERIFICATION.json').write_text(json.dumps(receipt,indent=2)+'\n');(root/'tetrahedra.json').write_text(json.dumps(sorted(K))+'\n')
sys.exit(124 if status=='INCOMPLETE_TIMEOUT' else 0)
