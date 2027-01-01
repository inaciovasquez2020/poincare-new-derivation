"""Independent direct enumeration and relative shelling replay. Python 3.10+."""
import itertools as it, time, sys
if not __debug__: raise SystemExit('enable assertions')
print(sys.version)
start=time.monotonic()
bases={16:['0146','0149','016E','0189','018A','01AE','029D'],20:['0123','015I','0139','02DG','015C','027G','028D','019A','01AB']}
def bits(x):
 while x:
  b=x&-x
  yield b
  x-=b
def faces(t):return [t^v for v in bits(t)]
def edge(t):return [a+b for a,b in it.combinations(bits(t),2)]
def rotate(x,i):return ((x<<i)|(x>>(n-i)))&((1<<n)-1)
def union(S):
 r=0
 for t in S:r|=t
 return r
def fs(S):return set(f for t in S for f in faces(t))
def attach(t,Q):
 A=[f for f in faces(t) if f in fs(Q)]
 if not (1<=len(A)<=2):return None
 r=t^union(t^f for f in A)
 if any(u&t and not any((u&t)&f==u&t for f in A) for u in Q):return None
 return r
def solve(S,j):
 global states
 P=[t for t in K if t&S==t]
 e=1+(1<<j)
 L=[t for t in P if t&e==e]
 assert len(L)==4
 Q=[L[0]]
 while len(Q)<4:
  Q.append(next(t for t in L if t not in Q and attach(t,Q)))
 seen=set()
 def dfs(Q):
  global states
  if len(Q)>=2*union(Q).bit_count()-4:return Q
  k=frozenset(Q)
  if k in seen:return
  seen.add(k);states+=1
  if states>300000 or (states%256==0 and time.monotonic()-start>100):raise RuntimeError('INCOMPLETE')
  for t in sorted(P,key=lambda t:(union(Q)|t).bit_count()):
   if t not in k and 4*(2*(union(Q)|t).bit_count()-5-(len(Q)+1)) <= cap and attach(t,Q):
    r=dfs(Q+[t])
    if r:return r
 return dfs(Q)
def replay(Q):
 P=set(K);Z=1<<n;cost=[];M=[]
 for i,t in enumerate(Q):
  a=attach(t,Q[:i]) if i else t
  b=(t^a)|Z
  assert {s for s in P if s&a==a}=={a|f for f in faces(b)}
  assert not any(s&b==b for s in P)
  P={s for s in P if s&a!=a}|{b|f for f in faces(a)}
  M.append((a,b));cost.append(4*(len(P)-union(P).bit_count()-len(K)+n))
 assert min(cost[:-1])>=0 and cost[-1]==-4
 return M,cost
for n in [16,20]:
 K=sorted({rotate(sum(1<<int(x,36) for x in t),i) for t in bases[n] for i in range(n)})
 E={e:union(t for t in K if e&t==e) for e in edge((1<<n)-1)}
 J=[j for j in range(1,n//2+1) if E[(1<<j)+1].bit_count()==6]
 assert J==([4,5,6] if n==16 else [3,4,5,6,8,10])
 print(n,len(K),J)
 todo=set(J);states=0;earlier=[]
 for k in range(7,13):
  good=[]
  for c in it.combinations(range(n),k):
   S=sum(1<<x for x in c)
   if sum(u&S==u for u in E.values())<k-1:continue
   if sum(u&S==u for u in K)>=2*k-4:good.append(S)
  print('FILTER',k,len(good))
  if not good:continue
  if todo==set(J):
   assert len(good)==n and set(good)=={rotate(good[0],i) for i in range(n)}
   for S in good:
    assert sum(u&S==u for u in K)==2*k-4 and sum(u&S==u for u in E.values())==k-1
  for j in sorted(todo):
   U=E[1+(1<<j)]
   for S in good:
    if U&S!=U:continue
    cap=20 if j==10 else 16
    Q=solve(S,j)
    if Q:
     assert union(Q)==S and len(Q)==2*k-4
     assert not any(E[1+(1<<j)]&A==E[1+(1<<j)] for A in earlier)
     M,h=replay(Q)
     assert max(h)==cap
     print('WIN',n,j,k,len(Q),max(h),S,Q)
     print('DATA',n,j,M,h)
     todo.remove(j)
     break
  earlier+=good
  if not todo:break
 assert not todo
 print('STATES',states,'PASS')

