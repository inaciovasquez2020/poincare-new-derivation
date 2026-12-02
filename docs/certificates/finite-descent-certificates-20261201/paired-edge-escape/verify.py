import itertools as it, collections as co, random, time, json, sys
from pathlib import Path
start=time.monotonic(); rng=random.Random(20261201)
LIMIT=40; MAX_STATES=250; MAX_TETS=100

def tet(*v): return tuple(sorted(v))
def index(K,k):
    D=co.defaultdict(list)
    for t in sorted(K):
        for f in it.combinations(t,k): D[f].append(t)
    return D

def phi(K): return sum(abs(n-4) for n in co.Counter(v for t in K for v in t).values())
def valid(K):
    assert all(len(set(t))==4 for t in K)
    assert set(map(len,index(K,3).values()))=={2}

def move(K,old,new):
    old=set(old); new=set(new)
    assert old<=K and not new&K and len(old-new)==len(old)
    L=(K-old)|new; valid(L); return frozenset(L)

def up(K,a,b,c,d,e):
    F=index(K,3); E=index(K,2)
    assert len(set((a,b,c,d,e)))==5 and len(F[tet(a,b,c)])==2 and tet(d,e) not in E
    return move(K,[tet(a,b,c,d),tet(a,b,c,e)],[tet(a,b,d,e),tet(a,c,d,e),tet(b,c,d,e)])
def down(K,a,b,c,d,e):
    F=index(K,3); E=index(K,2)
    assert len(set((a,b,c,d,e)))==5 and len(E[tet(d,e)])==3 and tet(a,b,c) not in F
    return move(K,[tet(a,b,d,e),tet(a,c,d,e),tet(b,c,d,e)],[tet(a,b,c,d),tet(a,b,c,e)])
def remove(K,a,b,c,d,e):
    assert len(set((a,b,c,d,e)))==5
    old={tet(e,*f) for f in it.combinations((a,b,c,d),3)}
    assert {t for t in K if e in t}==old
    return move(K,old,[tet(a,b,c,d)])
def insert(K,t):
    x=max(v for q in K for v in q)+1
    return move(K,[t],[tet(x,*f) for f in it.combinations(t,3)])
def joins(m,n):
    return frozenset(tet(a,(a+1)%m,m+b,m+(b+1)%n) for a in range(m) for b in range(n))
def ups(K,F,E):
    for abc,ts in F.items():
        if len(ts)!=2: continue
        d,e=sorted(next(v for v in t if v not in abc) for t in ts)
        if tet(d,e) not in E: yield abc,d,e

def opposite(E,b,c,a,d,e):
    star=E[tet(b,c)]; assert len(star)==4
    xs=set(v for t in star for v in t)-{a,b,c,d,e}
    assert len(xs)==1
    x=next(iter(xs))
    assert set(star)=={tet(a,b,c,d),tet(a,b,c,e),tet(b,c,x,d),tet(b,c,x,e)}
    return x

def audit(K,stats):
    if time.monotonic()-start>LIMIT: raise TimeoutError
    valid(K); F=index(K,3); E=index(K,2); p=phi(K); stats['states']+=1
    any_pair=False; legalups=0
    for abc,d,e in ups(K,F,E):
        legalups+=1
        for c in abc:
            a,b=[v for v in abc if v!=c]
            if len(E[tet(a,c)])!=4 or len(E[tet(b,c)])!=4: continue
            any_pair=True; stats['paired_witnesses']+=1
            x=opposite(E,b,c,a,d,e); y=opposite(E,a,c,b,d,e)
            L=up(K,a,b,c,d,e); M=down(L,x,d,e,b,c)
            assert phi(L)==p+4 and phi(M)==p
            if x!=y:
                N=down(M,y,d,e,a,c); assert phi(N)==p-4
                stats['distinct_chord']+=1
            else:
                assert sum(c in t for t in K)==6
                N=remove(M,a,x,d,e,c); assert phi(N)==p-8
                stats['equal_chord']+=1
    stats['states_with_pair']+=int(any_pair)
    stats['states_with_legal23_without_pair']+=int(legalups>0 and not any_pair)
    deg=co.Counter(v for t in K for v in t)
    legal32=any(len(ts)==3 and tuple(sorted(set(v for t in ts for v in t)-set(edge))) not in F for edge,ts in E.items())
    if not any_pair and not legal32 and min(deg.values())>4 and p>0:
        stats['stalled_without_pair']+=1
        if 'example' not in stats: stats['example']=[list(t) for t in sorted(K)]

def random_step(K):
    F=index(K,3); E=index(K,2); choices=[]
    for abc,d,e in ups(K,F,E): choices.append(('23',abc+(d,e)))
    for edge,ts in E.items():
        if len(ts)==3:
            abc=tuple(sorted(set(v for t in ts for v in t)-set(edge)))
            if len(abc)==3 and abc not in F: choices.append(('32',abc+edge))
    D=co.defaultdict(list)
    for t in K:
        for v in t:D[v].append(t)
    for v,ts in D.items():
        if len(ts)==4:
            q=tuple(sorted(set(w for t in ts for w in t)-{v}))
            if len(q)==4 and q not in K: choices.append(('41',q+(v,)))
    if len(K)<MAX_TETS-3:
        choices.extend(('14',t) for t in sorted(K))
    if len(K)>=MAX_TETS-3: choices=[c for c in choices if c[0] in ('32','41')]
    if not choices:return K
    kind,site=rng.choice(choices)
    return {'23':up,'32':down,'41':remove,'14':lambda K,*t:insert(K,t)}[kind](K,*site)

stats={}; result='COMPUTATION_PASS'
try:
    j=co.Counter()
    for m in range(3,11):
        for n in range(m,11):audit(joins(m,n),j)
    stats['cycle_joins']=dict(j)
    r=co.Counter(); K=joins(4,4); seen=set()
    for i in range(MAX_STATES):
        if K not in seen: seen.add(K); audit(K,r)
        K=random_step(K)
    stats['random_walk']=dict(r)
except TimeoutError:result='INCOMPLETE_TIMEOUT'
receipt=dict(result=result,python=sys.version,seed=20261201,max_steps=MAX_STATES,max_tets=MAX_TETS,time_limit=LIMIT,elapsed=time.monotonic()-start,**stats)
print(json.dumps(receipt,indent=2)); Path(__file__).with_name('VERIFICATION.json').write_text(json.dumps(receipt,indent=2)+'\n')
sys.exit(0 if result=='COMPUTATION_PASS' else 124)
