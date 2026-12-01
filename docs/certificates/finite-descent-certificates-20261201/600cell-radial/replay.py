import collections as co, hashlib, itertools as it, json, pathlib, sys, time
root=pathlib.Path(__file__).resolve().parent
start=time.monotonic()
raw=(root/'tetrahedra.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='270e8a978fa4c8b5655b78bbcc43465f0ae898c4cab5ad9d5af0095d2a41ec4c'
K=set(map(tuple,json.loads(raw))); K0=set(K); v=0
path=[
 ('23',(0,33,42,34,39)),
 ('23',(0,38,41,34,35)),
 ('23',(0,33,41,34,40)),
 ('32',(34,35,40,0,41)),
 ('32',(34,39,40,0,33)),
 ('23',(0,34,38,35,37)),
 ('32',(35,37,44,0,38)),
 ('23',(0,37,42,34,36)),
 ('32',(34,36,39,0,42)),
 ('23',(0,39,40,34,43)),
 ('32',(34,35,43,0,40)),
 ('32',(34,36,43,0,39)),
 ('23',(0,34,36,37,43)),
 ('32',(35,37,43,0,34)),
 ('32',(37,43,44,0,36)),
 ('41',(0,35,37,43,44)),
]
def tet(*a):return tuple(sorted(a))
def counts(K,k):return co.Counter(f for t in K for f in it.combinations(t,k))
def validate(K):
    assert all(len(t)==4 and tuple(sorted(set(t)))==t for t in K)
    assert set(counts(K,3).values())=={2}
    ds=counts(K,1);assert min(ds.values())>=4
    phi=sum(abs(d-4) for d in ds.values())
    assert phi==4*(len(K)-len(ds))
    return {'tets':len(K),'vertices':len(ds),'center_degree':ds[(v,)],'phi':phi}
exterior={t for t in K if v not in t}; oldstar=K-exterior
boundary={f for f,n in counts(oldstar,3).items() if n==1}
assert len(oldstar)==20 and len(boundary)==20
assert len(K)==600 and set(counts(K,2).values())=={5}
profile=[validate(K)]
for m,s in path:
    assert time.monotonic()-start<30,'INCOMPLETE_TIMEOUT'
    assert len(set(s))==5
    a,b,c,d,e=s; fs=counts(K,3); es=counts(K,2)
    if m in ('23','32'):
        A={tet(a,b,c,d),tet(a,b,c,e)}
        B={tet(a,b,d,e),tet(a,c,d,e),tet(b,c,d,e)}
        if m=='23':
            assert v in (a,b,c) and fs[tet(a,b,c)]==2 and es[tet(d,e)]==0
        else:
            assert v in (d,e) and es[tet(d,e)]==3 and fs[tet(a,b,c)]==0
            A,B=B,A
    else:
        center,*outer=s
        assert m=='41' and center==v
        A={tet(center,*f) for f in it.combinations(outer,3)}; B={tet(*outer)}
        assert A=={t for t in K if center in t}
    assert A<=K and not B&K
    assert all(v in t for t in A)
    K=(K-A)|B
    assert exterior<=K
    q=validate(K); assert q['phi']-profile[-1]['phi']=={'23':4,'32':-4,'41':-8}[m]
    profile.append(q)
replacement=K-exterior
assert len(replacement)==16 and len(K)==596 and not any(v in t for t in K)
assert {f for f,n in counts(replacement,3).items() if n==1}==boundary
assert all(n in (1,2) for n in counts(replacement,3).values())
assert set(counts(replacement,1))==set(counts(oldstar,1))-{(v,)}
assert profile[-1]['phi']==1908 and max(p['phi'] for p in profile)==1932
receipt=dict(result='COMPUTATION_PASS',python=sys.version,source_sha256=hashlib.sha256(raw).hexdigest(),moves=dict(co.Counter(m for m,s in path)),path=path,profile=profile,old_star_tets=len(oldstar),replacement_tets=len(replacement),boundary_triangles=len(boundary),exterior_preserved=len(exterior),net_phi_drop=12,elapsed=time.monotonic()-start,global_poincare='OPEN')
(root/'VERIFICATION.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
