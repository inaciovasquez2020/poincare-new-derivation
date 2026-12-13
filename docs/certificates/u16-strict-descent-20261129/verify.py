from itertools import combinations
from collections import Counter, defaultdict
import hashlib
import json

C = lambda x: tuple(sorted(x))

BASES = (
    (0,1,4,6), (0,1,4,9), (0,1,6,14),
    (0,1,8,9), (0,1,8,10), (0,1,10,14),
    (0,2,9,13)
)

K = frozenset(
    C((v+k)%16 for v in b)
    for b in BASES for k in range(16)
)

def digest(T):
    return hashlib.sha256(
        "\n".join(
            " ".join(map(str,t)) for t in sorted(T)
        ).encode()
    ).hexdigest()

assert len(K) == 104
assert digest(K) == (
    "4e4e4e280195ff124ceb19c5ca0934a3f"
    "5829b94ed9a45ca25537d89bf907ccb"
)

def connected(adj):
    seen = {next(iter(adj))}
    todo = list(seen)
    while todo:
        for q in adj[todo.pop()]-seen:
            seen.add(q)
            todo.append(q)
    return len(seen) == len(adj)

def check(T):
    F = Counter(f for t in T for f in combinations(t,3))
    E = Counter(e for t in T for e in combinations(t,2))
    V = {v for t in T for v in t}

    assert all(n == 2 for n in F.values())

    for v in V:
        L = {
            tuple(w for w in t if w != v)
            for t in T if v in t
        }

        le = defaultdict(list)

        for t in L:
            for e in combinations(t,2):
                le[e].append(t)

        assert all(len(ts) == 2 for ts in le.values())

        lv = {w for t in L for w in t}
        assert len(lv)-len(le)+len(L) == 2

        adj = defaultdict(set)
        for a,b in le.values():
            adj[a].add(b)
            adj[b].add(a)

        assert set(adj) == L
        assert connected(adj)

        for w in lv:
            graph = defaultdict(set)

            for t in L:
                if w in t:
                    a,b = [x for x in t if x != w]
                    graph[a].add(b)
                    graph[b].add(a)

            assert all(len(ns) == 2 for ns in graph.values())
            assert connected(graph)

    assert len(V)-len(E)+len(F)-len(T) == 0

    return len(V),len(E),len(F),len(T)

def step(T,m):
    k,a,b = m

    assert k in (23,32)
    assert len(a) == 3 and len(b) == 2
    assert not set(a)&set(b)

    A = {C((*f,*b)) for f in combinations(a,2)}
    B = {C((*a,v)) for v in b}

    old,new = (B,A) if k == 23 else (A,B)

    assert old <= T
    assert not new&T

    forbidden = b if k == 23 else a
    internal = a if k == 23 else b

    assert not any(
        set(forbidden) <= set(t) for t in T
    )

    assert {
        t for t in T if set(internal) <= set(t)
    } == old

    U = frozenset((T-old)|new)

    assert len(U)-len(T) == (1 if k == 23 else -1)

    return U

def bits(n):
    return tuple(i for i in range(17) if n>>i&1)

RAW = """
23 41984 65600
32 41984 66048
23 9280 69632
23 5184 65664
32 9280 98304
32 5184 65664
23 13312 65540
32 13312 65600
23 5124 65544
32 5124 73728
23 5128 65664
32 5128 65540
23 4232 65552
32 4232 66560
23 4120 67584
32 4120 65664
23 6152 65568
23 2072 73728
32 6152 65568
32 2072 69632
23 10256 65792
32 10256 65544
23 2320 66560
32 2320 73728
23 1296 65568
32 1296 67584
23 304 73728
32 304 66560
23 8464 67584
23 8480 65664
32 67712 8448
23 8240 69632
23 10368 81920
32 81952 8320
32 8240 69632
23 33856 8320
32 8832 33792
32 12416 1088
32 8336 4160
32 8321 33280
23 2088 4160
32 4672 2080
32 20544 544
"""

PATH = [
    (int(k),bits(int(a)),bits(int(b)))
    for k,a,b in (
        line.split() for line in RAW.strip().splitlines()
    )
]

SEED = (9,10,13,15)

assert len(PATH) == 43
assert Counter(k for k,a,b in PATH) == {23:20,32:23}

def stabilize(t):
    assert t in K
    return frozenset(
        (K-{t}) |
        {C((*f,16)) for f in combinations(t,3)}
    )

F = defaultdict(list)
for t in K:
    for f in combinations(t,3):
        F[f].append(t)

adj = defaultdict(list)
for a,b in F.values():
    adj[a].append(b)
    adj[b].append(a)

parent = {SEED:None}
queue = [SEED]

for a in queue:
    for b in sorted(adj[a]):
        if b not in parent:
            parent[b] = a
            queue.append(b)

assert len(parent) == 104

total = 0
peak = 107
distances = Counter()
start = check(K)

for s in sorted(K):
    U = stabilize(s)
    check(U)
    a = s
    distance = 0

    while a != SEED:
        b = parent[a]
        f = C(set(a)&set(b))

        x, = set(a)-set(f)
        y, = set(b)-set(f)

        for m in (
            (23,f,C((16,y))),
            (32,f,C((16,x)))
        ):
            U = step(U,m)
            check(U)
            total += 1
            peak = max(peak,len(U))

        assert U == stabilize(b)

        a = b
        distance += 1

    for m in PATH:
        U = step(U,m)
        check(U)
        total += 1
        peak = max(peak,len(U))

    final = check(U)

    assert final == (17,121,208,104)

    assert digest(U) == (
        "889620f16a828c22c70c93fb416cab73"
        "4172f72d01c6ed7bc7fed1ff0e688141"
    )

    assert 4*(final[3]-final[0]) < 4*(start[3]-start[0])
    distances[distance] += 1

assert total == 5302
assert peak == 110
assert max(distances) == 6
assert dict(distances) == {
    0:1,1:4,2:9,3:17,4:31,5:34,6:8
}

print(json.dumps({
    "status":"COMPUTATION_PASS",
    "initial_f_vector":start,
    "final_f_vector":final,
    "initial_sha256":digest(K),
    "final_sha256":digest(U),
    "initial_phi":352,
    "final_phi":348,
    "initial_g2":66,
    "final_g2":63,
    "stabilization_sites_verified":104,
    "exact_move_checks":total,
    "max_intermediate_tetrahedra":peak,
    "max_total_moves":56,
    "transport_distances":dict(sorted(distances.items())),
    "lean_verification":"NOT_RUN",
    "universal_stabilized_descent":"OPEN",
    "global_poincare_independent":"OPEN"
}, indent=2, sort_keys=True))
