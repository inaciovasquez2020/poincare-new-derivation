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


from functools import lru_cache

LIMIT = 180
MAX_SUFFIX = 750000
MAX_PREFIX = 150000

X = M[1][(x,)]
vm = [sum(1 << a for a in t) for t in T]

vb = {
    sum(1 << a for a in A): A
    for k in (2, 3)
    for A in M[k]
}

center_edges = [
    (A, m, sum(1 << a for a in A))
    for A, m in M[2].items()
    if v in A
]

outer_edges = [
    (A, m, sum(1 << a for a in A))
    for A, m in M[2].items()
    if v not in A
]

center_faces = [
    (A, m, sum(1 << a for a in A))
    for A, m in M[3].items()
    if v in A
]

def union(z):
    u = 0
    while z:
        b = z & -z
        u |= vm[b.bit_length()-1]
        z ^= b
    return u

@lru_cache(maxsize=65536)
def transition(A, B):
    a, b = set(A), set(B)
    assert len(a | b) == 5 and not a & b
    old = mask(a | (b-{q}) for q in b)
    new = mask(b | (a-{q}) for q in a)
    return old, new

def radial_move(m):
    typ, A, B = m
    return v in A and (
        typ == "32" or
        (typ == "23" and x in B)
    )

def options2(z, radial):
    if radial:
        es = center_edges
        fs = center_faces
    else:
        # Before the escape, all exterior old-old
        # edges remain present. Any new edge
        # therefore contains v or x.
        assert z & exterior == exterior
        es = outer_edges
        fs = []
        seen = set()

        for t in decode(z & (V | X)):
            for a in (v, x):
                if a not in t:
                    continue

                A = tuple(b for b in t if b != a)

                if A not in seen:
                    seen.add(A)
                    fs.append((
                        A, M[3][A],
                        sum(1 << b for b in A)
                    ))

    for k, items in ((2, es), (3, fs)):
        for A, m, am in items:
            old = z & m

            if pc(old) != 5-k:
                continue

            B = vb.get(union(old) ^ am)

            if B is None or len(B) != 5-k:
                continue

            if z & M[5-k][B]:
                continue

            move = (str(5-k)+str(k), A, B)

            if radial_move(move) != radial:
                continue

            required, new = transition(A, B)

            if old != required:
                continue

            assert not z & new

            yield (z ^ old) | new, move

def phi(z):
    return sum(
        abs(pc(z & m)-4)
        for m in M[1].values()
        if z & m
    )

def removal(z):
    star = z & V

    if pc(star) != 4:
        return None

    B = tuple(
        a for a in range(17)
        if a != v and union(star) >> a & 1
    )

    if len(B) != 4 or z & bit[B]:
        return None

    assert star == mask(
        (v,) + f for f in C(B, 3)
    )

    return (z ^ star) | bit[B], ("41", (v,), B)

def J(z):
    return 2*pc(z & ~V) + pc(z & V)

class Guard(Exception):
    pass

start = time.monotonic()
P = {}
Q = {}
counts = co.Counter()
status = "INCOMPLETE"
witness = None

def guard():
    if time.monotonic()-start >= LIMIT:
        raise Guard("TIME")
    if len(Q) >= MAX_SUFFIX:
        raise Guard("SUFFIX_STATES")
    if len(P) >= MAX_PREFIX:
        raise Guard("PREFIX_STATES")

def prefix_path(z):
    path = []
    while z is not None:
        z, m = P[z]
        path.append(m)
    return list(reversed(path))

def suffix_path(z, final=None):
    path = [] if final is None else [final]

    while True:
        p, m, escaped = Q[z]
        path.append(m)
        z = p
        if escaped:
            break

    return prefix_path(z) + list(reversed(path))

try:
    print("=== PHASE A: EXACT RADIAL PREFIX ===",
          flush=True)

    stack = [
        (
            (O ^ bit[s]) |
              mask(f+(x,) for f in C(s, 3)),
            None,
            ("14", s, (x,))
        )
        for s in seeds
    ]

    endpoints = set()
    removed = 0

    while stack:
        z, p, m = stack.pop()

        if z in P:
            continue

        if len(P) % 128 == 0:
            guard()

        P[z] = (p, m)

        assert z & exterior == exterior
        assert pc(z) >= 105

        if pc(z & V) == 4:
            r = removal(z)

            if r:
                endpoints.add(r[0])
                removed += 1
                assert phi(r[0]) == 352

            continue

        for y, m in options2(z, True):
            if y not in P:
                stack.append((y, z, m))

    assert len(P) == 136256
    assert removed == 26
    assert endpoints == {cone}

    print("RADIAL_PREFIX := PASS", len(P),
          flush=True)

    roots = sorted(
        P,
        key=lambda z: (pc(z), pc(z & V), z)
    )

    print("=== PHASE B: DIRECT ONE-ESCAPE TEST ===",
          flush=True)

    for z in roots:
        guard()

        for y, m in options2(z, False):
            counts["direct_edges"] += 1

            if pc(y) <= 104:
                witness = prefix_path(z) + [m]
                break

            r = removal(y)

            if r and pc(r[0]) <= 103:
                witness = prefix_path(z) + [m, r[1]]
                break

        counts["direct_prefixes_completed"] += 1

        if witness:
            break

    if not witness:
        print("DIRECT_ONE_ESCAPE := EXHAUSTED",
              flush=True)

        print("=== PHASE C: RADIAL SUFFIX SEARCH ===",
              flush=True)

        for z in roots:
            guard()

            for y, m in options2(z, False):
                counts["escape_edges"] += 1

                stack = [(y, z, m, True)]

                while stack:
                    u, p, move, escaped = stack.pop()

                    if u in P:
                        counts["radial_reentry_pruned"] += 1
                        continue

                    if u in Q:
                        continue

                    if len(Q) % 128 == 0:
                        guard()

                    Q[u] = (p, move, escaped)

                    if pc(u) <= 104:
                        witness = suffix_path(u)
                        break

                    if J(u) > 208:
                        counts["J_pruned"] += 1
                        continue

                    if pc(u & V) == 4:
                        r = removal(u)

                        if r and pc(r[0]) <= 103:
                            witness = suffix_path(u, r[1])
                            break

                        continue

                    opts = list(options2(u, True))

                    # Explore contractions first.
                    opts.sort(
                        key=lambda q: (
                            q[1][0] != "32",
                            pc(q[0])
                        ),
                        reverse=True
                    )

                    for yy, mm in opts:
                        if yy not in Q and yy not in P:
                            stack.append((
                                yy, u, mm, False
                            ))

                    if len(Q) % 50000 == 0:
                        print(
                            "SUFFIX_STATES", len(Q),
                            "J_PRUNED", counts["J_pruned"],
                            flush=True
                        )

                if witness:
                    break

            counts["suffix_prefixes_completed"] += 1

            if witness:
                break

    status = (
        "WITNESS_FOUND" if witness else
        "EXHAUSTED_ONE_NONRADIAL_ESCAPE"
    )

except Guard as e:
    status = "INCOMPLETE_RESOURCE_GUARD_" + str(e)

profile = []

if witness:
    print("=== INDEPENDENT WITNESS REPLAY ===",
          flush=True)

    K = set(K0)
    escapes = 0

    for i, (typ, A, B) in enumerate(witness):
        if typ in ("23", "32"):
            escapes += int(
                not radial_move((typ, A, B))
            )

        A, B = set(A), set(B)

        assert len(A | B) == 5
        assert not A & B

        old = {
            t for t in K if A <= set(t)
        }

        assert old == {
            tuple(sorted(A | (B-{b})))
            for b in B
        }

        assert not any(B <= set(t) for t in K)

        K = (K-old) | {
            tuple(sorted(B | (A-{a})))
            for a in A
        }

        assert set(co.Counter(
            f for t in K for f in C(t, 3)
        ).values()) == {2}

        degrees = co.Counter(
            a for t in K for a in t
        )

        value = sum(
            abs(n-4) for n in degrees.values()
        )

        profile.append({
            "step": i+1,
            "move": typ,
            "vertices": len(degrees),
            "tetrahedra": len(K),
            "phi": value
        })

    assert escapes == 1
    assert profile[-1]["phi"] < 352

    print("EXACT_WITNESS_REPLAY := PASS",
          flush=True)

receipt = {
    "status": status,
    "initial_phi": 352,
    "center": v,
    "prefix_states": len(P),
    "suffix_states": len(Q),
    "counts": dict(counts),
    "pruning_bound": 208,
    "elapsed": time.monotonic()-start,
    "limits": {
        "seconds": LIMIT,
        "suffix_states": MAX_SUFFIX,
        "prefix_states": MAX_PREFIX
    },
    "witness": witness,
    "profile": profile,
    "global_poincare": "OPEN"
}

Path(__file__).with_name(
    "VERIFICATION.json"
).write_text(
    json.dumps(receipt, indent=2)+"\n"
)

print(json.dumps(receipt, indent=2))

if status.startswith("INCOMPLETE"):
    sys.exit(124)
