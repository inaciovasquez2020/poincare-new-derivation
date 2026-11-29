from itertools import combinations, product
from collections import Counter, defaultdict
import hashlib
import json

def C(xs):
    return tuple(sorted(xs))

def require(h, msg):
    if not h:
        raise RuntimeError(msg)

def connected(adj):
    if not adj:
        return False

    seen = {next(iter(adj))}
    todo = list(seen)

    while todo:
        for q in adj[todo.pop()] - seen:
            seen.add(q)
            todo.append(q)

    return len(seen) == len(adj)

def incidence(T):
    F = defaultdict(list)
    E = defaultdict(list)
    V = defaultdict(list)

    for t in sorted(T):
        require(
            len(t) == 4 and len(set(t)) == 4 and t == C(t),
            "BAD_TETRAHEDRON"
        )

        for f in combinations(t,3):
            F[f].append(t)

        for e in combinations(t,2):
            E[e].append(t)

        for v in t:
            V[v].append(t)

    return F,E,V

def check(T):
    F,E,V = incidence(T)

    require(
        all(len(ts) == 2 for ts in F.values()),
        "FACE_INCIDENCE"
    )

    dual = {t:set() for t in T}

    for a,b in F.values():
        dual[a].add(b)
        dual[b].add(a)

    require(connected(dual), "DUAL_DISCONNECTED")

    for v,ts in V.items():
        L = {
            tuple(x for x in t if x != v)
            for t in ts
        }

        le = defaultdict(list)

        for tri in L:
            for e in combinations(tri,2):
                le[e].append(tri)

        lv = {x for t in L for x in t}

        require(
            all(len(inc) == 2 for inc in le.values()),
            "LINK_EDGE_INCIDENCE"
        )

        require(
            len(lv)-len(le)+len(L) == 2,
            "LINK_EULER"
        )

        adj = {t:set() for t in L}

        for a,b in le.values():
            adj[a].add(b)
            adj[b].add(a)

        require(
            connected(adj),
            "LINK_DISCONNECTED"
        )

        for w in lv:
            G = defaultdict(set)

            for t in L:
                if w in t:
                    a,b = [x for x in t if x != w]
                    G[a].add(b)
                    G[b].add(a)

            require(
                all(len(ns) == 2 for ns in G.values())
                and connected(G),
                "LINK_VERTEX_NOT_CYCLE"
            )

    phi = 4*(len(T)-len(V))

    require(
        len(V)-len(E)+len(F)-len(T) == 0
        and phi >= 0,
        "COUNTS"
    )

    return F,E,V,phi

def cut_cap(T,M,F,V,phi):
    barrier = set(combinations(M,3))
    adj = {t:set() for t in T}

    for f,(a,b) in F.items():
        if f not in barrier:
            adj[a].add(b)
            adj[b].add(a)

    remaining = set(T)
    parts = []

    while remaining:
        seed = min(remaining)
        seen = {seed}
        todo = [seed]

        while todo:
            for q in adj[todo.pop()]-seen:
                seen.add(q)
                todo.append(q)

        parts.append(seen)
        remaining -= seen

    require(
        len(parts) == 2,
        "CUT_COMPONENTS"
    )

    A,B = parts

    require(
        all(
            (F[f][0] in A) != (F[f][1] in A)
            for f in barrier
        ),
        "CUT_FACE_SIDES"
    )

    require(
        {v for t in A for v in t}
        & {v for t in B for v in t}
        == set(M),
        "CUT_VERTEX_OVERLAP"
    )

    _,_,VA,pA = check(A|{M})
    _,_,VB,pB = check(B|{M})

    require(
        len(V) == len(VA)+len(VB)-4,
        "CUT_F0"
    )

    require(
        len(T) == len(A|{M})+len(B|{M})-2,
        "CUT_F3"
    )

    require(
        phi == pA+pB+8
        and max(pA,pB) < phi,
        "CUT_PHI"
    )

def audit(name,T):
    F,E,V,phi = check(T)
    vs = sorted(V)

    simplices = {frozenset()}

    for t in T:
        for k in range(1,5):
            simplices.update(
                map(frozenset,combinations(t,k))
            )

    def link(s):
        return {
            q-s for q in simplices if s <= q
        }

    missing3 = {
        t for t in combinations(vs,3)
        if t not in F
        and all(e in E for e in combinations(t,2))
    }

    missing4 = {
        t for t in combinations(vs,4)
        if t not in T
        and all(f in F for f in combinations(t,3))
    }

    for M in sorted(missing4):
        cut_cap(T,M,F,V,phi)

    links = {
        v:link(frozenset({v}))
        for v in vs
    }

    counts = Counter()
    dims = Counter()

    for (u,v),ts in E.items():
        e = frozenset({u,v})
        d = len(ts)

        obstruction = (
            links[u] & links[v]
        ) - link(e)

        minimal = [
            s for s in obstruction
            if all(
                s-{w} not in obstruction
                for w in s
            )
        ]

        for s in minimal:
            w = C(e|s)
            dims[len(s)-1] += 1

            if len(s) == 1:
                require(
                    w in missing3,
                    "OBSTRUCTION_TRIANGLE"
                )

            elif len(s) == 2:
                require(
                    w in missing4,
                    "OBSTRUCTION_TETRAHEDRON"
                )

            elif len(s) == 3:
                require(
                    T == set(combinations(w,4)),
                    "OBSTRUCTION_BOUNDARY5"
                )

            else:
                raise RuntimeError(
                    "OBSTRUCTION_DIMENSION"
                )

        if not missing4 and len(T) != 5:
            require(
                bool(obstruction) ==
                any(set(e) <= set(m) for m in missing3),
                "LINK_REDUCTION"
            )

        if not obstruction:
            out = [
                C(u if x == v else x for x in t)
                for t in T
                if not e <= set(t)
            ]

            require(
                len(set(out)) == len(out),
                "CONTRACTION_DUPLICATE"
            )

            _,_,W,p = check(set(out))

            require(
                len(W) == len(V)-1
                and phi-p == 4*(d-1),
                "CONTRACTION_COST"
            )

            counts["link_condition_contractions"] += 1

        if d == 3:
            counts["degree_three_edges"] += 1

            tri = C(
                {x for t in ts for x in t}-e
            )

            require(
                len(tri) == 3
                and set(ts) == {
                    C((*p,u,v))
                    for p in combinations(tri,2)
                },
                "DEGREE3_FAN"
            )

            if tri not in F:
                out = (T-set(ts)) | {
                    C((*tri,u)),
                    C((*tri,v))
                }

                _,_,_,p = check(out)

                require(
                    p == phi-4,
                    "MOVE32_COST"
                )

                counts["legal_32"] += 1

            else:
                counts["blocked_32"] += 1

                for a in e:
                    tet = C((*tri,a))

                    if tet in T:
                        require(
                            len(V[a]) == 4,
                            "DEGREE4_STAR"
                        )

                        counts["degree4_endpoint"] += 1

                    else:
                        require(
                            tet in missing4,
                            "BLOCKED32_MISSING_TET"
                        )

                        counts["missing_tet_endpoint"] += 1

    row = dict(
        name=name,
        f_vector=[
            len(V),len(E),len(F),len(T)
        ],
        phi=phi,
        missing_triangles=len(missing3),
        missing_tetrahedra=len(missing4),
        min_edge_incidence=min(map(len,E.values())),
        edges_in_missing_triangle=sum(
            any(set(e) <= set(m) for m in missing3)
            for e in E
        ),
        counts=dict(counts),
        minimal_obstruction_dimensions=dict(dims)
    )

    print(json.dumps(row,sort_keys=True))
    return row

# Published U(16) construction.

bases = (
    (0,1,4,6),
    (0,1,4,9),
    (0,1,6,14),
    (0,1,8,9),
    (0,1,8,10),
    (0,1,10,14),
    (0,2,9,13)
)

U = {
    C((v+k)%16 for v in b)
    for b in bases
    for k in range(16)
}

sha = hashlib.sha256(
    "\n".join(
        " ".join(map(str,t))
        for t in sorted(U)
    ).encode()
).hexdigest()

require(
    sha ==
    "4e4e4e280195ff124ceb19c5ca0934a3f5829b94ed9a45ca25537d89bf907ccb",
    "U16_SHA"
)

print("U16_SOURCE_INTEGRITY := PASS")

# Boundary of the four-simplex.

D = set(combinations(range(5),4))

# Six-vertex stacked sphere.

t = min(D)

S = (D-{t}) | {
    C((*f,5))
    for f in combinations(t,3)
}

# Boundary of the four-dimensional cross-polytope.

Q = {
    tuple(2*i+b[i] for i in range(4))
    for b in product(range(2),repeat=4)
}

# Connected sum of two cross-polytope boundaries.

t = min(Q)
q = min(Q)

remap = dict(zip(q,t))
fresh = iter(range(8,12))

remap.update({
    v:next(fresh)
    for v in range(8)
    if v not in q
})

QQ = (Q-{t}) | {
    C(remap[v] for v in s)
    for s in Q-{q}
}

# Join C3 * C4: positive control for legal 3->2 moves.

J = {
    C((a,(a+1)%3,3+b,3+(b+1)%4))
    for a in range(3)
    for b in range(4)
}

fixtures = [
    ("boundary4",D),
    ("stacked6",S),
    ("cross_polytope",Q),
    ("cross_polytope_sum",QQ),
    ("C3_join_C4",J),
    ("U16",U)
]

rows = [
    audit(name,T)
    for name,T in fixtures
]

require(
    rows[1]["missing_tetrahedra"] == 1
    and rows[3]["missing_tetrahedra"] == 1,
    "MISSING_TET_FIXTURES"
)

require(
    rows[4]["counts"].get("legal_32",0) == 4,
    "LEGAL32_POSITIVE_CONTROL"
)

r = rows[-1]

require(
    r["missing_tetrahedra"] == 0
    and r["missing_triangles"] == 352
    and r["min_edge_incidence"] == 4
    and r["edges_in_missing_triangle"] == 120
    and r["counts"].get("legal_32",0) == 0,
    "U16_EXPECTED"
)

totals = Counter()

for row in rows:
    totals.update(row["counts"])

require(
    totals["link_condition_contractions"] == 84,
    "CONTRACTION_TOTAL"
)

require(
    totals["degree_three_edges"] == 22,
    "DEGREE3_TOTAL"
)

print("=== FINAL EXACT RECEIPT ===")
print("FIXTURES_VERIFIED := 6")
print("MISSING_TETRAHEDRON_CUTS := 2")
print("DEGREE_THREE_EDGES_CHECKED := 22")
print("LEGAL_32_POSITIVE_CONTROLS := 4")
print("LINK_CONDITION_CONTRACTIONS := 84")
print("U16_MISSING_TRIANGLES := 352")
print("U16_MISSING_TETRAHEDRA := 0")
print("U16_EDGES_WITH_MISSING_TRIANGLE := 120/120")
print("MISSING_TETRAHEDRON_FINITE_AUDIT := PASS")
print("DEGREE_THREE_FINITE_AUDIT := PASS")
print("LINK_OBSTRUCTION_FINITE_AUDIT := PASS")
print("CONTRACTION_COST_FINITE_AUDIT := PASS")
print("FINITE_REDUCTION_AUDIT := COMPUTATION_PASS")
