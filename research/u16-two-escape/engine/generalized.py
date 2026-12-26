import ast
import collections as co
import itertools as it
import json
import resource
import sys
import time
from pathlib import Path

# Load authenticated definitions, not the original search.
tree = ast.parse(Path("parent-search.py").read_text())
body = []
for node in tree.body:
    if isinstance(node, ast.Try):
        break
    body.append(node)
else:
    raise RuntimeError("Parent search boundary missing")

exec(compile(
    ast.Module(body=body, type_ignores=[]),
    "parent-search.py",
    "exec"
), globals())

LIMIT = 900
MAX_STATES = 1200000
MAX_RSS = 1200 * 1024 * 1024

def rss():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r if sys.platform == "darwin" else r * 1024

class ResourceGuard(Exception):
    pass

def guard(start, n):
    if time.monotonic() - start >= LIMIT:
        raise ResourceGuard("TIME")
    if n >= MAX_STATES:
        raise ResourceGuard("STATES")
    if rss() >= MAX_RSS:
        raise ResourceGuard("MEMORY")

def general_options(z):
    # Complete enumeration of edge and triangle stars.
    groups = co.defaultdict(list)
    for t in decode(z):
        for k in (2, 3):
            for A in C(t, k):
                groups[A].append(t)

    for A, ts in groups.items():
        k = len(A)
        if len(ts) != 5-k:
            continue

        aa = set(A)
        bb = set().union(*map(set, ts)) - aa
        if len(bb) != 5-k:
            continue

        B = tuple(sorted(bb))
        if z & M[5-k][B]:
            continue

        old, new = transition(A, B)
        if old != mask(ts):
            continue
        if z & new:
            continue

        move = (str(5-k)+str(k), A, B)
        yield (z ^ old) | new, move

def general_escape(z):
    for y, m in general_options(z):
        if not radial_move(m):
            yield y, m

def replay(path, budget):
    K = set(K0)
    escapes = 0
    profile = []

    for typ, A, B in path:
        if typ in ("23", "32"):
            escapes += int(not radial_move((typ,A,B)))

        aa, bb = set(A), set(B)
        assert len(aa | bb) == 5
        assert not aa & bb

        old = {t for t in K if aa <= set(t)}
        required = {
            tuple(sorted(aa | (bb-{b})))
            for b in bb
        }
        assert old == required
        assert not any(bb <= set(t) for t in K)

        new = {
            tuple(sorted(bb | (aa-{a})))
            for a in aa
        }
        K = (K-old) | new

        faces = co.Counter(
            f for t in K for f in C(t,3)
        )
        deg = co.Counter(a for t in K for a in t)
        edges = {ed for t in K for ed in C(t,2)}

        assert set(faces.values()) == {2}
        assert len(deg)-len(edges)+len(faces)-len(K)==0
        assert min(deg.values()) >= 4

        profile.append({
            "move": typ,
            "vertices": len(deg),
            "tetrahedra": len(K),
            "phi": sum(abs(d-4) for d in deg.values())
        })

    assert escapes <= budget
    assert profile[-1]["phi"] < 352
    return profile

print("=== EXACT RADIAL PREFIX ===", flush=True)

P = {}
stack = [
    (
        (O ^ bit[s]) | mask(f+(x,) for f in C(s,3)),
        None,
        ("14",s,(x,))
    )
    for s in seeds
]

prefix_start = time.monotonic()
endpoints = set()

while stack:
    z,p,m = stack.pop()
    if z in P:
        continue
    if len(P)%128 == 0:
        guard(prefix_start,len(P))

    P[z] = (p,m)

    assert z & exterior == exterior
    assert pc(z) >= 105

    if pc(z & V) == 4:
        r = removal(z)
        if r:
            endpoints.add(r[0])
            assert phi(r[0]) == 352
        continue

    for y,mm in options2(z,True):
        if y not in P:
            stack.append((y,z,mm))

assert len(P) == 136256
assert endpoints == {cone}

roots = sorted(P,key=lambda z:(pc(z),pc(z&V),z))

print("RADIAL_PREFIX := PASS",len(P),flush=True)

def prefix_trace(z):
    path = []
    while z is not None:
        z,m = P[z]
        path.append(m)
    return list(reversed(path))

print("=== GENERAL ENUMERATOR DIFFERENTIAL AUDIT ===",
      flush=True)

audit_states = 0
audit_edges = 0

# Deterministic samples across the prefix state range.
stride = max(1,len(roots)//128)

for z in roots[::stride]:
    exact = set(general_options(z))
    expected = set(options2(z,True))
    expected.update(options2(z,False))
    assert exact == expected
    audit_states += 1
    audit_edges += len(exact)

    for y,m in exact:
        delta = J(y)-J(z)
        if radial_move(m):
            assert delta >= 0
        else:
            assert delta >= -2

print("ENUMERATOR_DIFFERENTIAL := PASS",
      audit_states,audit_edges,flush=True)

def search(budget):
    start = time.monotonic()
    counts = co.Counter()
    best = {}
    parents = {}
    witness = None
    status = "INCOMPLETE"

    def trace(key,final=None):
        path = [] if final is None else [final]
        while True:
            prev,m,root = parents[key]
            path.append(m)
            if root is not None:
                return prefix_trace(root)+list(reversed(path))
            key = prev

    try:
        for z in roots:
            guard(start,len(parents))

            for y,m in options2(z,False):
                counts["first_escape_edges"] += 1
                if counts["first_escape_edges"]%128 == 0:
                    guard(start,len(parents))

                stack = [(y,budget-1,None,m,z)]

                while stack:
                    u,b,prev,move,root = stack.pop()
                    counts["visits"] += 1

                    if counts["visits"]%128 == 0:
                        guard(start,len(parents))

                    # A radial prefix has at least as much
                    # remaining budget as this suffix.
                    if u in P:
                        counts["prefix_dominated"] += 1
                        continue

                    if best.get(u,-1) >= b:
                        counts["budget_dominated"] += 1
                        continue

                    if J(u) > 208+2*b:
                        counts["junction_pruned"] += 1
                        continue

                    key = (u,b)
                    best[u] = b
                    parents[key] = (prev,move,root)

                    if pc(u) <= 104:
                        witness = trace(key)
                        break

                    # Preserve original terminal-center policy.
                    if pc(u & V) == 4:
                        r = removal(u)
                        if r and pc(r[0]) <= 103:
                            witness = trace(key,r[1])
                            break
                        continue

                    for yy,mm in options2(u,True):
                        assert J(yy) >= J(u)
                        if best.get(yy,-1) < b:
                            stack.append(
                                (yy,b,key,mm,None)
                            )

                    if b:
                        for yy,mm in general_escape(u):
                            counts["additional_escape_edges"] += 1
                            assert J(yy) >= J(u)-2
                            if best.get(yy,-1) < b-1:
                                stack.append(
                                    (yy,b-1,key,mm,None)
                                )

                    if len(parents)%25000 == 0:
                        print(
                            "BUDGET",budget,
                            "EXPANDED",len(parents),
                            "UNIQUE",len(best),
                            "J_PRUNED",
                            counts["junction_pruned"],
                            "RSS_MIB",round(rss()/2**20,1),
                            flush=True
                        )

                if witness:
                    break

            counts["prefixes_completed"] += 1
            if witness:
                break

        if witness:
            status = "WITNESS_FOUND"
        else:
            assert counts["prefixes_completed"] == 136256
            assert counts["first_escape_edges"] == 1240968
            status = "EXHAUSTED"

    except ResourceGuard as exc:
        status = "INCOMPLETE_RESOURCE_GUARD_"+str(exc)

    profile = replay(witness,budget) if witness else []

    result = {
        "status":status,
        "escape_budget":budget,
        "prefix_states":len(P),
        "unique_suffix_states":len(best),
        "expanded_budget_states":len(parents),
        "counts":dict(counts),
        "elapsed":time.monotonic()-start,
        "peak_rss_bytes":rss(),
        "clique_pruning":False,
        "junction_pruning":"208+2*b",
        "limits":{
            "seconds":LIMIT,
            "states":MAX_STATES,
            "memory_bytes":MAX_RSS
        },
        "witness":witness,
        "profile":profile,
        "global_poincare":"OPEN"
    }

    Path(f"VERIFICATION-{budget}.json").write_text(
        json.dumps(result,indent=2)+"\n"
    )
    print(json.dumps(result,indent=2),flush=True)
    return status

print("=== ONE-ESCAPE INDEPENDENT REGRESSION ===",
      flush=True)

first = search(1)

if first != "EXHAUSTED":
    print("TWO_ESCAPE := NOT_RUN",flush=True)
    sys.exit(124 if first.startswith("INCOMPLETE") else 2)

print("ONE_ESCAPE_REGRESSION := PASS",flush=True)

print("=== TWO-ESCAPE EXACT SEARCH ===",flush=True)

second = search(2)

if second.startswith("INCOMPLETE"):
    sys.exit(124)

print("FINAL_SEARCH_STATUS :=",second,flush=True)
