import itertools as it
import collections
import pathlib
import json
import sys
import time

out = pathlib.Path(__file__).resolve().parent
start = time.monotonic()

previous = json.loads(
    (out / "checkpoint-142.json").read_text()
)

assert previous["result"] == "LEAN_VERIFIED"
assert previous["combined_inventory"] == 142

print("CHECKPOINT_142 := PASS", flush=True)

K = frozenset(it.product(
    (0,1), (2,3), (4,5), (6,7)
))

def faces(K):
    return collections.Counter(
        f for t in K for f in it.combinations(t,3)
    )

def edges(K):
    return {
        e for t in K for e in it.combinations(t,2)
    }

def defect(K):
    degree = collections.Counter(
        v for t in K for v in t
    )
    return sum(abs(d-4) for d in degree.values())

def move(K, site, reverse=False):
    a,b,c,d,e = site
    assert len(set(site)) == 5

    old = {
        tuple(sorted(t))
        for t in [(a,b,c,d),(a,b,c,e)]
    }

    new = {
        tuple(sorted(t))
        for t in [
            (a,b,d,e),
            (a,c,d,e),
            (b,c,d,e)
        ]
    }

    if reverse:
        old,new = new,old
        assert sum(
            d in t and e in t for t in K
        ) == 3
        assert not any(
            {a,b,c} <= set(t) for t in K
        )
    else:
        assert sum(
            {a,b,c} <= set(t) for t in K
        ) == 2
        assert not any(
            d in t and e in t for t in K
        )

    assert old <= K
    assert not new.intersection(K)

    L = (K-old)|new

    assert set(faces(L).values()) == {2}
    return L

Ks = [K]

for site,reverse in [
    ((0,2,4,6,7),False),
    ((1,6,7,2,4),True),
    ((3,6,7,0,4),True),
]:
    Ks.append(move(Ks[-1],site,reverse))

assert [defect(k) for k in Ks] == [32,36,32,28]

idx = {
    e:1<<i
    for i,e in enumerate(it.combinations(range(8),2))
}

def info(K):
    return (
        sum(idx[e] for e in edges(K)),
        [
            tuple(idx[e] for e in it.combinations(f,2))
            for f in sorted(faces(K))
        ],
        [
            sum(idx[e] for e in it.combinations(t,2))
            for t in K
        ]
    )

I = list(map(info,Ks))

def closure(c,rules):
    while True:
        old = c

        for a,b,d in rules:
            if (
                (c&a and c&b)
                or (c&a and c&d)
                or (c&b and c&d)
            ):
                c |= a|b|d

        if c == old:
            return c

def is_tree(es):
    p = list(range(8))

    def root(x):
        while p[x] != x:
            x = p[x]
        return x

    for a,b in es:
        a,b = root(a),root(b)
        if a == b:
            return False
        p[a] = b

    return True

trees = 0
eligible = 0
candidates = 0

distribution = collections.Counter()

for es in it.combinations(sorted(edges(K)),7):

    candidates += 1

    if candidates % 1024 == 0:
        if time.monotonic()-start > 60:
            receipt = {
                "result":"INCOMPLETE_TIMEOUT",
                "candidates_examined":candidates,
                "trees_examined":trees,
                "eligible_replays":eligible,
                "global_poincare":"OPEN"
            }
            (out/"VERIFICATION.json").write_text(
                json.dumps(receipt,indent=2)+"\n"
            )
            print(json.dumps(receipt,indent=2))
            sys.exit(124)

    if not is_tree(es):
        continue

    trees += 1
    seed = sum(idx[e] for e in es)

    assert closure(seed,I[0][1]) == I[0][0]

    if any(seed & ~i[0] for i in I):
        continue

    eligible += 1

    cs = [closure(seed,i[1]) for i in I]

    assert all(
        c == i[0] for c,i in zip(cs,I)
    )

    # Compatible with Python versions before 3.10.
    profile = tuple(
        (
            bin(c).count("1"),
            sum(not(c&m) for m in i[2])
        )
        for c,i in zip(cs,I)
    )

    distribution[profile] += 1

assert trees == 82944
assert eligible == 39852
assert trees == 8**2 * 6**4

expected = ((24,0),(25,0),(24,0),(23,0))

assert distribution == {expected:39852}

receipt = {
    "base":previous["base"],
    "checkpoint":142,
    "result":"COMPUTATION_PASS",
    "python":sys.version,
    "population_count":"bin_count_compatible",
    "candidate_edge_subsets":candidates,
    "spanning_trees":trees,
    "complete_initial_closures":trees,
    "fixed_seed_escape_replays":eligible,
    "resolved_edge_counts":[24,25,24,23],
    "junction_counts":[0,0,0,0],
    "defect_counts":[defect(k) for k in Ks],
    "elapsed_seconds":time.monotonic()-start,
    "global_poincare":"OPEN",
}

(out/"VERIFICATION.json").write_text(
    json.dumps(receipt,indent=2)+"\n"
)

print(json.dumps(receipt,indent=2))
