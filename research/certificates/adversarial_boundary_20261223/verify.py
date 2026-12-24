"""Exact finite incidence replay; no global-triangulation theorem promoted."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial

def facets(tets, k):
    return Counter(f for t in tets for f in combinations(sorted(t), k))

def check_closed(tets):
    assert all(len(t) == 4 for t in tets)
    assert set(facets(tets, 3).values()) == {2}

def phi(tets):
    return sum(abs(n-4) for n in facets(tets, 1).values())

def sd(tets):
    faces = sorted({f for k in range(1, 5) for f in facets(tets, k)})
    ids = {f: i for i, f in enumerate(faces)}
    out = set()
    for t in tets:
        for p in permutations(sorted(t)):
            out.add(tuple(sorted(ids[tuple(sorted(p[:k]))] for k in range(1, 5))))
    assert len(out) == 24 * len(tets)
    check_closed(out)
    ec = facets(out, 2)
    vc = facets(out, 1)
    for (v,), n in vc.items():
        f = faces[v]
        expected = factorial(len(f))*factorial(4-len(f))*sum(set(f) <= set(t) for t in tets)
        assert n == expected and n >= 12
    for (a,b), n in ec.items():
        f,g = sorted((faces[a], faces[b]), key=len)
        i,j = len(f),len(g)
        assert set(f) < set(g)
        expected = factorial(i)*factorial(j-i)*factorial(4-j)*sum(set(g) <= set(t) for t in tets)
        assert n == expected and n >= 4
    return out

cross = {tuple(2*i+b for i,b in enumerate(bits)) for bits in product(range(2), repeat=4)}
simplex = set(combinations(range(5), 4))
check_closed(cross)
assert len(cross) == 16 and set(facets(cross,1).values()) == {8}
assert set(facets(cross,2).values()) == {4} and phi(cross) == 32
face_to_tets = defaultdict(list)
for t in cross:
    for f in combinations(t,3): face_to_tets[f].append(t)
n23 = 0
for face, (a,b) in face_to_tets.items():
    u, = set(a)-set(face)
    v, = set(b)-set(face)
    assert tuple(sorted((u,v))) not in facets(cross,2)
    add = {tuple(sorted((u,v,*e))) for e in combinations(face,2)}
    rest = cross-{a,b}
    assert not (add & rest)
    result = rest | add
    check_closed(result)
    assert phi(result)-phi(cross) == 4
    n23 += 1
n14 = 0
for t in cross:
    result = (cross-{t}) | {tuple(sorted((*f,8))) for f in combinations(t,3)}
    check_closed(result)
    assert phi(result)-phi(cross) == 8
    n14 += 1
assert (n23,n14) == (32,16)
print("CROSS_POLYTOPE: tetrahedra=16 vertices=8 phi=32 moves23=32 moves14=16")
for name,tets in (("simplex_boundary",simplex),("cross_polytope_boundary",cross)):
    out = sd(tets)
    vt,ed = facets(out,1),facets(out,2)
    assert phi(out) == 4*(len(out)-len(vt))
    print(name, "subdivided_tetrahedra",len(out),"min_vertex_incidence",min(vt.values()),"min_edge_incidence",min(ed.values()))
print("COMPUTATION_PASS: exact finite witnesses only")
