# Strict single-move PhiSupport obstruction

Status: paper argument; finite exact replay pending CI; Lean verification NOT_RUN; novelty NOT_ESTABLISHED. This is not a Poincare derivation.

Source boundary: `lean/Poincare/Triangulation.lean` defines targetDegree=4 and PhiSupport (not the multiplicity-weighted Phi); `lean/Poincare/LocalDelta.lean` gives signed move costs and `lean/Poincare/PhiSupportEulerCount.lean` gives the untruncated incidence identity under ClosedTriangulationCore. The existing CREEPER result already rules out unrestricted monotone single-move descent. No existing theorem is changed.

## Explicit witness
The boundary of the four-dimensional cross-polytope (the convex hull of ±e_i for i=1,...,4) is an abstract simplicial 3-sphere. Label the two opposite vertices of coordinate i by 2i and 2i+1. Its 16 tetrahedra choose exactly one from each pair. Each of the 8 vertices has degree 8; each edge (two different pairs) has tetrahedron incidence 4. Thus PhiSupport=32. No 3->2 or 4->1 Pachner move exists, since these require edge incidence 3 and vertex incidence 4 respectively. Each admissible 2->3 increases PhiSupport by 4 and each 1->4 by 8, from the incidence identity (also directly by degree bookkeeping). The replay independently constructs all such forward moves, checks closed face incidence and exact defect deltas.

## General barycentric obstruction
Let K be a finite pure abstract simplicial closed combinatorial 3-manifold, with each triangle in exactly two tetrahedra, each edge in at least three, and each vertex in at least four. Vertices of sd K are nonempty faces of K; tetrahedra are full flags. For a vertex (face F of size i) of sd K, each original containing tetrahedron contributes i! (4-i)! flags, so its degree is at least 12 (indeed at least 24 for i=1,4). An edge of sd K corresponds to F subsetneq G with sizes i<j. Its degree is i! (j-i)! (4-j)! times the number of original tetrahedra containing G. For j=2,3,4 and admissible i this is at least 4. Therefore neither inverse Pachner move is available. In contrast, any admissible forward move changes (T,V) by (+1,0) or (+3,+1); since PhiSupport=4(T-V) on closed combinatorial triangulations, each strictly increases PhiSupport. Thus sd K is a strict local minimum with respect to the ordinary single Pachner move graph.

This applies to a sphere already, so does not by itself contradict a statement restricted to nonspherical inputs. The generalized argument concerns this abstract simplicial class, not arbitrary generalized face-pairing triangulations. It neither excludes multistep descent with intermediate increases nor supplies a global stabilized path. The load-bearing global missing lemma remains universal stabilized descent (or an alternative global proof). The finite replay checks two explicit complexes and their subdivisions, not the universal argument in Lean.

Audited main revision: `038ac027f3b569f9bb79465f148a3c82349afd74`.
