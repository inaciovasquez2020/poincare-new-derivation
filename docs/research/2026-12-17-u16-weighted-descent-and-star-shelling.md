# U(16): weighted repair obstruction and collective shelling criterion

Research note — 2026-12-17. All proofs below are **PAPER_PROVED under the stated hypotheses**; fresh Lean, production compilation, axiom audit and computational replay are NOT_RUN. Universal profitable-region selection and the independent Poincare derivation remain OPEN. Classical Poincare is not at issue.

## 1. Weighted individual blocker repair fails on U(16)

For a closed combinatorial 3-manifold, use the supported-vertex defect Phi=4(f_3-f_0) under the repository's closed-core counting hypotheses. Let e=uv and W_e be the set of vertices w with all three edges uv,uw,vw present but triangle uvw absent. A stellar subdivision of a repair edge of incidence d costs 4(d-1) in Phi; a link-condition contraction of uv of incidence d(e) decreases Phi by 4(d(e)-1). The proposed strict descent criterion for the particular strategy of individually subdividing one of uw,vw for each blocker w and contracting uv is

$$\sum_{w\in W_e}(\min\{d(uw),d(vw)\}-1)<d(e)-1.$$

Dougherty, Faber and Murphy's U(16) is a combinatorial 3-sphere with f=(16,120,208,104) and complete 1-skeleton. In Z/16, its cyclic tetrahedron representatives are 0146, 0149, (0,1,6,14), 0189, (0,1,8,10), (0,1,10,14), (0,2,9,13). The orbit of 0189 has size 8; the others have size 16. Counting unordered pairs by cyclic distance in each orbit gives:

| Cyclic distance | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Incident tetrahedra | 6 | 5 | 5 | 4 | 4 | 4 | 7 | 8 |

There are 16 edges of each distance 1 through 7 and eight of distance 8. Check: 16*(6+5+5+4+4+4+7)+8*8=624=6*104.

There is no missing tetrahedron: its embedded boundary S^2 in the known sphere would separate the sphere. The complete graph on all remaining vertices forces all vertices off that boundary into at most one complementary component, because an edge disjoint from the boundary cannot connect the components. The other open component contains a tetrahedron interior; its vertices must all lie on the four-vertex boundary, contradicting absence of that tetrahedron. This uses separation in a known S^3, not the Poincare conjecture on an unknown manifold.

For each edge, its circular simplicial link has d(e) vertices among 14 common neighbors. Hence |W_e|=14-d(e)>=6. The weighted sum is at least 3*(14-d(e))>=18, while contraction benefit in units of 4 is at most 7. Even the best such bound leaves Phi increasing by at least 44. During this individual-repair strategy, distinct old repair edges have nondecreasing incidence under subdividing another edge, and an original tetrahedron containing uv cannot contain a repair edge of an original missing triangle. The target edge incidence is therefore unchanged by those repairs. This refutes the universal weighted inequality and strict descent by this specified individual-repair route. It does not rule out other moves, joint replacements or strategies restricted explicitly to nonspherical inputs.

## 2. Collective cone-replacement count

Let B be an embedded simplicial 3-ball in a closed combinatorial 3-manifold with complementary subcomplex meeting B exactly in its full boundary. Let b,i,e be the number of boundary vertices, interior vertices and interior edges of B respectively. Replace B by the cone on its unchanged boundary with a fresh vertex. The boundary sphere has 3b-6 edges and 2b-4 triangles. From Euler characteristic 1 and triangle-tetrahedron incidence for B, its tetrahedron count is t=e-i+b-3. The replacement has 2b-4 tetrahedra and one interior vertex, giving

$$\Delta\Phi=4(b+2i-2-e).$$

Thus strict profit is precisely e>b+2i-2 when the replacement is legal. A shellable B admits a relative bistellar conversion to the cone; actual embedding and interface conditions must still be respected. See Kalelkar and Raghunath, [Bounds on Pachner moves and systoles of cusped 3-manifolds](https://arxiv.org/abs/2007.02781), for the relevant shellable-ball starrability result.

For a shelling grown from one tetrahedron, let s_k count subsequent tetrahedron attachments whose intersection with the existing ball is exactly a union of k boundary triangles, k=1,2,3. The profit P=e-b-2i+2 starts at -2. One-face attachment introduces a vertex on the boundary, leaving interior edge count unchanged (P decreases by 1); two-face attachment makes the shared edge interior (P increases by 1); three-face attachment makes three edges and their common vertex interior (P increases by 2). Equivalently P=t-i-2b+5. Therefore any valid shelling prefix is profitable exactly if s_2+2s_3>s_1+2. The inequality is an objective for valid prefix search, not a guarantee that such a prefix exists.

## 3. Full-vertex-star shelling growth obstruction

Let K be a neighborly closed combinatorial 3-manifold with all edge degrees >=4. The closed star of each vertex v is a cone over its spherical link and contains every vertex of K. No outside tetrahedron can be legally attached to this entire star along exactly 1, 2 or 3 boundary triangles in a shelling.

- One-face attachment would introduce a vertex not in the existing star, impossible by neighborliness.
- For two-face attachment, the shared edge of those two faces belongs to the outside tetrahedron and the two star tetrahedra with that edge. In its circular edge link these three tetrahedra form a full 3-cycle (the vertices are v and the two opposite vertices of the attached tetrahedron). The link is connected and a circle, so the edge has degree 3.
- For three-face attachment, the three faces share a vertex; any edge from it to another vertex of the attached tetrahedron is in two of those faces. The corresponding two star tetrahedra and the attached tetrahedron again give a full circular 3-cycle about that edge, contradiction.
- Attaching along all four faces is not a ball shelling extension.

Consequently on U(16) no legal shelling prefix can grow from the complete star of a vertex. This does not exclude shellable regions with a different starting simplex/order, including regions which may contain a star but are not obtained by starting from it.

There is a corresponding antistar obstruction. If the complement of a vertex star were a shellable 3-ball, every vertex of it would be on its boundary (the link of v), by neighborliness. In a shelling with >1 tetrahedron, its last tetrahedron cannot attach along three faces: the shared vertex of those faces would become interior. It must attach along one or two faces. In either case there is an edge in the two remaining boundary faces that is not in the attaching face union. This edge occurs in only the last tetrahedron of the ball. Coning the two boundary faces with apex v gives exactly two more incident tetrahedra in K, a contradiction to degree >=4. A one-tetrahedron complementary ball would similarly give degree-three edges. In particular the vertex-deletion 3-ball of U(16) is not shellable.

## Sources and scope

- R. Dougherty, V. Faber, M. Murphy, [Unflippable Tetrahedral Complexes](https://doi.org/10.1007/s00454-004-1097-3), *Discrete & Computational Geometry* 32 (2004), 309–315.
- B. Bagchi and B. Datta, *On stellated spheres, shellable balls, lower bounds and a combinatorial criterion for tightness*, cyclic-orbit description of the 16-vertex unflippable 3-sphere. [arXiv:1102.0856](https://arxiv.org/abs/1102.0856).
- Repository README and closed-core PhiSupport identity: see existing PhiSupportEulerCount theorem. The present paper proof has not been transported into the repository's representation.

U(16) is already a sphere and serves as a strict-descent stress test, not as a counterexample to Poincare. No global JIID, universal region-selection theorem, new Lean result or novelty claim follows. 

Base revision inspected: `81aa2edef9b003e7e4d563b7423feeeab5097850` (remote main at preparation; no local checkout inspected).
