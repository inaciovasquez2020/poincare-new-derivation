# Public Theorem Status

## G4 representation invariance · 17 December 2026

Reordering tetrahedra or the vertices within each tetrahedron preserves the geometric realization and the closed-core conditions. A legal 2→3 Pachner move stays legal, and applying it to either ordering gives equivalent outputs. The independent global derivation remains open.

[PR #221](https://github.com/inaciovasquez2020/poincare-new-derivation/pull/221) · [24/24 axiom reports](https://github.com/inaciovasquez2020/poincare-new-derivation/actions/runs/50080462724/job/154399502003) · [Representation transport](https://github.com/inaciovasquez2020/poincare-new-derivation/blob/4a95c7bd03ed24c6878467b7276a0f374d70bf71/lean/Poincare/G4RepresentationTransport.lean) · [Closed-core transport](https://github.com/inaciovasquez2020/poincare-new-derivation/blob/4a95c7bd03ed24c6878467b7276a0f374d70bf71/lean/Poincare/G4ClosedCoreTransport.lean)

## Historical checkpoint · 11 August 2026

Status: **CONDITIONAL CONSTRUCTIVE FRONTIER**

This repository contains a Lean 4 constructive combinatorial program related
to the Poincaré conjecture using triangulations, Pachner moves, vertex-link
topology, explicit geometric-carrier homeomorphisms, and the defect functional
`PhiSupport`.

### Validated checkpoint at that date

The validated public checkpoint reaches:

`Poincare.Move41Site.represented_fiveTetCluster_closed_under_common_face`

Validated infrastructure also includes:

- the `PhiSupport` defect calculus;
- exact Pachner-move degree/defect bookkeeping;
- the cross-polytope obstruction to normalization using only 2→3 / 3→2 moves;
- an explicit topology-preserving 2→3 → 3→2 → 3→2 escape;
- genuine Move23, Move32, and Move41 geometric-carrier homeomorphisms;
- exact Move41 degree and `PhiSupport` balance;
- topology-preserving strict Move41 descent under its certified criterion;
- degree-four vertex-link tetrahedral-boundary classification;
- the corrected degree-four Move41-or-target dichotomy;
- the overlap-connectivity counterexample/obstruction;
- connected-link propagation;
- target-present degree-four vertex-link closure;
- exact represented Move41 source tetrahedra;
- a represented five-tetrahedron target-present cluster;
- pairwise distinctness of that cluster.
- exact finite common-face closure of that cluster.

### Open questions recorded in August

The exact finite common-face closure of the target-present
five-tetrahedron cluster is now certified.

The next unresolved theorem is the corrected global degree-four
classification.

Subsequent major open objects include:

1. corrected global degree-four classification;
2. arbitrary manifold vertex-link Euler characteristic two;
3. universal positive-`PhiSupport` coverage;
4. topology-preserving global strict `PhiSupport` descent;
5. normalization by strong induction;
6. `Poincare.JIID`.

### Scope of the August result

This checkpoint does **not** prove the Poincaré conjecture.

The following are explicitly open:

- `Poincare.exists_topology_preserving_PhiSupport_descent`
- `Poincare.exists_normalized_homeomorphic_triangulation`
- `Poincare.JIID`

Compilation, CI, intermediate certificates, or repository status must not be
interpreted as closure of these remaining objects.

The unfinished continuation after this checkpoint is preserved separately and
is not part of the validated public default branch.
