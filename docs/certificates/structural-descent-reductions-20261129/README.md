# Structural descent reductions

## Verified finite results

- Six triangulations audited.
- Two missing-tetrahedron cut-and-cap decompositions.
- 22 degree-three edges examined.
- 84 link-condition contractions checked.
- U(16): 352 missing triangles, no missing tetrahedra,
  and all 120 edges obstructed by missing triangles.

Status: COMPUTATION_PASS, reproduced on Mac.

## General mathematical results

Paper-level reductions for a hypothetical minimum-Phi
simply connected non-spherical closed combinatorial
three-manifold:

- Missing tetrahedra are excluded by connected-sum
  decomposition and Van Kampen's theorem.
- Degree-three edges are excluded by direct descent
  or missing-tetrahedron decomposition.
- Every edge must belong to a missing triangle.
- A legal 2-3 site cannot have two incidence-four
  shared-face edges, by the certified continuation
  geometry and minimum-counterexample argument.

These general reductions are not Lean-verified.

## Limitations

Null-homotopy of a missing triangle does not imply
an embedded spanning disk: three-edge knots can occur.

The unrestricted one-insertion affordability condition
is false. Universal profitable stabilization remains open.

Classical Poincare plus Pachner connectivity establishes
global descent, but is not an independent derivation.

GLOBAL_POINCARE_INDEPENDENT := OPEN
