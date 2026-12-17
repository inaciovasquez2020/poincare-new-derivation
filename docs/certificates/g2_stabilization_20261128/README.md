# G2 stabilization checkpoint — 2026-11-28

Status: finite computational certificates; independent universal Poincare derivation OPEN.

Lean checkpoint: 3ea939f369836b551b7533c0347f29fdf5eb8900 (draft PR #200).
The high-fan reduction and preceding G2 source-face/incident-three and parity results were verified in https://github.com/inaciovasquez2020/poincare-new-derivation/actions/runs/46189661258/job/141117332727 . The high-fan theorem's axioms are propext, Classical.choice, Quot.sound. Its hypothesis excludes homeomorphic strict descent, not merely certified-path descent; these must not be interchanged.

## Fixed witnesses

| Fixture | Initial tetrahedra | Defect | Moves | Final defect |
|---|---:|---:|---:|---:|
| Dougherty–Faber–Murphy U(16) | 104 | 352 | 103 | 0 |
| Lutz S^3_{13,56} | 56 | 172 | 73 | 0 |

Both exact abstract simplicial replays check elementary bistellar legality, the cone invariant, closed-manifold link tests and the final five-facet simplex boundary. They were rerun with Python 3.13.5 and both stdout receipts matched byte-for-byte. These are not proofs in the repository's ordered-list Lean CertifiedPachnerPath relation. No optimality or unrestricted coverage claim.

From this directory, with Python 3 (assertions enabled; do not use -O or PYTHONOPTIMIZE):

    shasum -a 256 -c SHA256SUMS
    TMP=$(mktemp -d)
    python3 -B g2_u16_complete_shelling_certificate.py > "$TMP/u16.txt"
    diff -u g2_u16_complete_shelling_receipt.txt "$TMP/u16.txt"
    python3 -B g2_lutz_fixed_certificate.py > "$TMP/lutz.txt"
    diff -u g2_lutz_fixed_receipt.txt "$TMP/lutz.txt"

## Paper-level construction and limitations

For an embedded shellable tetrahedral ball, with b boundary vertices, i interior vertices and e interior edges, cone replacement with one fresh vertex has endpoint defect change 4(b+2i-2-e), using Phi=4(f3-f0) and the Euler and incidence identities for a 3-ball. A shelling attachment with one, two or three shared triangles gives a 2->3, 3->2 or 4->1 move after the initial 1->4. This requires the full shelling intersection and saturation in the ambient closed manifold. General formalization and ordered-list transport are NOT_RUN.

A full-link-condition edge of incidence k can be contracted using shelling of its complementary link disk, with endpoint gain 4(k-1). Affordable preparation must cost strictly less than that gain. Unrestricted affordable preparation is equivalent to unrestricted abstract stabilized descent: after any descending path, subdivide a tetrahedron and use a fresh spoke of incidence three (cost 8, contraction gain 8). This does not establish the universal premise.

Prior exploratory checks in this session: 26 directed link-condition sweeps on the DFM preparation prefix; an actual equal-incidence three-edge chord cycle (0,3)->(2,5)->(1,4)->(0,3), incidence 5 each; one center-absorption orbit exhausted through depth 7 (26,849 states, no affordable witness); depth-8 extension INCOMPLETE; blocker subdivisions of all 240 directed U(16) edges via cyclic symmetry gave no affordable contraction (endpoint defects 404–520). These exploratory scripts are not included in this checkpoint; the two fixed zero-defect witnesses above are the archived evidence.

No universal local shellable-ball coverage is established. Vanishing first homology and spherical links alone cannot imply coverage: a minimum-defect triangulation of the nonsimply connected Poincare homology sphere cannot have any affordable topology-preserving replacement. Simple connectivity must be used essentially.

## Attribution and boundary

DFM source: Dougherty–Faber–Murphy, DOI 10.1007/s00454-004-1097-3; cyclic facet generators in Bagchi–Datta, On k-stellated and k-stacked spheres.
Lutz source: F. H. Lutz, Small examples of non-constructible simplicial balls and spheres, SIAM J. Discrete Math. 18 (2004), vertex-13 star and Table 2.
Cone-and-shelling simplification is prior mathematics, e.g. A. Mijatovic, Simplifying triangulations of S^3 (2003); no novelty asserted for the mechanism. Its sphere-recognition hypotheses cannot be silently supplied from simple connectivity in an independent Poincare proof.

RESEARCH_STOP := TRUE
U16_COMPLETE_SIMPLIFICATION := COMPUTATION_PASS
LUTZ_COMPLETE_SIMPLIFICATION := COMPUTATION_PASS
GENERAL_CONSTRUCTION_LEAN := NOT_RUN
AFFORDABLE_PREPARATION := OPEN
UNIVERSAL_STABILIZED_DESCENT := OPEN
GLOBAL_POINCARE := OPEN

No new Lean declarations, dependency pins, or workflows in this checkpoint.
