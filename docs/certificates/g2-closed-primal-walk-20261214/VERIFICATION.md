# G2 closed primal walk — exact replay checkpoint (2026-12-14)

Status: LEAN_VERIFIED for nonempty closed primal walks with distinct consecutive vertices and represented common-tetrahedron steps. Integration recheck pending on this branch. Empty/repeated-vertex extension and Phase B actual cochain exactness remain OPEN in Lean. Global Poincare OPEN.

Base: `11e93d6c273a9479e0a291f068388b8c6276818e`.
Toolchain: `leanprover/lean4:v4.30.0-rc1`.
Mathlib: `05c4d64fa23b17a64c9ad4c53778102319544ac6`.
Exact replay: `5d954c50b7219ddd5558de97abd466fa79e6ef94`.
Run: https://github.com/inaciovasquez2020/poincare-new-derivation/actions/runs/49353017629
Receipts: https://github.com/inaciovasquez2020/poincare-new-derivation/actions/runs/49353017629/artifacts/16791558979
Receipt archive SHA256: `7ed4601d49f1c697cd846a8a24d23d346e9a331f7919a2c14bf158a874179f62`.
Artifact expires 2027-03-14T17:51:56Z; verification branch and source blobs preserve reproducibility.

The production source is exactly the required CarrierPolygonalPath import followed by the original piecewise candidate, two newlines and the original append-only closed-walk candidate. Their historical comments are retained verbatim; their NOT_RUN labels describe the original archival checkpoint, superseded for these three declarations by the successful exact replay.

Original source blobs:
- `research/candidates/G2PiecewisePrimalLoopCancellation.lean`: `0972903e1225e8a91d94149c878dbc634f65f1aa`.
- `docs/certificates/g2_parity_bridge_20261127/G2ClosedPrimalWalkCandidate.lean`: `ce0449eed288f8c73c26585a6ddf37b2840dc198`.

Audited declarations: g2_piecewise_primal_loop_pairing_zero, private g2Partition_nonempty, g2_closed_primal_walk_pairing_zero_candidate. Allowed axiom set: propext, Classical.choice, Quot.sound. All three passed; all five replay-branch workflows passed. No new mathematical statements, proof-body changes, dependency pin changes or root import changes in this integration. Explicit build target Poincare.G2ClosedPrimalWalk. No claim of independent review or global descent.
