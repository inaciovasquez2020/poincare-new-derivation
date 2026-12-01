# Verified Poincaré research consolidation

The native residual proofs cover face decomposition, closure transport,
anchored closure and junction counts, residual contraction, and local dual
profit. In the dual-profit theorem the input includes a legal 2–3 expansion,
an unresolved diagonal, and at least two fully residual target tetrahedra.
Its reverse preserves the carrier, strictly reduces the junction count, and
reduces `PhiSupport` by four. Universal profitable stabilized descent remains
open.

`Poincare.JIID_final_conditional` assumes
`Poincare.SimplyConnectedGlobalPhiSupportDescent` through the existing
`JIIDGeometricPlaceholder` definition. Given a closed triangulation core,
the closed connected topological three-manifold hypothesis and simple
connectivity, its conclusion is that the realization is homeomorphic to the
three-sphere. The proof uses strong induction on `PhiSupport` and recognizes
the zero-defect endpoint. The independent unconditional derivation remains
open.

## Replay

From the repository root, use the checked-in toolchain and dependency manifest.

```sh
lake build Poincare.NativeDualProfit Poincare.FinalConditionalJIID Poincare.GlobalDescentEquivalence Poincare.StabilizedFinitePathDescent Poincare.PhiSupportEulerCount
lake env lean docs/certificates/poincare-consolidation-20261201/AxiomAudit.lean > /tmp/poincare-consolidation-axioms.txt
python3 docs/certificates/poincare-consolidation-20261201/verify_axioms.py < /tmp/poincare-consolidation-axioms.txt
lake build
make test
python3 docs/certificates/finite-descent-certificates-20261201/replay_all.py
```

The audit prints exact Lean types and the transitive axiom dependencies.
The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
The finite replay uses the original certificate bounds. The separate
[structural reduction checks](../structural-descent-reductions-20261129/README.md)
cover the finite fixtures identified there.

## Provenance

| Modules | Successful checkpoint |
| --- | --- |
| `NativeFaceBridge`, `TripleDualNativeMoves`, `JunctionAccounting`, `ExactResidualClosure`, `NativeExactClosure` | `native-exact-closure.OyXPJj` |
| `NativeAnchoredGeometry`, `NativeAnchoredClosure` | `anchored-closure-repair.2JK47g` |
| `NativeJunctionCount` | `junction-count-repair.67HTG7` |
| `NativeResidualContraction` | `native-residual-contraction.MxTOML` |
| `NativeContractionCount` | `contraction-append-repair.2Zsl7J` |
| `NativeDualProfitLocal`, `NativeDualProfit` | `dual-profit-repair.vknpwT` |
| `FinalConditionalJIID` | `final-conditional-jiid-20261130` |

The native sources use package-qualified imports. Their declarations,
hypotheses and proofs are unchanged. The final conditional source matches
the archived original byte-for-byte. Main already includes the normalized
three-sphere endpoint, global descent equivalence, stabilized path
reduction, and Euler count.

The historical ledger reconciles 115 inherited targets and 27 distinct later
additions. The focused integration audit lists the declarations exercised by
this branch. The inherited targets have a separate replay against their
archival sources.
