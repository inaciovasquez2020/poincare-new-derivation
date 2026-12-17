# Poincaré New Derivation Status

## G4 representation invariance · 17 December 2026

Lean verified 24 G4 declarations covering representation changes, 2→3 Pachner moves, closed-core equivalence and conditional shelling arithmetic. The independent global derivation remains open.

[PR #221](https://github.com/inaciovasquez2020/poincare-new-derivation/pull/221) · [24/24 axiom reports](https://github.com/inaciovasquez2020/poincare-new-derivation/actions/runs/50080462724/job/154399502003) · [Representation transport](https://github.com/inaciovasquez2020/poincare-new-derivation/blob/4a95c7bd03ed24c6878467b7276a0f374d70bf71/lean/Poincare/G4RepresentationTransport.lean) · [Closed-core transport](https://github.com/inaciovasquez2020/poincare-new-derivation/blob/4a95c7bd03ed24c6878467b7276a0f374d70bf71/lean/Poincare/G4ClosedCoreTransport.lean)

## Scope

Regge-calculus-based derivation of 3-sphere recognition via Pachner moves and energy descent.

## Core Layers

- triangulation model
- Pachner move system
- energy functional (Φ)
- descent / normalization
- S³ recognition bridge

## Status Labels

- closed
- conditional
- open
- archival

## Current State

- core structure: implemented
- descent theorem: present
- normalization bridge: active
- full closure: conditional

## Repository-Scope Closure: PND-CDT-1

Conditional descent termination theorem: CLOSED under the explicit assumption that every admissible move strictly decreases a nonnegative integer height.

Closure artifact: `docs/math/CONDITIONAL_DESCENT_TERMINATION_THEOREM.md`.

Executable checker: `scripts/verify_conditional_descent_termination.py`.

No repository-level claim of a Poincare proof.

No repository-level claim of move-system completeness.

Remaining frontier: establish universal strict descent (allowing finite admissible escape sequences) and the geometric recognition bridge; the independent global derivation remains OPEN.

## Dated public checkpoint — 2026-12-08

[PR #214 / main revision `7066f32121fb`](https://github.com/inaciovasquez2020/poincare-new-derivation/commit/7066f32121fbe3ed9021750a09bfffa645de5cbe) records a verified simplicial gluing certificate. The merge message reports 119 cumulative checkpoint theorems and 66 audited declarations. These are scoped intermediate results; they do not establish universal strict descent or global Poincare. Fresh independent replay: NOT_RUN.
