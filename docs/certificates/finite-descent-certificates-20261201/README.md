# Finite descent certificates

The six verifiers cover seven finite checks. The cross-polytope,
paired-edge and 600-cell fixtures have separate scopes. The U(16) activation
enumeration and coupled-region path are checked by the same verifier.
Universal profitable stabilized descent and independent unconditional
Poincaré derivation remain open.

## Replay

From this directory, use Python 3.9 or later with assertions enabled.

```sh
shasum -a 256 -c SHA256SUMS
python3 replay_all.py
```

The replay runs unmodified checkpoint sources in temporary directories
with the original limits. It verifies every substantive field of each
receipt and byte-compares the 600-cell tetrahedra fixture. Each directory
has an original receipt and a fresh receipt generated with Python 3.9.6
on December 1, 2026. Runtime and Python-version fields may differ.
An exhausted resource guard leaves the affected replay incomplete.

## Results and bounds

| Certificate | Original scope and guards | Fresh replay |
| --- | --- | --- |
| Complete-closure cross-polytope escape | Seven-edge seeds on the 4-dimensional cross-polytope and a fixed move sequence. A 60-second guard sampled every 1,024 candidates. | 346,104 candidate edge sets, 82,944 spanning trees with complete initial closure and 39,852 compatible fixed-seed escape replays. Defect 32 → 36 → 32 → 28. |
| Paired-edge escape | Cycle joins with lengths 3 through 10 and a walk seeded with 20261201. Guards of 250 steps, 100 tetrahedra and 40 seconds. | Checked 36 cycle joins and 244 walk states. Paired witnesses occurred in 35 cycle joins and 241 walk states. |
| 600-cell short-path obstruction | One initial expansion by regular-polytope flag transitivity, then every second expansion and monotone three-contraction tails. A 40-second guard. | 1,199 second expansions and contraction-node counts of 1,199, 2,404, 2,392 and 0 by depth. |
| 600-cell radial descent | A fixed 16-move path at one vertex, with each move checked against the current complex and a 30-second guard. | Seven 2–3 moves, eight 3–2 moves and one 4–1 move. Defect 1,920 → 1,908. |
| U(16) radial obstruction | One insertion at a fixed center, with at most 12 expansions. Guards of 200,000 states and 120 seconds, checked every 128 visited states. | Exhausted 136,256 states. All 26 center removals ended at initial defect 352. |
| U(16) original-edge activation and coupled-region descent | One insertion and two successive expansions up to the first original-edge contraction, plus a fixed coupled-region path. Guards of 100,000 prefixes and 60 seconds. | 768 activation prefixes. The separate 13-move path reduced defect 352 → 348. |

## Source provenance

| Directory | Original checkpoint |
| --- | --- |
| `cross-polytope` | `closure-escape-compatible.dfcBJ5` |
| `paired-edge-escape` | `active-face-selection.LlqXpC/source/paired-edge-escape` |
| `600cell-escape` | `active-face-selection.LlqXpC/source/600cell-escape` |
| `600cell-radial` | `600cell-radial-escape.k8Ew7a/source` |
| `u16-radial` | `u16-radial-obstruction.oQABRX/source` |
| `u16-coupled` | `u16-coupled-support.01zpIk/source` |

The cross-polytope script also reads `checkpoint-142.json`, the
historical Lean receipt it consumed in the original run. Checking this
input during computational replay does not constitute a fresh Lean audit.
