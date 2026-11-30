# Lattice Bridge XVIII–XXVII — consolidated research checkpoint

**Status: CONDITIONAL / GLOBAL_JIID OPEN.** Classical Poincaré is established; the independent derivation is not. No production Lean theorem is promoted by this archive.

## Reproducible result (fresh container replay)

The bounded, normalized genus-three length-21 census and both finite quotient certificates passed on Python 3.13.5 / NetworkX 3.6.1. Source and stdout are archived byte-for-byte. This is a computational certificate, not Lean verification.

| Quantity | Result |
|---|---:|
| Candidate words per generator | 24 |
| Candidate triples | 13,824 |
| Underlying simple union graphs | 45 |
| Rotation compatibility products tested | 53,168 |
| Compatible triples | 32 |
| Signed-permutation classes | 2 |
| Class sizes | 8, 24 |
| A5 quotient order / transitions | 60 / 360 |
| SL(2,F29) quotient order / transitions | 24,360 / 146,160 |
| PSL(2,F29) image order | 12,180 |
| Unexcluded classes within this census | 0 |

Replay with an existing Python environment containing NetworkX (no dependency installation is required if already present):

    python3 -c 'import subprocess,sys; subprocess.run([sys.executable,"lattice_bridge_XXVII_replay.py"],check=True,timeout=120)'

Run from this directory. Do not use Python -O: the certificate uses assertions. Timeout, import failure, assertion failure, or other nonzero exit is INCOMPLETE/FAIL, never PASS. Python and NetworkX versions are printed by the script. Source hashes are in SHA256SUMS. The original replay used a 45-second external timeout and completed successfully.

## Scope and proof boundary

The bounded recognition argument assumes a genus-three diagram with identity exponent-sum matrix and total intersection count at most 21. If every source meridian has full free-factor support, every generator appears at least twice in its cyclic word (a missing generator gives proper support; a single occurrence makes the word primitive). Identity abelianization forces one extra occurrence, so all three words have length at least seven. Equality forces the exact letter multiset enumerated in the script. Each word is Whitehead-minimal because any automorphism preserves full support and primitive abelianization, and therefore cannot shorten below seven. The Whitehead cut-vertex criterion restricts the candidate graphs to connected graphs without cut vertices.

A geometric diagram at equality must admit a planar Whitehead multigraph with reversed cyclic orders at paired inverse disk scars, using the occurrence matching of each relator. The script verifies that all 45 underlying graphs are planar and 3-connected. Whitney uniqueness fixes their embeddings up to reflection. Parallel edges must occupy consecutive bundles in such embeddings: otherwise the connected graph left after deleting the two endpoints would occupy different complementary regions of the parallel edges. Parallel-edge orders at opposite ends of each bundle are reversed. The enumeration searches these orders and enforces inverse-scar matching simultaneously; a genuine diagram must survive. It then canonicalizes the survivors under signed generator permutations, relator inversions to restore positive abelianization, and cyclic conjugation.

Both surviving classes have explicit nontrivial finite quotients. Thus, conditional on the stated geometric/Whitehead reduction (paper-level, not formalized), a simply connected normalized genus-three diagram with intersection count at most 21 has a proper-support source meridian. In particular the strongly irreducible normalized case must have intersection count at least 23, by parity. The computation does not bound the increase in intersection count during exponent-sum normalization and does not classify greater lengths or arbitrary genera. No length-23 search is claimed.

## Files

- RESEARCH.md: consolidated paper-level deductions, counterexamples, corrections and remaining obligations from the lattice-bridge investigation.
- lattice_bridge_XXVII_replay.py: exact finite enumeration and explicit quotient replay.
- replay.log: actual fresh replay output.
- SHA256SUMS: checksums of the two computational artifacts.
- VERIFICATION.json: machine-readable scope and provenance.

## Provenance / preservation

The supplied Mac terminal receipt reports 14 earlier and 10 new Lean declarations (24 total), with only propext, Classical.choice and Quot.sound and zero custom axioms. Those sources and receipts are not present in this archive: this is a historical user-reported verification result, not a fresh compilation. The reported Mac HEAD was ffbd449d21530c1bef49c7b8cfac1cd89b3a2bd5 on work/first-nonzero-reentry-20261027, with untracked research. The remote research publication is based on main a102431481ea425eacaaa25a342c5661f46f0e29; it does not imply that the local files are preserved remotely. No checkout, deletion, reset, merge, or alteration of the Mac working tree was performed.

**OPEN:** universal geometric selection, universal wall breaking, universal profitable primitive exposure, independent global JIID. Novelty is unassessed. No new Lean command is supplied before universal closure.
