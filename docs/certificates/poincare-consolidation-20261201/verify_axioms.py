"""Check the dependencies reported by the consolidation's Lean audit."""

from collections import Counter
from pathlib import Path
import re
import sys


source = Path(__file__).with_name("AxiomAudit.lean").read_text()
expected = Counter(re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE))
if not expected or any(count != 1 for count in expected.values()):
    raise SystemExit(f"Invalid audit target list: {expected}")

report = sys.stdin.read()
matches = re.findall(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    report,
    re.MULTILINE,
)
found = Counter(name for name, _ in matches)
if expected != found:
    raise SystemExit(f"Missing {expected - found} or unexpected {found - expected}")

allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, dependencies in matches:
    axioms = {axiom.strip() for axiom in dependencies.split(",") if axiom.strip()}
    if axioms - allowed:
        raise SystemExit(f"{name} imports unapproved axioms {axioms - allowed}")

print(f"Axiom audit PASS for {len(expected)} unique declarations")
