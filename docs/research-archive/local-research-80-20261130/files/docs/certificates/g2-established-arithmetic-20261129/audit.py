import re
import sys
from pathlib import Path

report = Path(sys.argv[1]).read_text()
expected = int(sys.argv[2])

allowed = {
    "propext",
    "Classical.choice",
    "Quot.sound",
}

pattern = (
    r"(?m)^'([^'\n]+)'\s+"
    r"(?:depends on axioms:\s*\[([^\]]*)\]"
    r"|does not depend on any axioms)"
)

if "sorryAx" in report or "uses 'sorry'" in report:
    raise SystemExit("STOP_SORRY")

if re.search(r"(?m)^.*:\d+:\d+: error:", report):
    raise SystemExit("STOP_LEAN_ERROR")

rows = re.findall(pattern, report)
unique = {}

for name, raw in rows:
    axioms = frozenset(
        x.strip() for x in raw.split(",")
        if x.strip()
    )

    if axioms - allowed:
        raise SystemExit(
            f"STOP_FORBIDDEN_AXIOMS: {name}: {axioms-allowed}"
        )

    if name in unique and unique[name] != axioms:
        raise SystemExit(
            f"STOP_INCONSISTENT_DUPLICATE: {name}"
        )

    unique[name] = axioms

if len(unique) != expected:
    raise SystemExit(
        f"STOP_UNIQUE_COUNT: {len(unique)} != {expected}"
    )

for name in unique:
    print("AXIOM_PASS:", name)

print("RAW_REPORTS:", len(rows))
print("DUPLICATE_REPORTS:", len(rows)-len(unique))
print("LEAN_AUDIT_PASS:", len(unique))
