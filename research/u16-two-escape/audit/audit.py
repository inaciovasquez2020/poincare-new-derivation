import ast
import hashlib
import json
import os
import resource
import sqlite3
import sys
import time
from pathlib import Path

D = Path(os.environ["D"])
A = Path(os.environ["A"])

os.chdir(D)

tree = ast.parse(
    (D/"generalized.py").read_text()
)

body = []

for node in tree.body:
    if isinstance(node, ast.Expr) and isinstance(
        node.value, ast.Call
    ):
        f = node.value.func
        if isinstance(f, ast.Name) and f.id == "print":
            break
    body.append(node)
else:
    raise RuntimeError("Definition boundary missing")

exec(compile(
    ast.Module(body=body,type_ignores=[]),
    "generalized.py",
    "exec"
),globals())

AUDIT_SECONDS = 7200
AUDIT_RSS = 2 * 2**30
AUDIT_WIDTH = 298

start = time.monotonic()

db = sqlite3.connect(
    "file:search.sqlite?mode=ro",
    uri=True
)

db.execute("PRAGMA query_only=ON")
db.execute("PRAGMA cache_size=-65536")
db.execute("BEGIN")

assert db.execute(
    "PRAGMA integrity_check"
).fetchone()[0] == "ok"

print("DATABASE_INTEGRITY := PASS",flush=True)

metadata = dict(db.execute(
    "SELECT key,value FROM metadata"
))

fingerprint = hashlib.sha256(
    Path("parent-search.py").read_bytes()
    + Path("generalized.py").read_bytes()
    + Path("persistent.py").read_bytes()
).hexdigest()

assert metadata["fingerprint"] == fingerprint
assert metadata["budget"] == "2"

print("SOURCE_FINGERPRINT := PASS",flush=True)

layers = list(db.execute("""
    SELECT cost,COUNT(*),SUM(expanded)
    FROM states
    GROUP BY cost ORDER BY cost
"""))

assert layers == [
    (0,136256,136256),
    (1,498204,498204),
    (2,950272,950272)
]

print("EXACT_LAYER_COUNTS := PASS",flush=True)

assert db.execute("""
    SELECT COUNT(*)
    FROM states AS s
    LEFT JOIN states AS p ON s.parent=p.id
    WHERE s.parent IS NOT NULL
      AND (
          p.id IS NULL
          OR p.cost>s.cost
          OR s.cost-p.cost>1
      )
""").fetchone()[0] == 0

print("PARENT_COST_CONSISTENCY := PASS",flush=True)

assert db.execute("""
    SELECT COUNT(*) FROM states
    WHERE length(state)!=298
       OR cost NOT IN (0,1,2)
       OR expanded!=1
""").fetchone()[0] == 0

print("STATE_ENCODING := PASS",flush=True)

def encode(z):
    return z.to_bytes(AUDIT_WIDTH,"little")

def lookup(z):
    row = db.execute("""
        SELECT cost FROM states WHERE state=?
    """,(encode(z),)).fetchone()

    return None if row is None else row[0]

counts = {
    "states":0,
    "radial_edges":0,
    "escape_edges":0,
    "junction_pruned":0,
    "covered_edges":0,
    "terminal_prefixes":0,
    "terminal_prefix_escape_edges":0,
    "one_escape_regression":0,
    "parent_transitions":0
}

def report(status):
    result = {
        "status":status,
        "counts":counts,
        "elapsed_seconds":time.monotonic()-start,
        "database":str(D/"search.sqlite"),
        "clique_pruning":False,
        "lean_verification":"NOT_RUN",
        "global_poincare":"OPEN"
    }

    (A/"VERIFICATION.json").write_text(
        json.dumps(result,indent=2)+"\n"
    )

    print(json.dumps(result,indent=2),flush=True)

def guard():
    rss = resource.getrusage(
        resource.RUSAGE_SELF
    ).ru_maxrss

    if sys.platform != "darwin":
        rss *= 1024

    if time.monotonic()-start >= AUDIT_SECONDS:
        report("INCOMPLETE_TIME_GUARD")
        sys.exit(124)

    if rss >= AUDIT_RSS:
        report("INCOMPLETE_MEMORY_GUARD")
        sys.exit(124)

print("=== INITIALIZATION COVERAGE ===",flush=True)

for seed in seeds:
    z = (O ^ bit[seed]) | mask(
        f+(x,) for f in C(seed,3)
    )
    assert lookup(z)==0

print("RADIAL_INITIALIZATION := PASS",flush=True)

print("=== INDEPENDENT TRANSITION CLOSURE ===",flush=True)

for ident,blob,cost,parent,mtext in db.execute("""
    SELECT id,state,cost,parent,move
    FROM states ORDER BY id
"""):
    z = int.from_bytes(blob,"little")

    assert encode(z)==blob
    assert pc(z)>104,("DIRECT_DESCENT",ident)

    terminal = pc(z & V)==4

    if cost==1 and J(z)<=208:
        counts["one_escape_regression"] += 1

    if cost>0:
        assert J(z)+2*cost<=212

    if terminal:
        r = removal(z)

        assert not (
            r and pc(r[0])<=103
        ),("TERMINAL_DESCENT",ident)

        if cost==0:
            counts["terminal_prefixes"] += 1

    # Independently check the stored predecessor.
    if parent is not None:
        prow = db.execute("""
            SELECT state,cost
            FROM states WHERE id=?
        """,(parent,)).fetchone()

        assert prow is not None

        pz = int.from_bytes(prow[0],"little")
        pcost = prow[1]

        typ,AA,BB = json.loads(mtext)
        AA,BB = tuple(AA),tuple(BB)

        old = mask(
            tuple(sorted(AA+f))
            for f in C(BB,len(BB)-1)
        )

        new = mask(
            tuple(sorted(BB+f))
            for f in C(AA,len(AA)-1)
        )

        assert pz & old == old
        assert pz & new == 0
        assert ((pz ^ old) | new)==z

        assert cost == pcost + int(
            not radial_move((typ,AA,BB))
        )

        counts["parent_transitions"] += 1

    # Positive-cost terminal states are terminal
    # under the original suffix policy.
    if not (terminal and cost>0):
        for y,m in general_options(z):
            radial = radial_move(m)

            if radial:
                if terminal:
                    continue

                nc = cost
                counts["radial_edges"] += 1

                assert J(y)>=J(z)
            else:
                if cost==2:
                    continue

                nc = cost+1
                counts["escape_edges"] += 1

                assert J(y)>=J(z)-2

                if terminal and cost==0:
                    counts[
                        "terminal_prefix_escape_edges"
                    ] += 1

            if J(y)+2*nc>212:
                counts["junction_pruned"] += 1
                continue

            actual = lookup(y)

            assert actual is not None,(
                "MISSING_SUCCESSOR",ident,m,nc
            )

            assert actual<=nc,(
                "COST_DOMINANCE_FAILURE",
                ident,m,nc,actual
            )

            counts["covered_edges"] += 1

    counts["states"] += 1

    if counts["states"] % 4096 == 0:
        guard()

    if counts["states"] % 25000 == 0:
        print(
            "AUDITED",counts["states"],
            "COVERED_EDGES",counts["covered_edges"],
            "SECONDS",round(time.monotonic()-start,1),
            flush=True
        )

assert counts["states"]==1584732
assert counts["terminal_prefixes"]==26
assert counts["terminal_prefix_escape_edges"]==104
assert counts["one_escape_regression"]==354144

print("ONE_ESCAPE_REGRESSION := PASS",flush=True)
print("TERMINAL_PREFIX_COVERAGE := PASS",flush=True)
print("NO_STRICT_DESCENT_WITNESS := PASS",flush=True)

db.close()

report("INDEPENDENT_CLOSURE_PASS")
