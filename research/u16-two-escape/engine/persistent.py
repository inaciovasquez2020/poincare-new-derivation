import ast
import hashlib
import json
import resource
import shutil
import sqlite3
import sys
import time
from pathlib import Path

BUDGET = 2
MAX_STATES = 10_000_000
MAX_DISK = 16 * 2**30
MAX_RSS = 2 * 2**30
MIN_FREE = 32 * 2**30
LIMIT = 3600
BATCH = 128
WIDTH = 298

# Recover the authenticated definitions and exact enumerator.
tree = ast.parse(Path("generalized.py").read_text())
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
), globals())

assert len(T) == 2380

# Restore persistent-search limits after loading definitions.
LIMIT = 3600
MAX_RSS = 2 * 2**30

def enc(z):
    return z.to_bytes(WIDTH,"little")

def dec(b):
    return int.from_bytes(b,"little")

def disk_usage():
    return sum(
        p.stat().st_size
        for p in Path(".").glob("search.sqlite*")
        if p.is_file()
    )

def memory_usage():
    r = resource.getrusage(
        resource.RUSAGE_SELF
    ).ru_maxrss
    return r if sys.platform == "darwin" else r*1024

db = sqlite3.connect("search.sqlite")
db.execute("PRAGMA journal_mode=WAL")
db.execute("PRAGMA synchronous=FULL")
db.execute("PRAGMA cache_size=-65536")
db.execute("PRAGMA wal_autocheckpoint=4096")

db.execute("""
CREATE TABLE IF NOT EXISTS metadata (
    key TEXT PRIMARY KEY,
    value TEXT NOT NULL
)
""")

db.execute("""
CREATE TABLE IF NOT EXISTS counters (
    key TEXT PRIMARY KEY,
    value INTEGER NOT NULL
)
""")

fingerprint = hashlib.sha256(
    Path("parent-search.py").read_bytes()
    + Path("generalized.py").read_bytes()
    + Path("persistent.py").read_bytes()
).hexdigest()

expected = {
    "fingerprint":fingerprint,
    "budget":str(BUDGET),
    "encoding_width":str(WIDTH),
    "policy":"terminal_center_v1"
}

stored = dict(db.execute(
    "SELECT key,value FROM metadata"
))

if not stored:
    assert db.execute(
        "SELECT COUNT(*) FROM states"
    ).fetchone()[0] == 136256

    assert db.execute("""
        SELECT COUNT(*) FROM states
        WHERE cost!=0 OR expanded!=0
    """).fetchone()[0] == 0

    db.executemany(
        "INSERT INTO metadata VALUES(?,?)",
        expected.items()
    )
    db.commit()
else:
    assert all(
        stored.get(k)==v
        for k,v in expected.items()
    )

assert db.execute(
    "PRAGMA quick_check"
).fetchone()[0] == "ok"

def increment(key,n=1):
    db.execute("""
        INSERT INTO counters VALUES(?,?)
        ON CONFLICT(key) DO UPDATE
        SET value=value+excluded.value
    """,(key,n))

def trace(ident,final=None):
    path = [] if final is None else [final]
    seen = set()

    while ident is not None:
        assert ident not in seen
        seen.add(ident)

        row = db.execute("""
            SELECT parent,move
            FROM states WHERE id=?
        """,(ident,)).fetchone()

        assert row is not None
        ident,m = row
        typ,A,B = json.loads(m)
        path.append((typ,tuple(A),tuple(B)))

    return list(reversed(path))

def add_state(z,cost,parent,move):
    assert 0 <= cost <= BUDGET

    if J(z)+2*cost > 208+2*BUDGET:
        increment("junction_pruned")
        return

    old = db.execute("""
        SELECT id,cost,expanded
        FROM states WHERE state=?
    """,(enc(z),)).fetchone()

    if old is not None:
        ident,oldcost,expanded = old

        if oldcost <= cost:
            increment("dominated")
            return

        # A higher-cost queued state may be improved,
        # but an expanded state must never be improved.
        assert expanded == 0

        db.execute("""
            UPDATE states
            SET cost=?,parent=?,move=?
            WHERE id=?
        """,(
            cost,parent,json.dumps(move),ident
        ))
        increment("cost_improved")
        return

    db.execute("""
        INSERT INTO states
        (state,cost,parent,move,expanded)
        VALUES(?,?,?,?,0)
    """,(
        enc(z),cost,parent,json.dumps(move)
    ))
    increment("inserted")

def total_states():
    return db.execute(
        "SELECT MAX(id) FROM states"
    ).fetchone()[0] or 0

def resource_guard(start):
    if time.monotonic()-start >= LIMIT:
        return "TIME"
    if total_states() >= MAX_STATES:
        return "STATES"
    if memory_usage() >= MAX_RSS:
        return "MEMORY"
    if disk_usage() >= MAX_DISK:
        return "DISK"
    if shutil.disk_usage(".").free < MIN_FREE:
        return "FREE_DISK"
    return None

def snapshot(status,witness=None,profile=None):
    layers = [
        {
            "cost":c,
            "states":n,
            "expanded":e,
            "pending":n-e
        }
        for c,n,e in db.execute("""
            SELECT cost,COUNT(*),SUM(expanded)
            FROM states GROUP BY cost
            ORDER BY cost
        """)
    ]

    result = {
        "status":status,
        "escape_budget":BUDGET,
        "layers":layers,
        "counts":dict(db.execute(
            "SELECT key,value FROM counters"
        )),
        "disk_bytes":disk_usage(),
        "peak_rss_bytes":memory_usage(),
        "clique_pruning":False,
        "junction_threshold":212,
        "witness":witness,
        "profile":profile or [],
        "global_poincare":"OPEN"
    }

    p = Path("VERIFICATION.tmp")
    p.write_text(json.dumps(result,indent=2)+"\n")
    p.replace("VERIFICATION.json")

    print(json.dumps(result,indent=2),flush=True)

start = time.monotonic()
processed = 0
status = "INCOMPLETE"
witness = None
profile = None

print("=== PERSISTENT LAYERED SEARCH ===",flush=True)

try:
    while True:
        reason = resource_guard(start)
        if reason:
            status = "INCOMPLETE_RESOURCE_GUARD_"+reason
            break

        # Always process the lowest available escape cost.
        first = db.execute("""
            SELECT cost FROM states
            WHERE expanded=0
            ORDER BY cost,id LIMIT 1
        """).fetchone()

        if first is None:
            status = "EXHAUSTED"
            break

        cost = first[0]

        rows = db.execute("""
            SELECT id,state
            FROM states
            WHERE expanded=0 AND cost=?
            ORDER BY id LIMIT ?
        """,(cost,BATCH)).fetchall()

        with db:
            for ident,blob in rows:
                z = dec(blob)
                assert enc(z)==blob

                if pc(z)<=104:
                    witness = trace(ident)
                    profile = replay(witness,BUDGET)
                    status = "WITNESS_FOUND"
                    break

                if pc(z & V)==4:
                    r = removal(z)
                    if r and pc(r[0])<=103:
                        witness = trace(ident,r[1])
                        profile = replay(witness,BUDGET)
                        status = "WITNESS_FOUND"
                        break

                elif J(z)+2*cost <= 212:
                    for y,m in options2(z,True):
                        assert J(y)>=J(z)
                        add_state(y,cost,ident,m)
                        increment("radial_edges")

                    if cost < BUDGET:
                        # The optimized first-escape enumerator
                        # is valid only on the radial prefix.
                        opts = (
                            options2(z,False)
                            if cost==0
                            else general_escape(z)
                        )

                        for y,m in opts:
                            assert J(y)>=J(z)-2
                            add_state(y,cost+1,ident,m)
                            increment("escape_edges")

                db.execute("""
                    UPDATE states SET expanded=1
                    WHERE id=?
                """,(ident,))

                increment("expanded")
                processed += 1

                reason = resource_guard(start)
                if reason:
                    status = (
                        "INCOMPLETE_RESOURCE_GUARD_"
                        + reason
                    )
                    break

        if witness or status.startswith(
            "INCOMPLETE_RESOURCE_GUARD_"
        ):
            break

        if processed % 4096 < BATCH:
            print(
                "COST",cost,
                "STATES",total_states(),
                "SESSION_EXPANDED",processed,
                "DISK_MIB",round(disk_usage()/2**20,1),
                "RSS_MIB",round(memory_usage()/2**20,1),
                "SECONDS",round(time.monotonic()-start,1),
                flush=True
            )

except KeyboardInterrupt:
    db.rollback()
    status = "INCOMPLETE_INTERRUPTED"

db.execute("PRAGMA wal_checkpoint(TRUNCATE)")

assert db.execute(
    "PRAGMA quick_check"
).fetchone()[0]=="ok"

snapshot(status,witness,profile)
db.close()

sys.exit(124 if status.startswith("INCOMPLETE") else 0)
