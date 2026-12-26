import ast
import hashlib
import sqlite3
import shutil
from pathlib import Path

source = Path("persistent.py")
original = source.read_bytes()
tree = ast.parse(original)

fingerprint = hashlib.sha256(
    Path("parent-search.py").read_bytes()
    + Path("generalized.py").read_bytes()
    + original
).hexdigest()

db = sqlite3.connect(
    "file:search.sqlite?mode=ro",
    uri=True
)

assert db.execute(
    "PRAGMA quick_check"
).fetchone()[0] == "ok"

metadata = dict(db.execute(
    "SELECT key,value FROM metadata"
))

assert metadata["fingerprint"] == fingerprint
assert metadata["budget"] == "2"

print("CHECKPOINT_FINGERPRINT := PASS",flush=True)

layers = list(db.execute("""
    SELECT cost,COUNT(*),SUM(expanded)
    FROM states
    GROUP BY cost ORDER BY cost
"""))

print("STARTING_LAYERS :=",layers,flush=True)

db.close()

assert shutil.disk_usage(".").free >= 32*2**30

matches = []

for i,node in enumerate(tree.body):
    if isinstance(node,ast.Assign):
        if any(
            isinstance(t,ast.Name)
            and t.id=="start"
            for t in node.targets
        ):
            matches.append(i)

assert len(matches)==1

# Insert after all inherited definitions and before
# the persistent execution loop.
override = ast.parse("""
assert MAX_STATES == 1200000

MAX_STATES = 10000000

assert LIMIT == 3600
assert MAX_RSS == 2 * 2**30
assert MAX_DISK == 16 * 2**30
assert BUDGET == 2
assert BATCH == 128

print("EFFECTIVE_MAX_STATES :=",MAX_STATES,flush=True)
print("RESOURCE_OVERRIDE := PASS",flush=True)
""").body

i = matches[0]
tree.body[i:i] = override
ast.fix_missing_locations(tree)

assert source.read_bytes()==original

exec(
    compile(tree,"persistent.py","exec"),
    {"__name__":"__main__",
     "__file__":str(source)}
)
