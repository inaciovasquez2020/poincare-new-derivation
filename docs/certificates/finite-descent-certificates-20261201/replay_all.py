"""Replay the saved finite certificates in an isolated directory."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


CERTIFICATES = {
    "cross-polytope": ("verify.py", "checkpoint-142.json"),
    "paired-edge-escape": ("verify.py",),
    "600cell-escape": ("verify.py", "tetrahedra.json"),
    "600cell-radial": ("replay.py", "tetrahedra.json"),
    "u16-radial": ("verify.py",),
    "u16-coupled": ("verify.py",),
}
RUNTIME_METADATA = {"elapsed", "elapsed_seconds", "python"}


def result_fields(receipt):
    return {
        key: value
        for key, value in json.loads(receipt.read_text()).items()
        if key not in RUNTIME_METADATA
    }


def main():
    root = Path(__file__).resolve().parent
    env = os.environ.copy()
    env["PYTHONHASHSEED"] = "0"
    env.pop("PYTHONOPTIMIZE", None)
    with TemporaryDirectory(prefix="finite-poincare-replay-") as tmp:
        for certificate, inputs in CERTIFICATES.items():
            original = root / certificate
            scratch = Path(tmp) / certificate
            scratch.mkdir()
            for name in inputs:
                shutil.copy2(original / name, scratch / name)
            print(f"Running {certificate}", flush=True)
            run = subprocess.run(
                [sys.executable, inputs[0]], cwd=scratch, env=env,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            if run.returncode:
                print(run.stdout, end="", file=sys.stderr)
                print(run.stderr, end="", file=sys.stderr)
                raise SystemExit(
                    f"{certificate} did not finish successfully (exit {run.returncode})"
                )
            expected = result_fields(original / "ORIGINAL-VERIFICATION.json")
            if result_fields(scratch / "VERIFICATION.json") != expected:
                raise SystemExit(f"{certificate} replay differs from the original receipt")
            if result_fields(original / "VERIFICATION.json") != expected:
                raise SystemExit(f"{certificate} saved receipts disagree")
            if "tetrahedra.json" in inputs:
                if (scratch / "tetrahedra.json").read_bytes() != (
                    original / "tetrahedra.json"
                ).read_bytes():
                    raise SystemExit(f"{certificate} replay changed the tetrahedra fixture")
            print(f"{certificate} PASS", flush=True)


if __name__ == "__main__":
    main()
