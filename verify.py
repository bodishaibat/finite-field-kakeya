"""Run the Linux comparison on the pinned Lean toolchain."""
import json
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

from check_sources import inspect, read, root


def comparator_config(prefix):
    config = json.loads(read("comparator.json"))
    config["external_kernels"] = {
        key: [str(prefix / "bin" / name)] for key, name in
        (("nanoda", "nanoda_bin"), ("con-ron", "con-ron"))}
    return config


def main():
    os.chdir(root)
    inspect()
    if sys.platform != "linux":
        raise SystemExit("Use Linux with Bubblewrap for Lean Comparator.")
    for exe in ("lean", "lake", "bwrap", "git"):
        if shutil.which(exe) is None:
            raise SystemExit(f"Missing executable: {exe}")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    os.environ["PATH"] = str(prefix / "bin") + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.37.1," not in version:
        raise SystemExit("Expected Lean 4.37.1")
    for exe in ("leanchecker", "leanexport", "nanoda_bin", "con-ron"):
        if not os.access(prefix / "bin" / exe, os.X_OK):
            raise SystemExit(f"Toolchain lacks {exe}")
    cfg = comparator_config(prefix)
    subprocess.run(["lake", "exe", "cache", "get"], check=True)
    subprocess.run(["lake", "build", "Challenge"], check=True)
    subprocess.run(["lake", "build", "Solution"], check=True)
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "comparison.json"
        path.write_text(json.dumps(cfg), encoding="utf-8")
        print("Comparing", *cfg["theorem_names"], sep="\n", flush=True)
        subprocess.run(["lake", "comparator", "--config", str(path)], check=True)


if __name__ == "__main__":
    main()
