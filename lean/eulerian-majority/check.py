"""Build the proof, inspect the reported axioms, and replay both import trees."""

from pathlib import Path
import os
import re
import subprocess
import sys


PROJECT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "EulerianMajority.conjecture5",
    "Splitting.adjacency_equity",
    "Splitting.equitable_majority",
    "Splitting.conjecture",
    "Splitting.direct_all",
    "Splitting.direct_four",
    "Splitting.direct_few",
    "TrailResidues.words",
}


def main():
    env = dict(os.environ, NO_COLOR="1")
    env.setdefault("LEAN_NUM_THREADS", "4")
    pin = (PROJECT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = subprocess.check_output(["lean", "--version"], cwd=PROJECT, text=True)
    if f"version {pin}," not in version:
        sys.exit(f"Expected Lean {pin}, got {version.strip()}")
    print(version.strip(), flush=True)
    build = subprocess.run(
        ["lake", "build"], cwd=PROJECT, env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(build.stdout, end="", flush=True)
    build.check_returncode()

    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", build.stdout)
    seen = set()
    for name, axioms in reports:
        extra = set(axioms.split(", ")) - ALLOWED
        if extra:
            sys.exit(f"Unexpected axioms for {name}: {sorted(extra)}")
        seen.add(name)
    if not REQUIRED <= seen:
        sys.exit(f"Missing axiom reports for {sorted(REQUIRED - seen)}")
    print(f"Checked axiom reports for {len(seen)} declarations.", flush=True)

    # --fresh replays the transitive imports as well as the target module.
    for module in ("EulerianMajority", "Routes"):
        print(f"Replaying {module} in a fresh environment…", flush=True)
        subprocess.run(
            ["lake", "env", "leanchecker", "--fresh", "-v", module],
            cwd=PROJECT, env=env, check=True,
        )
    print("Both kernel replays passed.")


if __name__ == "__main__":
    main()
