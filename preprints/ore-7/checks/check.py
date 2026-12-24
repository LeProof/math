"""Rebuild and run the local diagnostics. No network or ProofGraph required."""
import difflib
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def check(command, reference):
    actual = subprocess.check_output(command, cwd=HERE, text=True)
    expected = (HERE / reference).read_text(encoding="utf-8")
    if actual != expected:
        diff = difflib.unified_diff(expected.splitlines(True), actual.splitlines(True),
                                    fromfile=reference, tofile="replay")
        raise SystemExit("".join(diff))
    print(actual, end="", flush=True)


if __name__ == "__main__":
    python = [sys.executable, "-I", "-B"]
    subprocess.run([*python, "path.py"], cwd=HERE, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp).resolve() / "parent")
        subprocess.run(["g++", "-O3", "-Wall", "-std=c++17", "parent.cpp",
                        "-o", binary], cwd=HERE, check=True)
        check([binary], "cpp.expected")
    check([*python, "audit.py"], "python.expected")
    print("All local tests passed. The general theorem still needs review.")
