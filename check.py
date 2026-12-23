"""Unified pure-stdlib deterministic verification runner for PC-1936."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
EXPECTED_CHALLENGE_SHA256 = (
    "9c001379e4cb1f74c2f7898c9d32b1648524e0878059a54f144e5325ca8dd2a3"
)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_lean_sources() -> None:
    challenge_path = ROOT / "Challenge.lean"
    solution_path = ROOT / "Solution.lean"

    challenge_sha = sha256_file(challenge_path)
    assert challenge_sha == EXPECTED_CHALLENGE_SHA256, (
        f"Challenge.lean SHA-256 mismatch: {challenge_sha}"
    )

    challenge_lines = challenge_path.read_text(encoding="utf-8").splitlines(keepends=True)
    end_idx = next(
        i for i, line in enumerate(challenge_lines) if line.strip() == "end PC001936"
    )
    official_prefix = "".join(challenge_lines[: end_idx + 1])

    solution_text = solution_path.read_text(encoding="utf-8")
    assert solution_text.startswith(official_prefix), (
        "Solution.lean prefix does not match Challenge.lean lines 1..77 byte-for-byte."
    )
    for forbidden in ("sorry", "axiom ", "native_decide", "ofReduceBool"):
        assert forbidden not in solution_text, (
            f"Forbidden token {forbidden!r} found in Solution.lean."
        )

    print(f"Challenge.lean SHA-256 verified: {challenge_sha}")
    print(
        f"Solution.lean prefix matches Challenge.lean lines 1..{end_idx + 1} "
        "byte-for-byte (0 sorry, 0 extra axioms, 0 native_decide)."
    )


def verify_tex_table() -> None:
    tex = (ROOT / "PC1936.tex").read_text(encoding="utf-8")
    rows = re.findall(r"^(\d+(?:&\d*){8})\\\\$", tex, re.M)
    assert len(rows) == 10, f"Expected 10 weight table rows in PC1936.tex, got {len(rows)}"
    lower_count = 0
    upper_count = 0
    for row in rows:
        fields = row.split("&")
        for idx in (0, 3):
            if fields[idx]:
                lower_count += 1
        if fields[6]:
            upper_count += 1
    assert lower_count == 19 and upper_count == 6, (
        f"Unexpected shell counts in PC1936.tex: lower={lower_count}, upper={upper_count}"
    )
    print(f"PC1936.tex weight table verified: {lower_count} lower shells, {upper_count} upper shells.")


def run_certificate(script_name: str) -> None:
    script = ROOT / script_name
    proc = subprocess.run(
        [sys.executable, "-B", str(script)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    if proc.stderr:
        raise RuntimeError(f"{script_name} produced stderr:\n{proc.stderr}")
    for line in proc.stdout.splitlines():
        print(f"[{script_name}] {line}")


def main() -> None:
    verify_lean_sources()
    verify_tex_table()
    run_certificate("square_certificate.py")
    run_certificate("empty_lattice.py")
    run_certificate("vector_certificate.py")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
