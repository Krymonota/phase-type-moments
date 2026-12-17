"""Build the Lean modules, replay their proofs and inspect the paper statement."""

import subprocess
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
EXPECTED = (
    "'PhaseTypeMoments.scalar_step_one_based' depends on axioms: "
    "[propext, Classical.choice, Quot.sound]"
)


def main():
    subprocess.run(["lake", "build"], cwd=LEAN, check=True)
    subprocess.run(
        ["lake", "env", "leanchecker", "-v", "PhaseTypeMoments"], cwd=LEAN, check=True
    )
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "Statement.lean"],
        cwd=LEAN,
        check=False,
        text=True,
        stdout=subprocess.PIPE,
    )
    print(result.stdout, end="")
    result.check_returncode()
    if result.stdout.strip() != EXPECTED:
        raise SystemExit("Unexpected axiom report for the scalar inequality.")


if __name__ == "__main__":
    main()
