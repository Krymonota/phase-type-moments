"""Build the formal proofs, replay them and check the axioms of the selected results."""

import subprocess
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1] / "lean"
RESULTS = (
    "PhaseTypeMoments.scalar_step",
    "PhaseTypeMoments.scalar_step_one_based",
    "PhaseTypeMoments.scalar_integer_steps",
    "PhaseTypeMoments.RenewalModel.ratio",
    "PhaseTypeMoments.RenewalModel.ratio_with_atom",
)
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def main():
    subprocess.run(["lake", "build"], cwd=LEAN, check=True)
    subprocess.run(
        ["lake", "env", "leanchecker", "-v", "PhaseTypeMoments"], cwd=LEAN, check=True
    )
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "Statement.lean"],
        cwd=LEAN,
        text=True,
        stdout=subprocess.PIPE,
        check=False,
    )
    print(result.stdout, end="")
    result.check_returncode()
    expected = [f"'{name}' depends on axioms: {AXIOMS}" for name in RESULTS]
    if result.stdout.strip().splitlines() != expected:
        raise SystemExit("Unexpected axiom report for the selected results.")


if __name__ == "__main__":
    main()
