#!/usr/bin/env python3
"""Write the runtime bytecode of the verifier, as `forge build` compiles it, as a Lean constant."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ARTIFACT = ROOT / "evm/out/LeanSphincs.sol/LeanSphincs.json"
OUTPUT = ROOT / "LeanSphincsFv/Code.lean"

HEADER = """\
module

public import EthLib.Execution.Proofs.Evm.Logic.NatCode

/-!
# The runtime bytecode of `LeanSphincs`

The code that the proofs are about, as `forge build` compiles it with the settings of
`evm/foundry.toml`.

`tools/generate-code.py` writes this file, and CI fails if it differs from what the script writes
from a fresh build.

The code is stored as one number, the big-endian number of its bytes, so a fact about a byte costs
about the same at every position.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Execution.Evm.Logic

"""


def runtime_bytes(artifact: Path) -> bytes:
    """The deployed bytecode of a forge artifact."""
    obj = json.loads(artifact.read_text())["deployedBytecode"]["object"]
    return bytes.fromhex(obj.removeprefix("0x"))


def render(code: bytes) -> str:
    """The Lean file of the runtime bytecode."""
    digest = hashlib.sha256(code).hexdigest()
    return (
        HEADER
        + f"/-- The size of the code: {len(code)} bytes. -/\n"
        + f"def CODE_SIZE : Nat := {len(code)}\n\n"
        + "/-- The code as one number, the first byte highest.\n\n"
        + "It is one literal on one line, which Lean elaborates at once.\n\n"
        + f"The SHA-256 of its bytes is `{digest}`. -/\n"
        + f"def CODE_NUMBER : Nat :=\n  0x{code.hex()}\n\n"
        + "/-- The runtime bytecode of `LeanSphincs`. -/\n"
        + "def CODE : ByteArray := NatCode.ofNat CODE_NUMBER CODE_SIZE\n\n"
        + "end LeanSphincsFv\n"
    )


def main() -> int:
    """Write the file, or with --check fail if it differs from what would be written."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the file is stale")
    args = parser.parse_args()
    text = render(runtime_bytes(ARTIFACT))
    if not args.check:
        OUTPUT.write_text(text)
        return 0
    if OUTPUT.read_text() != text:
        print(f"{OUTPUT} is not the bytecode that forge builds", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
