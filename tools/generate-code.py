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

- The code as `forge build` compiles it with the settings of `evm/foundry.toml`.
- `tools/generate-code.py` writes this file, and CI checks it against a fresh build.
- One big-endian number holds the code, so a fact about a byte costs the same at every position.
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
        + "/-- The code as one number, the first byte highest. -/\n"
        + "def CODE_NUMBER : Nat :=\n"
        + "  -- One literal on one line, which Lean elaborates at once.\n"
        + "  --\n"
        + f"  -- Its SHA-256 is `{digest}`.\n"
        + f"  0x{code.hex()}\n\n"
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
