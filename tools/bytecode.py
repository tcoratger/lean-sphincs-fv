"""The bytes of the deployed code, read from Code.lean."""

import re
from pathlib import Path

CODE = Path(__file__).resolve().parents[1] / "LeanSphincsFv/Code.lean"


def read_code() -> bytes:
    """The bytes of the code, from the number and the size in Code.lean."""
    text = CODE.read_text()
    size = int(re.search(r"def CODE_SIZE : Nat := (\d+)", text).group(1))
    # The literal follows the comments of the definition.
    found = re.search(r"def CODE_NUMBER : Nat :=(?:\s*--[^\n]*)*\s*0x([0-9a-f]+)", text)
    number = int(found.group(1), 16)
    return number.to_bytes(size, "big")
