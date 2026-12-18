#!/usr/bin/env python3
"""Byte-compare each ported Millennium file against the 603053dc source.

Prints a unified diff for every difference. Exit status 0 always when the
files can be read (differences are expected and listed in PORT_EDITS.md);
exit 2 if a source or port path is missing.
"""
from __future__ import annotations

import argparse
import difflib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_SOURCE = ROOT / "pins/LeanMillennium-603053dc/Problems/PVersusNP/Millennium.lean"
DEFAULT_PORT = ROOT / "Millennium/PVersusNP/Millennium.lean"

# Ported file → original file at 603053dc
PAIRS = [
    (
        "Millennium/PVersusNP/Millennium.lean",
        "pins/LeanMillennium-603053dc/Problems/PVersusNP/Millennium.lean",
    )
]


def unified_diff(old: str, new: str, old_name: str, new_name: str) -> str:
    old_lines = old.splitlines(keepends=True)
    new_lines = new.splitlines(keepends=True)
    # Ensure a trailing newline is visible in the diff if only one side has it
    if old_lines and not old.endswith("\n"):
        old_lines[-1] = old_lines[-1] + "\n"
    if new_lines and not new.endswith("\n"):
        new_lines[-1] = new_lines[-1] + "\n"
    return "".join(
        difflib.unified_diff(old_lines, new_lines, fromfile=old_name, tofile=new_name)
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    root: Path = args.root
    missing = False
    any_diff = False
    for port_rel, src_rel in PAIRS:
        port_path = root / port_rel
        src_path = root / src_rel
        if not src_path.is_file():
            print(f"MISSING SOURCE {src_path}", file=sys.stderr)
            missing = True
            continue
        if not port_path.is_file():
            print(f"MISSING PORT {port_path}", file=sys.stderr)
            missing = True
            continue
        src = src_path.read_bytes()
        port = port_path.read_bytes()
        print(f"=== {port_rel}  vs  {src_rel} ===")
        print(f"source bytes: {len(src)}  sha256: {_sha256(src)}")
        print(f"port   bytes: {len(port)}  sha256: {_sha256(port)}")
        if src == port:
            print("IDENTICAL")
            continue
        any_diff = True
        # Decode as UTF-8 for a readable unified diff; also report if encodings differ.
        try:
            src_txt = src.decode("utf-8")
            port_txt = port.decode("utf-8")
        except UnicodeDecodeError as e:
            print(f"BINARY or non-UTF8 difference ({e})")
            continue
        diff = unified_diff(src_txt, port_txt, src_rel, port_rel)
        print(diff if diff else "TEXT EQUAL after UTF-8 decode, but raw bytes differ")
    if missing:
        return 2
    return 1 if any_diff else 0


def _sha256(data: bytes) -> str:
    import hashlib

    return hashlib.sha256(data).hexdigest()


if __name__ == "__main__":
    # Differences are expected and listed in PORT_EDITS.md; print them and
    # exit 1 when any exist so CI can distinguish "identical" from "documented edits".
    raise SystemExit(main())
