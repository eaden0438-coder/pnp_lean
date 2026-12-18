#!/usr/bin/env python3
"""Compare Mathlib declarations used by the Millennium port.

Source pin: fabf563a7c95a166b8d7b6efca11c8b4dc9d911f (LeanMillennium Mathlib, v4.31.0).
Current pin: 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 (this workspace, v4.37.0-rc1).

Files compared:
  Mathlib/Computability/Encoding.lean
  Mathlib/Computability/TuringMachine/Computable.lean
  Mathlib/Computability/TuringMachine/StackTuringMachine.lean

For each declaration named below, print IDENTICAL or a unified diff of the
extracted declaration body (from the command to the next top-level command,
including an immediately preceding doc comment and attributes). Names are
qualified by the Lean namespace they are declared in.
"""
from __future__ import annotations

import argparse
import difflib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OLD_ROOT = ROOT / "pins/mathlib-fabf563"
NEW_ROOT_DEFAULT = ROOT / ".lake/packages/mathlib"

# Declarations the Millennium ClayPVersusNP cone mentions or depends on.
DECLS = {
    "Mathlib/Computability/Encoding.lean": [
        "Encoding",
        "FinEncoding",
        "finEncodingBoolBool",
        "encodingBoolBool",
        "Encoding.Γ",
        "FinEncoding.ΓFin",
        "FinEncoding.toEncoding",
        "Encoding.encode_injective",
    ],
    "Mathlib/Computability/TuringMachine/Computable.lean": [
        "FinTM2",
        "TM2Outputs",
        "TM2OutputsInTime",
        "TM2ComputableAux",
        "TM2Computable",
        "TM2ComputableInTime",
        "TM2ComputableInPolyTime",
    ],
    "Mathlib/Computability/TuringMachine/StackTuringMachine.lean": [
        "Turing.TM2.Stmt",
        "Turing.TM2.Cfg",
        "Turing.TM2.stepAux",
        "Turing.TM2.step",
        "Turing.TM2.Reaches",
        "Turing.TM2.init",
        "Turing.TM2.eval",
    ],
}

CMD_RE = re.compile(
    r"^(structure|def|abbrev|theorem|lemma|class|inductive|instance)\s+(\S+)"
)
NS_RE = re.compile(r"^(namespace|section|end)\s+(\S+)?")


def extract_decls(text: str) -> dict[str, str]:
    """Map namespace-qualified declaration names to their source blocks."""
    lines = text.splitlines(keepends=True)
    ns_stack: list[str] = []
    starts: list[tuple[int, str, str]] = []  # (line, qualname, bare)
    for i, line in enumerate(lines):
        ns = NS_RE.match(line)
        if ns:
            kind, name = ns.group(1), ns.group(2)
            if kind in ("namespace", "section"):
                if name:
                    ns_stack.append(name)
                else:
                    ns_stack.append("")  # anonymous section
            elif kind == "end":
                if ns_stack:
                    ns_stack.pop()
            continue
        m = CMD_RE.match(line)
        if m:
            bare = m.group(2)
            prefix = ".".join(x for x in ns_stack if x)
            qual = f"{prefix}.{bare}" if prefix else bare
            starts.append((i, qual, bare))
    found: dict[str, str] = {}
    for i, (start, qual, bare) in enumerate(starts):
        end = starts[i + 1][0] if i + 1 < len(starts) else len(lines)
        for k in range(start + 1, end):
            s = lines[k]
            if (s.startswith("end ") or s == "end\n" or s.startswith("namespace ")
                    or s.startswith("section ") or s.startswith("module")
                    or s.startswith("/-!")):
                end = k
                break
        prelude = start
        j = start - 1
        while j >= 0 and lines[j].lstrip().startswith("@"):
            prelude = j
            j -= 1
        if j >= 0 and (lines[j].strip().endswith("-/") or lines[j].lstrip().startswith("/-")):
            k = j
            while k >= 0 and not lines[k].lstrip().startswith("/-"):
                k -= 1
            if k >= 0 and lines[k].lstrip().startswith("/-"):
                prelude = k
        while end > prelude and lines[end - 1].strip() == "":
            end -= 1
        block = "".join(lines[prelude:end])
        if not block.endswith("\n"):
            block += "\n"
        found[qual] = block
        found.setdefault(bare, block)
    return found


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--old", type=Path, default=OLD_ROOT)
    parser.add_argument("--new", type=Path, default=NEW_ROOT_DEFAULT)
    args = parser.parse_args()
    missing = False
    for rel, names in DECLS.items():
        old_p = args.old / rel
        new_p = args.new / rel
        print(f"\n######## {rel} ########")
        if not old_p.is_file():
            print(f"MISSING OLD {old_p}")
            missing = True
            continue
        if not new_p.is_file():
            print(f"MISSING NEW {new_p}")
            missing = True
            continue
        old_decls = extract_decls(old_p.read_text())
        new_decls = extract_decls(new_p.read_text())
        for name in names:
            print(f"\n--- {name} ---")
            old_b = old_decls.get(name)
            new_b = new_decls.get(name)
            if old_b is None and new_b is None:
                print("ABSENT from both pins")
                continue
            if old_b is None:
                print("ADDED in 31ce06ea (not present at fabf563)")
                print(new_b)
                continue
            if new_b is None:
                print("REMOVED in 31ce06ea (present at fabf563)")
                print(old_b)
                continue
            if old_b == new_b:
                print("IDENTICAL")
                continue
            diff = "".join(
                difflib.unified_diff(
                    old_b.splitlines(keepends=True),
                    new_b.splitlines(keepends=True),
                    fromfile=f"fabf563:{rel}:{name}",
                    tofile=f"31ce06ea:{rel}:{name}",
                )
            )
            print(diff)
    return 2 if missing else 0


if __name__ == "__main__":
    raise SystemExit(main())
