/-
Copyright (c) 2026 Eaden Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eaden Xu
-/
import Millennium.PVersusNP.Millennium
import Millennium.Axioms

/-!
# Port of LeanMillennium `ClayPVersusNP`

This Lake target holds a source-controlled port of the official
LeanMillenniumPrizeProblems statement of P versus NP, under the original
`Millennium` namespace. The port is restricted to `ClayPVersusNP` and the
definitions it depends on. Differences from commit `603053dc` are listed
in `PORT_EDITS.md` and printed by `checks/port_diff.py`.

This target does not import `PCNP` or `PCNPBridge`, and those default
targets do not import it, so the official Cook environment stays small
enough for `leanchecker` on a 15 GiB machine.
-/
