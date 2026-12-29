import Challenge
import Lean.DeclarationRange
import Lean.Util.CollectAxioms

/-!
Read-only check of the release manifest, independent of the proof files.
Run from the project root with `lake env lean verification/Audit.lean`.
The table printed here also supplies source locations for the review index.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let text ← IO.FS.readFile "verification/targets.txt"
  let names := (text.splitOn "\n").map String.trim |>.filter (!·.isEmpty)
  if names.length != names.eraseDups.length then throwError "duplicate target"
  if names.length != 266 then throwError "expected 266 distinct theorems"
  for target in names do
    let n := target.toName
    let some (.thmInfo _) := env.find? n | throwError "missing theorem {n}"
    let some i := env.getModuleIdxFor? n | throwError "missing module for {n}"
    let mod := env.header.moduleNames[i.toNat]!
    unless mod == `Challenge || (`Geometry).isPrefixOf mod do
      throwError "target {n} is outside the project"
    let some loc ← findDeclarationRanges? n | throwError "missing source for {n}"
    let axs ← collectAxioms n
    for ax in axs do
      unless [`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unapproved axiom {ax} in {n}"
    IO.println s!"TARGET {n} {mod} {loc.selectionRange.pos.line} {loc.range.endPos.line}"
  IO.println s!"Checked {names.length} named theorems and their axioms."
