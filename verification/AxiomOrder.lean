module

import all Lean.Util.CollectAxioms
import Lean

/-!
# Visiting the same type and constructor in two orders

This standalone diagnostic uses the axiom collector in Lean 4.34.0.
The field type visibly contains `Classical.choice`. Both runs start with
an empty local cache and share that cache between the two queries.
The declarations and imported environment stay fixed.
-/

open Lean

public inductive ChoiceIndex where
  | mk (value : Fin (Classical.choice (show Nonempty Nat from ⟨1⟩)))

run_cmd do
  let env := (← getEnv).setExporting false
  let imported := exportedAxiomsExt.getState (asyncMode := .mainOnly) env
  let collect := fun (order : Array Name) =>
    CollectAxioms.runM env do
      order.mapM fun n => do
        return (n, ← CollectAxioms.collectAndGet imported.find? n)
  let typeFirst := collect #[`ChoiceIndex, `ChoiceIndex.mk]
  let constructorFirst := collect #[`ChoiceIndex.mk, `ChoiceIndex]
  logInfo m!"Type first {repr typeFirst}"
  logInfo m!"Constructor first {repr constructorFirst}"
