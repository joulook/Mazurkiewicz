import Mazurkiewicz.Mixed.Oracle
import Lean

/-!
# Mixed reference explorer: import audit of the oracle (`ImportAudit`)

The build of this module fails unless
the `Mazurkiewicz.*` modules in the environment of `Mixed.Oracle` are exactly `Mixed.Base` and
`Mixed.Oracle`. (`import Lean` is for this command only; it is Lean core.) The audit checks
imports, not semantic independence, which has to be checked by reading the code.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames.toList.filter fun n => (`Mazurkiewicz).isPrefixOf n
  let expected := [`Mazurkiewicz.Mixed.Base, `Mazurkiewicz.Mixed.Oracle]
  unless mods.length == expected.length && expected.all mods.contains do
    throwError m!"ImportAudit: the oracle's environment has Mazurkiewicz modules {mods}"
  logInfo m!"ImportAudit passed: {mods}"
