module

import Lean
import all Erdos364Solution
import all EffectiveGranville.Statement

/-! The comparison fixture is read as data. Its environment, proof terms
and extensions are never imported into the solution. -/

open Lean

private meta def compareExpr (env : Environment) (n : Name) (x y : Expr) : MetaM Unit := do
  let _ ← ofExceptKernelException (Lean.Kernel.check env {} x)
  unless x == y do throwError "structural mismatch at {n}"
  unless Lean.Kernel.isDefEqGuarded env {} x y do throwError "mismatch at {n}"

run_meta do
  let env ← getEnv
  if (env.getModuleIdx? `Erdos364Challenge).isSome then throwError "Erdos364Challenge was imported"
  let path ← findOLean `Erdos364Challenge
  let parts ← readModuleDataParts #[path, OLeanLevel.server.adjustFileName path,
    OLeanLevel.private.adjustFileName path]
  let mut challenge : NameMap ConstantInfo := {}
  for (part, _) in parts do
    for c in part.constants do challenge := challenge.insert c.name c
  let mut todo := #[``Erdos364.powerful_triple_cutoff, ``Erdos364.erdos_364.variants.strong]
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := challenge.find? n | throwError "missing challenge declaration {n}"
    let some s := env.checked.get.find? n | throwError "missing solution declaration {n}"
    unless c.levelParams == s.levelParams do throwError "universe mismatch at {n}"
    compareExpr env n c.type s.type
    let mut deps := c.type.getUsedConstants
    match c, s with
    | .thmInfo _, .thmInfo _ =>
      logInfo m!"{n} Challenge/Solution Kernel.isDefEq=true"
    | .defnInfo d, .defnInfo e =>
      compareExpr env n d.value e.value
      deps := deps ++ d.value.getUsedConstants
    | _, _ => throwError "unexpected declaration kind at {n}"
    for dep in deps do
      if challenge.contains dep || (`EffectiveGranville).isPrefixOf dep ||
          (`Erdos364).isPrefixOf dep then todo := todo.push dep
  logInfo m!"Compared {seen.size} declarations from Erdos364Challenge without importing it"
