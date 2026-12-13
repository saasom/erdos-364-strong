module

public import Lean
import all Erdos364Solution

/-!
# Audit of the two public results

Check all the solution proofs and recursively collect their axioms.
Run `sweep` in a full environment to inspect even private dependency bodies.
-/

namespace Erdos364.Audit
open Lean

private meta def allowed := #[`propext, `Classical.choice, `Quot.sound]

private meta def roots := #[``powerful_triple_cutoff, ``erdos_364.variants.strong]

private meta def checkSolution : MetaM Unit := do
  let env ← getEnv
  if (env.getModuleIdx? `Erdos364Challenge).isSome then throwError "challenge imported"
  let some i := env.getModuleIdx? `Erdos364Solution | throwError "solution missing"
  let decls := env.header.moduleData[i.toNat]!.constants
  let mut count : Nat := 0
  for c in decls do
    let axs ← Lean.collectAxioms c.name
    for ax in axs do
      unless allowed.contains ax do throwError "{c.name} uses {ax}"
    if let .thmInfo t := c then
      let .ok ty := Lean.Kernel.check env {} t.value | throwError "invalid proof {t.name}"
      unless Lean.Kernel.isDefEqGuarded env {} ty t.type do throwError "type mismatch {t.name}"
      count := count + 1
  for n in roots do
    let some (.thmInfo _) := env.checked.get.find? n | throwError "missing theorem {n}"
    let axs ← Lean.collectAxioms n
    unless axs == allowed do throwError "unexpected axioms for {n} {axs}"
    logInfo m!"{n} axioms={axs}"
  logInfo m!"Checked {decls.size} solution declarations, kernel checked {count} proofs"

run_meta checkSolution

/-- Traverse both types and bodies, including opaque values and recursor rules.
Use a full environment so private declarations are available throughout. -/
public meta def sweep : MetaM Unit := do
  let env ← getEnv
  if (env.getModuleIdx? `Erdos364Challenge).isSome then throwError "challenge imported"
  let mut pending := roots
  let mut seen : NameHashSet := {}
  let mut found : NameSet := {}
  let mut modules : NameSet := {}
  let mut count : Nat := 0
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "missing dependency {n}"
    if let some i := env.getModuleIdxFor? n then
      modules := modules.insert env.header.moduleNames[i.toNat]!
    if let .axiomInfo _ := c then
      unless allowed.contains n do throwError "unexpected axiom {n}"
      found := found.insert n
    if let .thmInfo _ := c then count := count + 1
    pending := pending ++ c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then
      pending := pending ++ v.getUsedConstants
    if let .inductInfo i := c then pending := pending ++ i.ctors.toArray
    if let .recInfo r := c then
      pending := pending ++ r.all.toArray
      for rule in r.rules do pending := pending ++ rule.rhs.getUsedConstants
  let axs := found.toArray.qsort Name.lt
  unless axs == allowed do throwError "unexpected axiom set {axs}"
  let oai := modules.toArray.filter fun n => (`OAI).isPrefixOf n
  logInfo m!"{roots.size} roots, {seen.size} declarations, {count} theorems"
  logInfo m!"{modules.toArray.size} modules, {oai.size} OAI modules, axioms={axs}"

end Erdos364.Audit
