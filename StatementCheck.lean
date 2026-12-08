/-
Copyright 2026 The mathdb-lean Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Lean

/-!
# StatementCheck

`#check_statement <shape>` checks the statement module it is appended to. `check.py` appends it
to a copy of each module it checks; nobody writes it into a module by hand.

* `Problem.Target` exists and has the type its `shape` requires: `Prop` for `proof`, `prove` and
  `refute`; `Prop → Prop` for `decide`; `τ → Prop` with `τ` not `Prop` for `value`.
* Every declaration the file writes, and so everything `Target` and the context lemmas rest on,
  depends only on `propext`, `Classical.choice` and `Quot.sound`. A definition or lemma left as
  `sorry`, or proved with `native_decide`, fails: `sorry` is only a warning to the compiler, and a
  solver may cite any lemma in the module.
* The file declares no `axiom` and no `opaque` constant.
-/

open Lean Elab Command Meta

namespace StatementCheck

/-- The axioms a statement module may depend on. -/
def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- A declaration of the current file that a person wrote, rather than one Lean generated. -/
def isWritten (n : Name) (ci : ConstantInfo) : CommandElabM Bool := do
  let env ← getEnv
  if (env.getModuleIdxFor? n).isSome || n.isInternal || isAuxRecursor env n
      || isNoConfusion env n then
    return false
  match ci with
  | .ctorInfo _ | .recInfo _ | .quotInfo _ => return false
  | _ => return (← findDeclarationRanges? n).isSome

/-- What is wrong with the type of `Problem.Target` for a task of this shape, if anything. -/
def shapeProblem (shape : Name) (ty : Expr) : MetaM (Option String) := do
  let prop := mkSort levelZero
  let ty ← whnfR ty
  match shape with
  | `proof | `prove | `refute =>
    if ← isDefEq ty prop then return none
    return some s!"has type {← ppExpr ty}; a {shape} task needs Target : Prop"
  | `decide | `value =>
    let .forallE _ dom body _ := ty
      | return some s!"has type {← ppExpr ty}; a {shape} task needs Target to take the answer"
    if body.hasLooseBVars || !(← isDefEq body prop) then
      return some s!"has type {← ppExpr ty}; a {shape} task needs Target (answer : τ) : Prop"
    let isProp ← isDefEq dom prop
    if shape == `decide && !isProp then
      return some s!"takes {← ppExpr dom}; a decide task needs Target (verdict : Prop) : Prop"
    if shape == `value && isProp then
      return some "takes a Prop; a value task's answer is an object, so use shape decide"
    return none
  | _ => return some s!"cannot be checked: unknown shape {shape}"

/-- Check the current file as a statement module of the given shape; report each problem. -/
def run (shape : Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut found : Array String := #[]
  match env.find? `Problem.Target with
  | none => found := found.push "Problem.Target is missing"
  | some ci =>
    if let some p ← liftTermElabM (shapeProblem shape ci.type) then
      found := found.push s!"Problem.Target {p}"
  let candidates := env.constants.map₂.foldl (fun acc n ci => acc.push (n, ci)) #[]
  for (n, ci) in candidates do
    if !(← isWritten n ci) then continue
    match ci with
    | .axiomInfo _ => found := found.push s!"{n} is an axiom"
    | .opaqueInfo _ => found := found.push s!"{n} is opaque"
    | _ => pure ()
    for a in (← collectAxioms n) do
      if a == ``sorryAx then
        found := found.push s!"{n} depends on sorry"
      else if !(a == n || allowedAxioms.contains a) then
        found := found.push s!"{n} depends on the axiom {a}"
  for p in found.qsort (· < ·) do
    logError p

/-- Check the current file as a statement module whose task has this `shape`. -/
elab "#check_statement " shape:ident : command => run shape.getId

end StatementCheck
