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
# MathDBLibCheck

Checks `MathDBLib` against the rules in `MATHDBLIB.md` that can be read off the compiled
environment. Rules about the source text (instances, unscoped notation, imports, frozen modules)
are checked by `verify.py`.

* `#check_mathdblib` checks every declaration from a `MathDBLib.*` module. Sanity lemmas come
  from `MathDBLibTest.*` modules.
* `#check_mathdblib_here` checks the declarations of the current file instead, with sanity lemmas
  taken from its `MathDBLibTest.*` theorems. The fixtures in `tests/lean/` use it to show that each
  rule rejects what it should.
-/

open Lean Elab Command Meta

namespace MathDBLibCheck

/-- The axioms a library declaration may depend on. -/
def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The module a constant came from, or `none` when it is declared in the current file. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

/-- A declaration a person wrote, as opposed to one Lean generated alongside it. -/
def isWritten (n : Name) (ci : ConstantInfo) : CommandElabM Bool := do
  let env ← getEnv
  if n.isInternal || isAuxRecursor env n || isNoConfusion env n then
    return false
  match ci with
  | .ctorInfo _ | .recInfo _ | .quotInfo _ => return false
  | _ => return (← findDeclarationRanges? n).isSome

/-- The declarations to check, and the theorems that can serve as their sanity lemmas. -/
def gather (here : Bool) : CommandElabM (Array (Name × ConstantInfo) × Array ConstantInfo) := do
  let env ← getEnv
  let inLibrary (n : Name) : Bool :=
    match moduleOf env n with
    | some m => !here && (`MathDBLib).isPrefixOf m
    | none => here && !(`MathDBLibTest).isPrefixOf n
  let inTests (n : Name) : Bool :=
    match moduleOf env n with
    | some m => !here && (`MathDBLibTest).isPrefixOf m
    | none => here && (`MathDBLibTest).isPrefixOf n
  let (candidates, tests) := env.constants.fold
    (fun (acc : Array (Name × ConstantInfo) × Array ConstantInfo) n ci =>
      if inLibrary n then (acc.1.push (n, ci), acc.2)
      else if inTests n && (ci matches .thmInfo _) then (acc.1, acc.2.push ci)
      else acc)
    (#[], #[])
  let decls ← candidates.filterM fun (n, ci) => isWritten n ci
  return (decls, tests)

/-- What is wrong with one declaration, each as a phrase completing "`n` …". -/
def problemsOf (n : Name) (ci : ConstantInfo) (tests : Array ConstantInfo) :
    CommandElabM (Array String) := do
  let env ← getEnv
  let mut out := #[]
  unless (`MathDB).isPrefixOf n do
    out := out.push "is outside the MathDB namespace"
  match ci with
  | .thmInfo _ => out := out.push "is a theorem; theorems belong in MathDBLibTest"
  | .axiomInfo _ => out := out.push "is an axiom"
  | .opaqueInfo _ => out := out.push "is opaque"
  | _ => pure ()
  for a in ← collectAxioms n do
    unless a == n || allowedAxioms.contains a do
      out := out.push s!"depends on the axiom {a}"
  let isInst := isInstanceCore env n
  if isInst then
    out := out.push "is an instance"
  let definition := (ci matches .defnInfo _) || (ci matches .inductInfo _)
  if definition && !isInst && !env.isProjectionFn n then
    if (← findDocString? env n).isNone then
      out := out.push "has no docstring"
    -- A structure's lemmas mention its constructor or projections, not always the type itself.
    let names := match ci with
      | .inductInfo val => #[n] ++ val.ctors.toArray
      | _ => #[n]
    unless tests.any (fun t => t.type.getUsedConstants.any names.contains) do
      out := out.push "has no sanity lemma: no theorem in MathDBLibTest mentions it"
  return out

/-- Check, report every problem as an error, and summarize when checking the library. -/
def run (here : Bool) : CommandElabM Unit := do
  let (decls, tests) ← gather here
  let mut found : Array String := #[]
  for (n, ci) in decls do
    for p in ← problemsOf n ci tests do
      found := found.push s!"{n} {p}"
  for p in found.qsort (· < ·) do
    logError p
  unless here do
    logInfo m!"MathDBLib: {decls.size} declaration(s) checked, {found.size} problem(s)"

/-- Check every declaration from a `MathDBLib.*` module. -/
elab "#check_mathdblib" : command => run false

/-- Check the declarations of the current file, as if it were a `MathDBLib` module. -/
elab "#check_mathdblib_here" : command => run true

end MathDBLibCheck
