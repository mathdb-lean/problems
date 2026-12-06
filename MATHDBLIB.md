# MathDBLib rules

`MathDBLib` holds definitions that MathDB's statements need and that neither Mathlib nor
formal-conjectures provides. A statement's meaning depends on every definition it imports, so the
library has stricter rules than the statements. These rules follow
[issue 13](https://github.com/mathdb-lean/problems/issues/13).

Each rule names what enforces it. **CI** means a pull request that breaks it fails. **Review** means
a maintainer checks it.

## Layout

- **One module per concept**, at `MathDBLib/<Area>/<Concept>.lean`, e.g.
  `MathDBLib/Geometry/SteinitzConstant.lean`. *Review.*
- **Every module is imported from `MathDBLib.lean`**, so it is built and checked. *CI: `verify.py`.*
- **Every declaration is in the `MathDB` namespace.** *CI: `CheckMathDBLib`.*
- **Sanity lemmas go in `MathDBLibTest/<Area>/<Concept>.lean`**, mirroring the module, in the
  `MathDBLibTest` namespace, and are imported from `MathDBLibTest.lean`. *CI: `verify.py`.*
- **A statement imports the library modules it uses, never `MathDBLib` itself.** *CI: `verify.py`.*

## What may go in

- **A definition that is standard in the literature**, with a docstring that states it in words and
  cites a source. *CI checks that a docstring exists; review checks what it says.*
- **Not already in Mathlib or formal-conjectures** at the pinned revisions. Anything upstream would
  accept should also be proposed upstream. *Review.*
- **Definitions only.** No theorems or lemmas: a lemma a statement depends on can quietly do the
  work of the proof. *CI: `CheckMathDBLib`.*
- **No `sorry`, `axiom` or `opaque`**, and nothing that depends on an axiom beyond `propext`,
  `Classical.choice` and `Quot.sound`. *CI: `CheckMathDBLib`.*
- **No instances, global or scoped.** All statements build in one project, so an instance can
  change how other statements elaborate: coercions, which order is used, which typeclass is
  found. *CI: `verify.py` (any `instance` in the source) and `CheckMathDBLib`.*
- **Syntax is `scoped`.** `notation`, `infix`, `macro`, `syntax` and the like must be `scoped`
  (or `local`), so importing a module never changes how another file parses. *CI: `verify.py`.*
- **Imports only from** `Mathlib`, `FormalConjecturesForMathlib`, `FormalConjecturesUtil`, other
  `MathDBLib` modules and Lean's own libraries. *CI: `verify.py`.*
- **Every definition has a sanity lemma** in `MathDBLibTest` that mentions it (for a structure:
  it, its constructor or a projection). At least one shows the definition is not empty or trivial.
  Where possible, another matches a known value or a Mathlib special case. *CI checks that a
  lemma exists; review checks that it shows something.*

## Frozen definitions

- **Once a published statement imports a module, the module is frozen.** `register.py` records its
  digest in `benchmark.json` under `mathdblib.modules`. `verify.py` fails if the file changes, and
  `register.py` refuses to record a changed digest. *CI: `verify.py`.*
- **Each statement records a `library_hash`** over every library module it imports, directly or
  through other modules. The definitions a statement means are thus fixed by its own record, not
  just by the module list. *CI: `verify.py`.*
- **A correction is a new definition under a new name**, e.g. `steinitzConstant₂` in a new module.
  New statements use it; statements that used the old one get new revisions. The old module stays
  as it is. *CI enforces the freeze; review checks the naming.*
- **Adding a module never touches a frozen one.** Put a new definition in a new module, even when it
  belongs beside a frozen one.
- **A Mathlib or formal-conjectures upgrade leaves frozen modules unchanged.** They must still
  compile as they are. If upstream later adds the same concept, keep ours and add a lemma to
  `MathDBLibTest` proving the two agree. *CI compiles the library on every pull request.*
- **Statements published before the library existed stay as they are.** New statements use the
  library.

## Grading

- **The grader supplies `MathDBLib` itself**, at the revision the statement was published against,
  and never takes a `MathDBLib/…` module from a submitted repository. This is enforced in MathDB's
  grader, not here.
- **Library releases are tagged and batched**, since each one means rebuilding the grading
  environment.

## Checking locally

```sh
python verify.py                                  # source rules and frozen modules
python -m unittest discover -s tests              # those rules' own tests
lake build MathDBLib MathDBLibTest MathDBLibCheck
lake env lean scripts/CheckMathDBLib.lean         # rules read from the compiled library
for f in tests/lean/*.lean; do lake env lean "$f"; done   # the checker's own fixtures
```

`scripts/CheckMathDBLib.lean` prints one error per broken rule and a summary line. Each file in
`tests/lean/` breaks one rule on purpose and uses `#guard_msgs` to expect exactly the matching
error, so CI fails if a rule ever stops catching what it should.
