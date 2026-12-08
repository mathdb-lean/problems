# Contributing Lean statements

This guide is for adding Lean 4 statements of MathDB problems, whether you write them yourself or
run several agents at once. Each statement is a public benchmark target: a statement that says
something other than the problem is worse than no statement, so fidelity comes before volume.

## 1. Pick problems

- The problem must already be on MathDB. Its folder is named by the MathDB number in its URL:
  `https://mathdb.com/p/368422/…` goes in `problems/368422/`.
- Check it is not already here: `ls problems/<number>` should fail, and `<number>` should not
  appear under `by_mathdb_number` in `benchmark.json`.
- Check [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) too. If
  upstream already states the problem, say so in your PR instead of writing a second version.
- To avoid duplicate work, open a draft PR (or comment on an open one) listing the MathDB numbers
  you are taking before you start.

## 2. Write the folder

Copy the layout of an existing contributed problem, such as
[`problems/348149/`](problems/348149/). A folder for one obligation holds three files.

### `<TaskId>.lean`: the statement

- **Task id.** `A` followed by a CamelCase name for the problem, e.g. `AEuclideanSteinitz`. It must
  be unique across the repository: the module is `FtpEvalBench.<TaskId>` and `register.py` refuses
  an id another problem already uses.
- **Header.** The Apache 2.0 notice, then a module docstring with the problem's name, its MathDB
  number, the reference (paper, section and theorem or conjecture number, with a link), and a
  paragraph naming every modelling choice you made.
- **Shape.** Everything lives in `namespace Problem`, and the obligation is
  `abbrev Target : Prop`. Helper definitions go in the same namespace, above `Target`, each with a
  docstring.
- **Imports.** Only the narrowest Mathlib modules you need, plus `FormalConjecturesUtil`,
  `FormalConjecturesForMathlib` or specific `MathDBLib` modules when needed. Never import
  `MathDBLib` itself. Nothing outside `allowed_imports`.
- **Forbidden.** `sorry`, `axiom`, `opaque`, `local instance`, `set_option` that weakens checking,
  and any global notation or instance.
- **`MathDBLib`.** Define what you need inline, unless the library already has it. Adding to the
  library follows [MATHDBLIB.md](MATHDBLIB.md), in a separate pull request from your statements.

### `<TaskId>/Challenge.lean`: what a solver fills in

Copy [`problems/348149/ARamosMassPartitions/Challenge.lean`](problems/348149/ARamosMassPartitions/Challenge.lean)
and change only the module names:

```lean
import FtpEvalBench.<TaskId>

namespace Submission

theorem solution : Problem.Target := sorry

end Submission
```

### `problem.toml`: what the problem is

Copy [`problems/348149/problem.toml`](problems/348149/problem.toml) and change:

- `problem_id`: `authored:<Name>`, the task id without its leading `A`.
- `mathdb_number`: the folder name, as an integer.
- `prose`: the statement in one or two plain sentences.
- `notes`: the reference, then each modelling choice, then the MathDB URL.
- `[source] file`, and in `[[task]]` the `id`, `file`, `module` and `challenge`.
- `track`: `solved` if the literature has a proof or disproof, otherwise `open`. Cite the result in
  `notes` when it is `solved`.

Leave `target_hash = ""`; `register.py` fills it in. Keep `reviewed_by_a_person = false`.

### Shapes other than `proof`

Most contributions are `shape = "proof"`: one `Target : Prop` that the problem asserts. For an open
yes/no question with no conjectured direction, write a `prove`/`refute` pair instead. That means
two modules, `<TaskId>_prove` and `<TaskId>_refute`, in the same folder, sharing a `pair_id`.
Follow [`problems/10/`](problems/10/) for that layout. Do not add `decide` or `value` tasks without
asking first: they need a frozen answer and a grader change.

## 3. Get the statement right

Reviewers check these, and they are where statements go wrong:

- **Same claim as the source.** Same quantifiers in the same order, same hypotheses, same
  strength. Do not strengthen a conjecture to make it cleaner, and do not weaken it to make it
  easier to state. If the MathDB wording and the paper differ, follow the paper and say so in
  `notes`.
- **Edge cases.** Empty sets, dimension 0 or 1, `n = 0`, zero measures, degenerate witnesses. Decide
  each one on purpose and write the decision in `notes`.
- **Lean arithmetic.** Natural-number subtraction truncates and `/` on `ℕ` and `ℤ` floors. Cast to
  `ℝ` (or rearrange the inequality) when the source means real arithmetic.
- **Asymptotics.** Spell out `O(·)`, "for sufficiently large", and "absolute constant" with explicit
  quantifiers. Check that each constant is chosen before the variables it must not depend on.
- **No vacuity.** Hypotheses must be satisfiable and the definitions must not make `Target`
  trivially true or false. A one-line sanity check (for example, that the defining set is
  nonempty in a small case) belongs in your PR description, not in the module.
- **Track.** `track` describes the literature, not MathDB's current label. If they disagree, say so
  in the PR so a maintainer can fix MathDB.

## 4. Record and check

You need Python 3.11+ and, for compiling, [elan](https://github.com/leanprover/elan).

```sh
lake exe cache get                # once: Mathlib's compiled files
lake build MathDBLib FormalConjecturesUtil FormalConjecturesForMathlib
python register.py 368422 414286 --change "Add statements for Steinitz and plank problems"
python check.py --changed --mathdb
```

`register.py` writes every hash, count and mapping in `benchmark.json`, the `target_hash` lines in
your `problem.toml` files, and the totals in `README.md`. Never edit those by hand. Rerun it after
any change to a module.

`check.py` checks every folder that differs from `origin/main`; you can also name folders:
`python check.py 368422 -j 4`. It runs `verify.py` on them, then checks that:

- each `Challenge.lean` is the interface for its shape, and nothing more;
- each module compiles with CI's flags;
- `Problem.Target` has the type its shape needs;
- nothing in the module is an `axiom`, `opaque`, or depends on `sorry` or `native_decide`.
  A `sorry` is only a warning to the compiler, so CI would not catch it.

`--mathdb` warns when a `track` disagrees with the problem's status on mathdb.com. Explain each
warning in the PR. None of this runs in CI, so run it before opening the PR.

A module should compile in seconds. If it takes minutes, the problem is the setup, not the
statement. Check four things:

- `lake exe cache get` ran;
- the `lake build` line above has nothing left to build;
- `.lake` is on a local disk, not a network filesystem;
- the machine is not short of memory (lower `-j`).

Faster external checkers are fine while you iterate if they use the pinned Lean, Mathlib and
formal-conjectures. `check.py` and CI decide.

## 5. Open the pull request

- One PR per batch, up to about 30 problems, with one commit. Use an imperative subject, e.g. "Add
  Lean statements for 12 plank problems".
- The description lists each MathDB number, its task id, the reference, its `track`, and anything
  a reviewer should look at first: modelling choices, places where you departed from the MathDB
  wording, and status mismatches with MathDB.
- CI runs `verify.py` and compiles every module. Runs from forks wait for a maintainer to approve
  them.

**After the PR is open and CI is green, ping Warren and Alex on Discord with the PR link** and ask
them to review and merge it. PRs are not merged without that review.

## Running agents in parallel

- **Partition by MathDB number.** Give each agent a disjoint list of numbers and its own branch or
  worktree. Two agents must never write the same folder.
- **Brief each agent with this file.** Sections 2–4 are the whole task. Each agent should finish
  with `register.py` run and `python check.py <its numbers>` passing.
- **Have a second agent review each statement** against the source before the PR. It should
  compare the statement to the paper, not to the first agent's summary.
- **Conflicts are expected** in `benchmark.json` and `README.md`, because every batch changes them.
  Never merge them by hand. Rebase onto the new `main`, take main's copies and rerun the script for
  your own folders:

  ```sh
  git fetch origin
  git rebase origin/main            # stops on benchmark.json / README.md
  git checkout origin/main -- benchmark.json README.md
  python register.py <your numbers> --change "<your change line>"
  python check.py <your numbers> --no-lean
  git add benchmark.json README.md problems && git rebase --continue
  ```

- **Agents cannot ping Discord.** The person running them does the final step in section 5.
