#!/usr/bin/env python3
# Copyright 2026 The mathdb-lean Authors.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#     https://www.apache.org/licenses/LICENSE-2.0
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Check problem folders before opening a pull request.

    python check.py --changed            # every folder that differs from origin/main
    python check.py 348149 360607 -j 4   # these folders, four Lean processes at once
    python check.py --changed --mathdb   # also compare each track with MathDB's status
    python check.py --self-test          # show the Lean checker rejects what it should

For each folder it runs, in order:

1. `verify.py` for those folders: the bookkeeping CI checks.
2. The interface: each `Challenge.lean` is exactly the statement's module with `sorry` holes in
   the layout its shape requires, and the module's header agrees with `problem.toml`.
3. Lean: each module compiles with the flags CI uses, and `#check_statement`
   (`StatementCheck.lean`) checks that `Problem.Target` has the type its shape requires and
   that nothing the module declares is an axiom, opaque, or depends on `sorry` or any axiom
   beyond `propext`, `Classical.choice` and `Quot.sound`.
4. With `--mathdb`, a warning for each task whose `track` disagrees with the problem's status on
   mathdb.com. A warning does not fail the run: `track` follows the literature, and MathDB can be
   the one that is wrong (say so in the pull request).

Nothing here runs in CI. The Lean step needs the project built once:

    lake exe cache get
    lake build MathDBLib FormalConjecturesUtil FormalConjecturesForMathlib

Exit status is 0 only if steps 1-3 passed. Needs Python 3.11+.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
import urllib.error
import urllib.request
from pathlib import Path

import library
import verify

ROOT = Path(__file__).resolve().parent
PROBLEMS = ROOT / "problems"
FLAGS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
# A module that takes longer than this is almost never slow on its own account.
SLOW_SECONDS = 60
# MathDB statuses that mean the literature settles the problem, so `track = "solved"`.
SETTLED = {"solved", "refuted", "independent"}
STATUS_URL = "https://mathdb.com/api/posts/%s"


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True,
                          text=True).stdout


def changed_folders(base: str) -> list[str]:
    """Problem folders with a committed, uncommitted or untracked change since `base`."""
    fork = git("merge-base", base, "HEAD").strip()
    paths = git("diff", "--name-only", fork).splitlines()
    paths += git("ls-files", "--others", "--exclude-standard").splitlines()
    names = {p.split("/")[1] for p in paths if p.startswith("problems/") and p.count("/") >= 2}
    return sorted((n for n in names if (PROBLEMS / n).is_dir()),
                  key=lambda n: (not n.isdigit(), int(n) if n.isdigit() else 0, n))


def header(text: str, key: str) -> str | None:
    """A `- key: value` line from the module's header docstring, if it has one."""
    m = re.search(r"^- %s: (.+)$" % re.escape(key), text, re.M)
    return m.group(1).strip() if m else None


def check_interface(folder: Path, entry: dict) -> list[str]:
    """The challenge file and module header for one task, each problem as a phrase."""
    out = []
    task_id, shape = entry.get("id", "?"), entry.get("shape")
    if entry.get("module") != "FtpEvalBench." + task_id:
        out.append("module is %r; it must be FtpEvalBench.%s" % (entry.get("module"), task_id))
    module = folder / entry.get("file", task_id + ".lean")
    text = module.read_text(encoding="utf-8") if module.is_file() else ""
    for key, value in (("track", entry.get("track")), ("answer_shape", shape)):
        held = header(text, key)
        if held is not None and held != value:
            out.append("the module header says %s: %s, problem.toml says %r" % (key, held, value))

    if not entry.get("challenge"):
        return out + ["problem.toml names no challenge file"]
    challenge = folder / entry["challenge"]
    if challenge.as_posix() != (folder / task_id / "Challenge.lean").as_posix():
        out.append("the challenge must be %s/Challenge.lean" % task_id)
    if not challenge.is_file():
        return out + ["%s is missing" % entry["challenge"]]

    expected = ["import " + str(entry.get("module")), "namespace Submission"]
    if shape in ("proof", "prove", "refute"):
        expected.append("theorem solution : Problem.Target := sorry")
    elif shape in ("decide", "value"):
        answer = "Prop" if shape == "decide" else header(text, "answer_type")
        expected.append("def answer : %s := sorry" % (answer or "<type>"))
        expected.append("theorem solution : Problem.Target answer := sorry")
    else:
        return out + ["unknown shape %r" % shape]
    expected.append("end Submission")

    got = [line.strip() for line in library.lean_code(challenge.read_text(encoding="utf-8"))
           .splitlines() if line.strip()]
    for i, want in enumerate(expected):
        have = got[i] if i < len(got) else "(end of file)"
        if want.endswith("<type> := sorry") and re.fullmatch(r"def answer : .+ := sorry", have):
            continue  # a value task whose header records no answer_type
        if have != want:
            return out + ["%s line %d is %r; a %s challenge needs %r"
                          % (entry["challenge"], i + 1, have, shape, want)]
    if len(got) > len(expected):
        out.append("%s has more than the interface: %r" % (entry["challenge"], got[len(expected)]))
    return out


def run_lean(path: str) -> tuple[int, str, float]:
    start = time.monotonic()
    done = subprocess.run(["lake", "env", "lean", *FLAGS, path], cwd=ROOT,
                          capture_output=True, text=True, encoding="utf-8", errors="replace")
    return done.returncode, (done.stdout + done.stderr).strip(), time.monotonic() - start


def check_lean(folder: Path, entry: dict, scratch: Path) -> tuple[list[str], str, float]:
    """Compile a copy of the module with `#check_statement` appended; problems and output."""
    module = folder / entry.get("file", entry.get("id", "?") + ".lean")
    if not module.is_file():
        return ["%s is missing" % module.name], "", 0.0
    text = module.read_text(encoding="utf-8")
    copy = scratch / module.name
    # The import goes first, so every line of the module moves down by exactly one.
    copy.write_text("import StatementCheck\n%s\n#check_statement %s\n"
                    % (text, entry.get("shape")), encoding="utf-8", newline="\n")
    rel = copy.relative_to(ROOT).as_posix()
    code, output, seconds = run_lean(rel)
    shown = module.relative_to(ROOT).as_posix()
    last = text.count("\n") + 1

    def place(m: re.Match) -> str:
        line = int(m.group(1)) - 1
        return "%s:%d:" % (shown, line) if line <= last else "%s:check:" % shown

    output = re.sub(re.escape(rel) + r":(\d+):", place, output)
    problems = [line.split(": error: ", 1)[1] for line in output.splitlines()
                if ": error: " in line]
    if code and not problems:
        problems = ["does not compile"]
    return problems, output, seconds


def mathdb_status(number: str) -> str | None:
    request = urllib.request.Request(STATUS_URL % number,
                                     headers={"User-Agent": "mathdb-lean-check"})
    with urllib.request.urlopen(request, timeout=20) as response:
        return json.load(response).get("status")


def track_warning(tracks: list[str], status: str | None) -> str | None:
    """Why a folder's tracks and MathDB's status disagree, or None when they agree.

    MathDB has one status for the whole problem, so a folder whose parts are partly solved
    agrees with any status short of settled.
    """
    if status is None:
        return "MathDB reports no status"
    solved = {t == "solved" for t in tracks}
    if status in SETTLED and False in solved:
        return "MathDB says %r but a task's track is open" % status
    if status not in SETTLED and solved == {True}:
        return "every track is solved but MathDB says %r" % status
    return None


def self_test() -> int:
    """Each fixture in tests/statement must pass and each control must fail."""
    if not build():
        return 1
    failed = 0
    for path in sorted((ROOT / "tests" / "statement").glob("*.lean")):
        code, output, _ = run_lean(path.relative_to(ROOT).as_posix())
        print(("ok    " if code == 0 else "FAIL  ") + path.name)
        if code:
            print(output)
            failed += 1
    for path in sorted((ROOT / "tests" / "statement" / "control").glob("*.lean")):
        code, _, _ = run_lean(path.relative_to(ROOT).as_posix())
        print(("ok    %s (failed as it must)" if code else "FAIL  %s compiled") % path.name)
        failed += code == 0
    print("\n%d fixture problem(s)" % failed)
    return 1 if failed else 0


def build() -> bool:
    if shutil.which("lake") is None:
        print("lake is not on PATH; install elan (https://github.com/leanprover/elan)")
        return False
    done = subprocess.run(["lake", "build", "StatementCheck"], cwd=ROOT,
                          capture_output=True, text=True, encoding="utf-8", errors="replace")
    if done.returncode:
        print("lake build StatementCheck failed:\n" + done.stdout + done.stderr)
    return done.returncode == 0


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("folders", nargs="*", help="MathDB numbers (folder names)")
    parser.add_argument("--changed", action="store_true",
                        help="check every folder that differs from --base")
    parser.add_argument("--base", default="origin/main", help="default: origin/main")
    parser.add_argument("-j", "--jobs", type=int, default=max(1, min(4, (os.cpu_count() or 2) // 2)),
                        help="Lean processes at once; each needs a few GB of memory")
    parser.add_argument("--no-lean", action="store_true", help="skip compiling (step 3)")
    parser.add_argument("--mathdb", action="store_true", help="compare tracks with mathdb.com")
    parser.add_argument("--self-test", action="store_true",
                        help="run the Lean checker's fixtures in tests/statement")
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()

    folders = list(args.folders)
    if args.changed:
        folders += [f for f in changed_folders(args.base) if f not in folders]
    if not folders:
        print("No folders to check. Name them, or pass --changed." if not args.changed
              else "No problem folder differs from %s." % args.base)
        return 0 if args.changed else 2
    missing = [f for f in folders if not (PROBLEMS / f).is_dir()]
    if missing:
        print("No such folder: problems/%s" % ", problems/".join(missing))
        return 2

    print("== 1. verify.py %s" % " ".join(folders))
    failed = verify.main(folders) != 0

    tasks: list[tuple[Path, dict]] = []
    for name in folders:
        side = PROBLEMS / name / "problem.toml"
        try:
            held = tomllib.loads(side.read_text(encoding="utf-8"))
        except (OSError, tomllib.TOMLDecodeError):
            continue  # verify.py has reported it
        tasks += [(PROBLEMS / name, entry) for entry in held.get("task") or []]

    print("\n== 2. Interface: %d task(s)" % len(tasks))
    bad = 0
    for folder, entry in tasks:
        for problem in check_interface(folder, entry):
            print("  %s: %s %s" % (folder.name, entry.get("id"), problem))
            bad += 1
    print("%d problem(s)" % bad)
    failed |= bad > 0

    if not args.no_lean:
        print("\n== 3. Lean: %d module(s), %d at a time" % (len(tasks), args.jobs))
        if not build():
            return 1
        (ROOT / ".lake").mkdir(exist_ok=True)
        timings = []
        bad = 0
        with tempfile.TemporaryDirectory(prefix="check-", dir=ROOT / ".lake") as tmp:
            # One directory per task: two tasks in different folders may share a file name.
            dirs = []
            for i in range(len(tasks)):
                d = Path(tmp) / str(i)
                d.mkdir()
                dirs.append(d)
            with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
                results = pool.map(lambda t: check_lean(t[0][0], t[0][1], t[1]), zip(tasks, dirs))
                for (folder, entry), (problems, output, seconds) in zip(tasks, results):
                    timings.append((seconds, entry.get("id")))
                    status = "ok  " if not problems else "FAIL"
                    print("  %s %s/%s  %.0fs" % (status, folder.name, entry.get("id"), seconds))
                    if problems:
                        bad += 1
                        lines = output.splitlines() or problems
                        print("\n".join("       " + line for line in lines[:40]))
        print("%d module(s) failed" % bad)
        failed |= bad > 0
        slowest = max(timings, default=(0, None))
        if slowest[0] > SLOW_SECONDS:
            print("\n%s took %.0fs. A statement module usually takes seconds; when it takes "
                  "minutes, Lean is rebuilding or rereading its dependencies. Check that "
                  "`lake exe cache get` ran, that `lake build MathDBLib FormalConjecturesUtil "
                  "FormalConjecturesForMathlib` prints nothing new, that .lake is on a local disk "
                  "rather than a network filesystem, and that the machine is not out of memory "
                  "(lower -j)." % (slowest[1], slowest[0]))

    if args.mathdb:
        print("\n== 4. Track against MathDB")
        warned = 0
        for name in folders:
            try:
                status = mathdb_status(name)
            except (urllib.error.URLError, TimeoutError, ValueError) as error:
                print("  %s: could not ask MathDB (%s)" % (name, error))
                warned += 1
                continue
            warning = track_warning([e.get("track") for f, e in tasks if f.name == name], status)
            if warning:
                print("  warning %s: %s" % (name, warning))
                warned += 1
        print("%d warning(s); say in the pull request which side is right" % warned)

    print("\n%s" % ("FAILED" if failed else "All checks passed."))
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
