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
"""Record new or edited problem folders in benchmark.json, so verify.py passes.

You write the Lean module, its challenge and problem.toml; this does the
bookkeeping that is otherwise six hand edits to benchmark.json:

* each task's entry under `problems`, `report.tasks` and `under_review`;
* the problem's MathDB mapping and the reverse map;
* every count, an `amends` entry, and the manifest hash;
* each task's `target_hash`, written back into problem.toml;
* the totals in README.md.

    python register.py 348149 367269 --change "Add statements for two plank problems"

Run it again after any edit to a module. It only touches the folders you name,
so after a rebase conflict in benchmark.json or README.md, take main's copies
and run it again for your own folders (see CONTRIBUTING.md).
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import re
import sys
import tomllib
import uuid
from pathlib import Path

import library

ROOT = Path(__file__).resolve().parent
PROBLEMS = ROOT / "problems"
MANIFEST = ROOT / "benchmark.json"
README = ROOT / "README.md"
# Task ids for contributed statements are derived, not random, so that running
# this twice, or on two machines, names the task the same way.
TASK_NAMESPACE = uuid.UUID("6f1c2a8e-3d4b-5e6f-8a9b-0c1d2e3f4a5b")
TASK_FIELDS = ("part", "pair_id", "statement_id", "holes", "gold_arguments")


def digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def manifest_hash(manifest: dict) -> str:
    """The fingerprint verify.py checks, computed the same way."""
    copy = json.loads(json.dumps(manifest))
    for home in ("distribution", "release"):
        copy["report"].get(home, {}).pop("manifest_hash", None)
    text = json.dumps(copy, sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def write_hashes(side: Path, hashes: list[str], library_hashes: list[str | None]) -> None:
    """Put each task's hashes under its `[task.evidence]`, in the order the tasks appear.

    `target_hash` is rewritten in place. `library_hash` goes on the line after it, and only
    for a task that imports MathDBLib.
    """
    lines = side.read_text(encoding="utf-8").splitlines(keepends=True)
    slots = [i for i, line in enumerate(lines) if re.match(r"\s*target_hash\s*=", line)]
    if len(slots) != len(hashes):
        raise SystemExit("%s: %d target_hash lines for %d tasks; give every [task.evidence] one"
                         % (side, len(slots), len(hashes)))
    for i, value, lib in reversed(list(zip(slots, hashes, library_hashes))):
        indent = re.match(r"\s*", lines[i]).group(0)
        lines[i] = '%starget_hash = "%s"\n' % (indent, value)
        if i + 1 < len(lines) and re.match(r"\s*library_hash\s*=", lines[i + 1]):
            del lines[i + 1]
        if lib:
            lines.insert(i + 1, '%slibrary_hash = "%s"\n' % (indent, lib))
    side.write_text("".join(lines), encoding="utf-8", newline="\n")


def register(manifest: dict, folder: Path) -> list[str]:
    """Record one folder. Returns the task ids it holds."""
    side = folder / "problem.toml"
    if not side.is_file():
        raise SystemExit("%s: no problem.toml" % folder)
    held = tomllib.loads(side.read_text(encoding="utf-8"))
    number = held.get("mathdb_number")
    if type(number) is not int or folder.name != str(number):
        raise SystemExit("%s: the folder must be named by mathdb_number, got %r" % (folder, number))
    question = held.get("problem_id")
    if not question:
        raise SystemExit("%s: problem.toml needs a problem_id" % folder)
    entries = held.get("task") or []
    if not entries:
        raise SystemExit("%s: problem.toml lists no [[task]]" % folder)

    released = manifest["problems"]
    under_review = manifest.setdefault("under_review", [])
    recorded = manifest["report"]["tasks"]
    frozen = manifest.get("mathdblib", {}).get("modules", {})
    hashes, library_hashes, ids = [], [], []
    for entry in entries:
        task_id = entry["id"]
        module = folder / entry.get("file", "%s.lean" % task_id)
        if not module.is_file():
            raise SystemExit("%s: %s names %s, which is not here" % (folder, task_id, module.name))
        target = digest(module.read_text(encoding="utf-8"))
        hashes.append(target)
        ids.append(task_id)

        # Freeze every library module the statement uses; refuse to move one already frozen.
        used = library.closure(module)
        for lib_module in used:
            if not library.module_path(lib_module).is_file():
                raise SystemExit("%s: %s imports %s, which does not exist"
                                 % (folder, task_id, lib_module))
            now = library.module_digest(lib_module)
            if frozen.get(lib_module, now) != now:
                raise SystemExit("%s is frozen at %s but now hashes to %s; restore it and add a "
                                 "corrected definition under a new name (see MATHDBLIB.md)"
                                 % (lib_module, frozen[lib_module], now))
            frozen[lib_module] = now
        library_hashes.append(library.library_hash(used))

        old = released.get(task_id, {})
        if old and old.get("question_id") != question:
            raise SystemExit("%s: task id %s is already taken by %s; pick another"
                             % (folder, task_id, old.get("question_id")))
        task = {
            "module": entry.get("module", "FtpEvalBench.%s" % task_id),
            "display_label": task_id,
            "task_id": old.get("task_id") or str(uuid.uuid5(TASK_NAMESPACE, "%s/%s" % (question, task_id))),
            "question_id": question,
            "target_hash": target,
            "shape": entry["shape"],
            "track": entry["track"],
            "part": entry.get("part"),
            "pair_id": entry.get("pair_id"),
            "source": old.get("source", "mathdb-lean"),
            "source_revision": old.get("source_revision", ""),
            "source_locator": old.get("source_locator",
                                      "problems/%s/%s#Problem.%s" % (number, module.name,
                                                                     entry.get("declaration", "Target"))),
            "challenge": entry.get("challenge", "%s/Challenge.lean" % task_id),
            "mathdb_number": number,
        }
        for key in TASK_FIELDS:
            if key in entry and key not in ("part", "pair_id"):
                task[key] = entry[key]
        task = {**old, **task}
        task.pop("library_hash", None)
        if library_hashes[-1]:
            task["library_hash"] = library_hashes[-1]
        released[task_id] = task
        recorded[task_id] = {**recorded.get(task_id, {}), "target_hash": target}
        if not entry.get("evidence", {}).get("reviewed_by_a_person") and task_id not in under_review:
            under_review.append(task_id)

    mathdb = manifest["mathdb"]
    mapping = mathdb["problems"].get(question, {})
    for stale, ref in list(mathdb["by_mathdb_number"].items()):
        if ref == question and stale != str(number):
            del mathdb["by_mathdb_number"][stale]
    mathdb["problems"][question] = {
        **mapping,
        "state": "resolved",
        "mathdb_number": number,
        "mathdb_url": mapping.get("mathdb_url") or "https://mathdb.com/p/%d" % number,
        "resolved_via": mapping.get("resolved_via") or "Contributed with its MathDB number.",
    }
    mathdb["by_mathdb_number"][str(number)] = question

    collection = held.get("collection")
    if collection and collection not in manifest["collections"]:
        manifest["collections"] = sorted(manifest["collections"] + [collection])

    if frozen:
        manifest.setdefault("mathdblib", {
            "note": "MathDBLib modules a published statement imports, frozen at these digests. "
                    "See MATHDBLIB.md.",
        })["modules"] = dict(sorted(frozen.items()))
    write_hashes(side, hashes, library_hashes)
    return ids


def recount(manifest: dict) -> None:
    released = manifest["problems"]
    mathdb = manifest["mathdb"]
    states = mathdb["counts"]
    for state in ("resolved", "dev_only", "absent_from_mathdb", "unresolved", "not_an_erdos_problem"):
        if state in states or any(e.get("state") == state for e in mathdb["problems"].values()):
            states[state] = sum(e.get("state") == state for e in mathdb["problems"].values())
    states["problems"] = len(mathdb["problems"])
    counts = manifest["report"]["distribution"]["counts"]
    counts["collections"] = len(manifest["collections"])
    counts["tasks"] = len(released)
    counts["questions"] = len({t["question_id"] for t in released.values()})
    counts["under_review"] = len(manifest["under_review"])


def update_readme(manifest: dict) -> None:
    released = manifest["problems"].values()
    shapes = {s: sum(t["shape"] == s for t in released) for s in ("proof", "prove", "decide", "value")}
    folders = sum(1 for p in PROBLEMS.iterdir() if p.is_dir() and not p.name.startswith("."))
    text = README.read_text(encoding="utf-8")
    text = re.sub(r"\d+ obligations in \d+ problems",
                  "%d obligations in %d problems" % (len(manifest["problems"]), folders), text)
    for shape, label, n in (("proof", "`proof`", shapes["proof"]),
                            ("prove", "`prove` / `refute`", shapes["prove"]),
                            ("decide", "`decide`", shapes["decide"]),
                            ("value", "`value`", shapes["value"])):
        suffix = " pairs" if shape == "prove" else ""
        text = re.sub(r"^(\| %s \|.*\| )\d+(?: pairs)? \|$" % re.escape(label),
                      lambda m: "%s%d%s |" % (m.group(1), n, suffix), text, flags=re.M)
    README.write_text(text, encoding="utf-8", newline="\n")


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("numbers", nargs="+", help="MathDB numbers of the folders to record")
    parser.add_argument("--change", required=True, help="one line for the amends log")
    args = parser.parse_args(argv)

    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    before = manifest_hash(manifest)
    for number in args.numbers:
        register(manifest, PROBLEMS / number)
    recount(manifest)
    if manifest_hash(manifest) == before:
        print("benchmark.json already records these folders; nothing to change")
    else:
        distribution = manifest["report"]["distribution"]
        distribution["amends"].append({
            "manifest_hash": distribution.get("manifest_hash"),
            "amended_at": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "change": args.change,
        })
        distribution["manifest_hash"] = manifest_hash(manifest)
        MANIFEST.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n",
                            encoding="utf-8", newline="\n")
        print("recorded %d folder(s); manifest_hash %s" % (len(args.numbers), distribution["manifest_hash"]))
    update_readme(manifest)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
