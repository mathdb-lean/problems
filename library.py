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
"""The MathDBLib rules that can be read from source text, shared by verify.py and register.py.

The rest of MATHDBLIB.md (no sorry or extra axioms, no theorems, the namespace, docstrings,
sanity lemmas) is read from the compiled library by scripts/CheckMathDBLib.lean.
"""
from __future__ import annotations

import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LIBRARY = "MathDBLib"
TESTS = "MathDBLibTest"
# The roots a library module may import from: each problem's allowed_imports.
ALLOWED_ROOTS = {"Init", "Std", "Batteries", "Aesop", "Qq", "Plausible", "Mathlib",
                 "FormalConjecturesForMathlib", "FormalConjecturesUtil", LIBRARY}
IMPORT = re.compile(r"^import\s+(\S+)", re.M)
INSTANCE = re.compile(r"\binstance\b")
# Commands that add syntax. In the library they must be `scoped` (or `local`), so importing a
# module never changes how another statement parses.
SYNTAX = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?((?:(?:private|protected|noncomputable|local|scoped)\s+)*)"
    r"(notation\d*|infixl|infixr|infix|prefix|postfix|macro_rules|macro|syntax|elab_rules|elab|"
    r"declare_syntax_cat)\b",
    re.M,
)


def digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def lean_code(text: str) -> str:
    """Lean source with comments and docstrings blanked out, line breaks kept."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def imports(path: Path) -> list[str]:
    return IMPORT.findall(lean_code(path.read_text(encoding="utf-8")))


def module_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def module_digest(module: str) -> str:
    return digest(module_path(module).read_text(encoding="utf-8"))


def closure(path: Path) -> list[str]:
    """Every `MathDBLib.*` module a file imports, directly or through other library modules."""
    seen: set[str] = set()
    todo = [m for m in imports(path) if m.startswith(LIBRARY + ".")]
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module_path(module).is_file():
            todo += [m for m in imports(module_path(module)) if m.startswith(LIBRARY + ".")]
    return sorted(seen)


def library_hash(modules: list[str]) -> str | None:
    """One hash over the library modules a statement depends on, or None if it uses none."""
    present = [m for m in modules if module_path(m).is_file()]
    if not present:
        return None
    return digest("".join("%s %s\n" % (m, module_digest(m)) for m in present))


def check_sources(frozen: dict[str, str]) -> list[str]:
    """Faults in the library's source text and in its frozen modules."""
    faults = []
    for lib in (LIBRARY, TESTS):
        root = ROOT / ("%s.lean" % lib)
        listed = set(imports(root)) if root.is_file() else set()
        for path in sorted((ROOT / lib).rglob("*.lean")):
            module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
            if module not in listed:
                faults.append("%s: not imported from %s.lean, so it is never built or checked"
                              % (module, lib))

    for path in [ROOT / ("%s.lean" % LIBRARY)] + sorted((ROOT / LIBRARY).rglob("*.lean")):
        if not path.is_file():
            continue
        where = path.relative_to(ROOT).as_posix()
        code = lean_code(path.read_text(encoding="utf-8"))
        for match in INSTANCE.finditer(code):
            faults.append("%s:%d: instances are not allowed in MathDBLib"
                          % (where, code.count("\n", 0, match.start()) + 1))
        for match in SYNTAX.finditer(code):
            if not re.search(r"\b(?:scoped|local)\b", match.group(1)):
                faults.append("%s:%d: `%s` must be scoped in MathDBLib"
                              % (where, code.count("\n", 0, match.start()) + 1, match.group(2)))
        for module in IMPORT.findall(code):
            if module.split(".")[0] not in ALLOWED_ROOTS:
                faults.append("%s: imports %s, outside the allowed roots" % (where, module))

    # Once a published statement imports a module, its text is fixed.
    for module, recorded in sorted(frozen.items()):
        if not module_path(module).is_file():
            faults.append("%s: frozen, but the file is gone" % module)
        elif module_digest(module) != recorded:
            faults.append("%s: frozen, but it hashes to %s, not the recorded %s; add a corrected "
                          "definition under a new name instead of editing it"
                          % (module, module_digest(module), recorded))
    return faults


def check_statement(module: Path, recorded_hash: str | None, frozen: dict[str, str]) -> list[str]:
    """Faults in how one statement module uses the library."""
    faults = []
    if LIBRARY in imports(module):
        faults.append("imports all of MathDBLib; import the modules it uses")
    used = closure(module)
    for lib_module in used:
        if not module_path(lib_module).is_file():
            faults.append("imports %s, which does not exist" % lib_module)
        elif lib_module not in frozen:
            faults.append("imports %s, which is not recorded; run register.py" % lib_module)
    if library_hash(used) != recorded_hash:
        faults.append("library_hash is %r, its imports hash to %r"
                      % (recorded_hash, library_hash(used)))
    return faults
