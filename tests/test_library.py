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
"""The MathDBLib rules verify.py and register.py enforce, each shown rejecting what it should.

Every test works on a scratch copy of the repository, so nothing here touches the real files.

    python -m unittest discover -s tests
"""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent

GOOD_MODULE = """\
import Mathlib.Data.Nat.Basic

/-! A definition used by a test statement. -/

namespace MathDB

/-- The square of a natural number. -/
def sq (n : ℕ) : ℕ := n * n

/-- A notation that only applies once `MathDB` is opened. -/
scoped notation "sq!" n => sq n

end MathDB
"""

STATEMENT = """\
import MathDBLib.Test.Square

namespace Problem

abbrev Target : Prop := ∀ n : ℕ, MathDB.sq n = n * n

end Problem
"""

TOML = """\
problem_id = "authored:SquareTest"
mathdb_number = 999999
collection = "authored"
tasks = 1
reviewed_by_a_person = false
prose = "A test problem."
notes = "A test problem."

[source]
name = "mathdb-lean"
file = "problems/999999/ASquareTest.lean"

[[task]]
id = "ASquareTest"
file = "ASquareTest.lean"
module = "FtpEvalBench.ASquareTest"
challenge = "ASquareTest/Challenge.lean"
shape = "proof"
track = "open"
declaration = "Target"

  [task.environment]
  lean = "leanprover/lean4:v4.33.1"
  mathlib_rev = "0df444a360eaa60ab8c11dca51a86af692955474"

  [task.evidence]
  target_hash = ""
  reviewed_by_a_person = false
"""


class LibraryRules(unittest.TestCase):
    def setUp(self):
        self.scratch = Path(tempfile.mkdtemp())
        self.root = self.scratch / "repo"
        shutil.copytree(REPO, self.root, ignore=shutil.ignore_patterns(".git", ".lake", "tests"))

    def tearDown(self):
        shutil.rmtree(self.scratch, ignore_errors=True)

    def write(self, relative: str, text: str) -> None:
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8", newline="\n")

    def run_script(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, *args], cwd=self.root, capture_output=True,
                              text=True, encoding="utf-8")

    def verify(self) -> subprocess.CompletedProcess:
        return self.run_script("verify.py")

    def add_library_module(self, text: str = GOOD_MODULE) -> None:
        self.write("MathDBLib/Test/Square.lean", text)
        root = (self.root / "MathDBLib.lean").read_text(encoding="utf-8")
        self.write("MathDBLib.lean", root.replace("import Mathlib\n",
                                                  "import Mathlib\nimport MathDBLib.Test.Square\n"))

    def add_statement(self, statement: str = STATEMENT) -> None:
        self.write("problems/999999/ASquareTest.lean", statement)
        self.write("problems/999999/ASquareTest/Challenge.lean",
                   "import FtpEvalBench.ASquareTest\n")
        self.write("problems/999999/problem.toml", TOML)

    def register(self) -> subprocess.CompletedProcess:
        return self.run_script("register.py", "999999", "--change", "test")

    def test_the_repository_passes_as_it_stands(self):
        result = self.verify()
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_a_well_formed_module_and_statement_pass(self):
        self.add_library_module()
        self.add_statement()
        self.assertEqual(self.register().returncode, 0)
        result = self.verify()
        self.assertEqual(result.returncode, 0, result.stdout)
        toml = (self.root / "problems/999999/problem.toml").read_text(encoding="utf-8")
        self.assertIn("library_hash", toml)

    def test_an_instance_is_rejected(self):
        self.add_library_module(GOOD_MODULE.replace(
            "end MathDB", "instance : Inhabited Nat := ⟨0⟩\n\nend MathDB"))
        self.assertIn("instances are not allowed", self.verify().stdout)

    def test_a_scoped_instance_is_rejected_too(self):
        self.add_library_module(GOOD_MODULE.replace(
            "end MathDB", "scoped instance : Inhabited Nat := ⟨0⟩\n\nend MathDB"))
        self.assertIn("instances are not allowed", self.verify().stdout)

    def test_the_word_instance_in_a_docstring_is_fine(self):
        self.add_library_module(GOOD_MODULE.replace(
            "The square", "An instance of squaring: the square"))
        self.assertEqual(self.verify().returncode, 0)

    def test_unscoped_notation_is_rejected(self):
        self.add_library_module(GOOD_MODULE.replace("scoped notation", "notation"))
        self.assertIn("`notation` must be scoped", self.verify().stdout)

    def test_a_module_missing_from_the_root_file_is_rejected(self):
        self.write("MathDBLib/Test/Square.lean", GOOD_MODULE)
        self.assertIn("not imported from MathDBLib.lean", self.verify().stdout)

    def test_an_import_outside_the_allowed_roots_is_rejected(self):
        self.add_library_module("import Lean\n" + GOOD_MODULE)
        self.assertIn("imports Lean, outside the allowed roots", self.verify().stdout)

    def test_a_statement_importing_all_of_mathdblib_is_rejected(self):
        self.add_library_module()
        self.add_statement(STATEMENT.replace("import MathDBLib.Test.Square", "import MathDBLib"))
        self.register()
        self.assertIn("imports all of MathDBLib", self.verify().stdout)

    def test_a_statement_using_an_unrecorded_module_is_rejected(self):
        self.add_library_module()
        self.add_statement()
        self.register()
        # Undo only the record, as a hand edit of benchmark.json would.
        self.write("problems/999999/ASquareTest.lean",
                   STATEMENT.replace("import MathDBLib.Test.Square",
                                     "import MathDBLib.Test.Square\nimport MathDBLib.Test.Other"))
        self.write("MathDBLib/Test/Other.lean", GOOD_MODULE.replace("sq", "cube"))
        out = self.verify().stdout
        self.assertIn("MathDBLib.Test.Other, which is not recorded", out)

    def test_editing_a_frozen_module_is_rejected_by_both_scripts(self):
        self.add_library_module()
        self.add_statement()
        self.assertEqual(self.register().returncode, 0)
        self.add_library_module(GOOD_MODULE.replace("n * n", "n * n * n"))

        out = self.verify().stdout
        self.assertIn("MathDBLib.Test.Square: frozen", out)
        refused = self.register()
        self.assertNotEqual(refused.returncode, 0)
        self.assertIn("is frozen", refused.stdout + refused.stderr)

    def test_adding_a_definition_beside_a_frozen_module_is_fine(self):
        self.add_library_module()
        self.add_statement()
        self.assertEqual(self.register().returncode, 0)
        self.write("MathDBLib/Test/Cube.lean", GOOD_MODULE.replace("sq", "cube"))
        root = (self.root / "MathDBLib.lean").read_text(encoding="utf-8")
        self.write("MathDBLib.lean", root.replace("import Mathlib\n",
                                                  "import Mathlib\nimport MathDBLib.Test.Cube\n"))
        result = self.verify()
        self.assertEqual(result.returncode, 0, result.stdout)


if __name__ == "__main__":
    unittest.main()
