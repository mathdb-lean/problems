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
"""check.py's interface and track rules, each shown rejecting what it should.

The Lean step has its own fixtures (tests/statement, run by `python check.py --self-test`).

    python -m unittest discover -s tests
"""
from __future__ import annotations

import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))

import check  # noqa: E402

MODULE = """\
import FormalConjecturesUtil

/-!
- problem_id: E1
- track: open
- answer_shape: {shape}
- answer_type: ℕ → ℝ
-/

namespace Problem
abbrev Target : Prop := True
end Problem
"""

CHALLENGE = """\
/- A comment the check ignores. -/
import FtpEvalBench.E1

namespace Submission
{body}
end Submission
"""

BODIES = {
    "proof": "theorem solution : Problem.Target := sorry",
    "decide": "def answer : Prop := sorry\ntheorem solution : Problem.Target answer := sorry",
    "value": "def answer : ℕ → ℝ := sorry\ntheorem solution : Problem.Target answer := sorry",
}


class Interface(unittest.TestCase):
    def folder(self, shape: str = "proof", body: str | None = None,
               module: str | None = None) -> tuple[Path, dict]:
        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(lambda: __import__("shutil").rmtree(tmp))
        (tmp / "E1").mkdir()
        (tmp / "E1.lean").write_text(module or MODULE.format(shape=shape), encoding="utf-8")
        (tmp / "E1" / "Challenge.lean").write_text(
            CHALLENGE.format(body=BODIES[shape] if body is None else body), encoding="utf-8")
        entry = {"id": "E1", "file": "E1.lean", "module": "FtpEvalBench.E1",
                 "challenge": "E1/Challenge.lean", "shape": shape, "track": "open"}
        return tmp, entry

    def test_every_published_task_passes(self):
        for side in sorted(check.PROBLEMS.glob("*/problem.toml")):
            for entry in tomllib.loads(side.read_text(encoding="utf-8"))["task"]:
                self.assertEqual(check.check_interface(side.parent, entry), [], entry["id"])

    def test_each_shape_passes(self):
        for shape in BODIES:
            self.assertEqual(check.check_interface(*self.folder(shape)), [], shape)

    def test_a_filled_hole_is_rejected(self):
        problems = check.check_interface(*self.folder(
            body="theorem solution : Problem.Target := trivial"))
        self.assertIn("line 3", problems[0])

    def test_an_extra_declaration_is_rejected(self):
        problems = check.check_interface(*self.folder(
            body=BODIES["proof"] + "\ntheorem extra : True := trivial"))
        self.assertIn("'theorem extra : True := trivial'", problems[0])

    def test_a_decide_answer_must_be_a_prop(self):
        problems = check.check_interface(*self.folder(
            "decide", body=BODIES["decide"].replace(": Prop", ": Bool")))
        self.assertIn("def answer : Prop := sorry", problems[0])

    def test_a_value_answer_must_have_the_recorded_type(self):
        problems = check.check_interface(*self.folder(
            "value", body=BODIES["value"].replace("ℕ → ℝ", "ℕ → ℕ")))
        self.assertIn("ℕ → ℝ", problems[0])

    def test_the_challenge_imports_its_own_module(self):
        folder, entry = self.folder()
        entry["module"] = "FtpEvalBench.E2"
        problems = check.check_interface(folder, entry)
        self.assertTrue(any("FtpEvalBench.E1" in p for p in problems))
        self.assertTrue(any("import FtpEvalBench.E2" in p for p in problems))

    def test_the_header_must_agree_with_problem_toml(self):
        folder, entry = self.folder()
        entry["track"] = "solved"
        self.assertEqual(check.check_interface(folder, entry),
                         ["the module header says track: open, problem.toml says 'solved'"])


class Track(unittest.TestCase):
    def test_agreement(self):
        self.assertIsNone(check.track_warning(["open"], "open"))
        self.assertIsNone(check.track_warning(["open"], "partial"))
        self.assertIsNone(check.track_warning(["solved", "solved"], "refuted"))
        # Some parts solved, one open: MathDB's single status may be open.
        self.assertIsNone(check.track_warning(["solved", "open", "open"], "open"))

    def test_disagreement(self):
        self.assertIn("every track is solved", check.track_warning(["solved"], "open"))
        self.assertIn("open", check.track_warning(["open"], "solved"))
        self.assertIn("open", check.track_warning(["solved", "open"], "solved"))
        self.assertIn("no status", check.track_warning(["open"], None))


if __name__ == "__main__":
    unittest.main()
