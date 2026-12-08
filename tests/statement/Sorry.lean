/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import StatementCheck

/-! A fixture for check.py --self-test: `#check_statement` must report exactly the
messages below. -/

namespace Problem

/-- Not yet defined. -/
def f : Nat := sorry

abbrev Target : Prop := f = 0

end Problem

/--
error: Problem.Target depends on sorry
---
error: Problem.f depends on sorry
-/
#guard_msgs in
#check_statement proof
