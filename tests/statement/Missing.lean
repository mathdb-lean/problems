/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import StatementCheck

/-! A fixture for check.py --self-test: `#check_statement` must report exactly the
messages below. -/

namespace Problem

abbrev Goal : Prop := True

end Problem

/-- error: Problem.Target is missing -/
#guard_msgs in
#check_statement proof
