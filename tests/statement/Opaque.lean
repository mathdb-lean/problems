/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import StatementCheck

/-! A fixture for check.py --self-test: `#check_statement` must report exactly the
messages below. -/

namespace Problem

opaque c : Nat

abbrev Target : Prop := c = 0

end Problem

/-- error: Problem.c is opaque -/
#guard_msgs in
#check_statement proof
