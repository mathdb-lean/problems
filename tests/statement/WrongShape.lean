/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import StatementCheck

/-! A fixture for check.py --self-test: `#check_statement` must report exactly the
messages below. -/

namespace Problem

abbrev Target (n : Nat) : Prop := n = n

end Problem

/-- error: Problem.Target has type Nat → Prop; a proof task needs Target : Prop -/
#guard_msgs in
#check_statement proof

/-- error: Problem.Target takes Nat; a decide task needs Target (verdict : Prop) : Prop -/
#guard_msgs in
#check_statement decide
