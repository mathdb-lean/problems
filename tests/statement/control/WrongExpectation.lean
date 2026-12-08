/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import StatementCheck

/-! A control: it expects no message where `#check_statement` reports one, so it must
fail. If it passes, `#guard_msgs` is not checking anything. -/

namespace Problem

/-- Not yet defined. -/
def f : Nat := sorry

abbrev Target : Prop := f = 0

end Problem

#guard_msgs in
#check_statement proof
