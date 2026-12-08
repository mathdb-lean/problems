/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import StatementCheck

/-! A fixture for check.py --self-test: `#check_statement` must report exactly the
messages below. -/

namespace Problem

abbrev Target : Prop := ∀ n : Nat, n + 0 = n

/-- A context lemma a solver could cite. -/
theorem helper : 1 = 2 := sorry

end Problem

/-- error: Problem.helper depends on sorry -/
#guard_msgs in
#check_statement proof
