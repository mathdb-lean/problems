/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import StatementCheck

/-! A fixture for check.py --self-test: `#check_statement` must report exactly the
messages below. -/

namespace Problem

axiom magic : ∀ n : Nat, n = 0

abbrev Target : Prop := ∀ n : Nat, n = n

end Problem

/-- error: Problem.magic is an axiom -/
#guard_msgs in
#check_statement proof
