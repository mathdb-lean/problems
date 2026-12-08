/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import Mathlib.Data.Finset.Card
import StatementCheck

/-! A fixture for check.py --self-test: `#check_statement` must report exactly the
messages below. -/

namespace Problem

/-- The numbers below `n`. -/
def below (n : Nat) : Finset Nat := Finset.range n

theorem card_below (n : Nat) : (below n).card = n := Finset.card_range n

abbrev Target : Prop := ∀ n, (below n).card = n

end Problem

#guard_msgs in
#check_statement proof
