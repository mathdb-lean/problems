/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import MathDBLibCheck

/-! A fixture: `#check_mathdblib_here` must report exactly the message below. -/

/-- Not yet defined. -/
def MathDB.unfinished : Nat := sorry

theorem MathDBLibTest.unfinished_eq : MathDB.unfinished = MathDB.unfinished := rfl

/-- error: MathDB.unfinished depends on the axiom sorryAx -/
#guard_msgs in
#check_mathdblib_here
