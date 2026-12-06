/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import MathDBLibCheck

/-! A fixture: `#check_mathdblib_here` must report exactly the message below. -/

/-- One. -/
def Elsewhere.one : Nat := 1

theorem MathDBLibTest.one_eq : Elsewhere.one = 1 := rfl

/-- error: Elsewhere.one is outside the MathDB namespace -/
#guard_msgs in
#check_mathdblib_here
