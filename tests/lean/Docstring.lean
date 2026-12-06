/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import MathDBLibCheck

/-! A fixture: `#check_mathdblib_here` must report exactly the message below. -/

def MathDB.two : Nat := 2

theorem MathDBLibTest.two_eq : MathDB.two = 2 := rfl

/-- error: MathDB.two has no docstring -/
#guard_msgs in
#check_mathdblib_here
