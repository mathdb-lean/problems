/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import MathDBLibCheck

/-! A control: this file must FAIL to compile. The module is well formed, so the checker
reports nothing and `#guard_msgs` must reject the error it was told to expect. If this
compiles, the fixtures beside it prove nothing. -/

/-- The square of a natural number. -/
def MathDB.sq (n : Nat) : Nat := n * n

theorem MathDBLibTest.sq_two : MathDB.sq 2 = 4 := rfl

/-- error: MathDB.sq has no docstring -/
#guard_msgs in
#check_mathdblib_here
