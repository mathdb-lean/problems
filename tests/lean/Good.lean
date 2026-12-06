/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import MathDBLibCheck

/-! A fixture: `#check_mathdblib_here` must report exactly the message below. -/

/-- The square of a natural number. -/
def MathDB.sq (n : Nat) : Nat := n * n

/-- A pair of natural numbers. -/
structure MathDB.Pair where
  a : Nat
  b : Nat

theorem MathDBLibTest.sq_two : MathDB.sq 2 = 4 := rfl

theorem MathDBLibTest.pair_a : (MathDB.Pair.mk 1 2).a = 1 := rfl


#guard_msgs in
#check_mathdblib_here
