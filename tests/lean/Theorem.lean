/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import MathDBLibCheck

/-! A fixture: `#check_mathdblib_here` must report exactly the message below. -/

theorem MathDB.trivial_fact : 1 = 1 := rfl

/-- error: MathDB.trivial_fact is a theorem; theorems belong in MathDBLibTest -/
#guard_msgs in
#check_mathdblib_here
