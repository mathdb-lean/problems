/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import MathDBLibCheck

/-! A fixture: `#check_mathdblib_here` must report exactly the message below. -/

/-- An assumption. -/
axiom MathDB.assumption : 1 = 2

/-- error: MathDB.assumption is an axiom -/
#guard_msgs in
#check_mathdblib_here
