/-
Copyright 2026 The mathdb-lean Authors. Licensed under the Apache License,
Version 2.0; see LICENSE.
-/
import MathDBLibCheck

/-! A fixture: `#check_mathdblib_here` must report exactly the message below. -/

/-- Three. -/
def MathDB.three : Nat := 3

/-- error: MathDB.three has no sanity lemma: no theorem in MathDBLibTest mentions it -/
#guard_msgs in
#check_mathdblib_here
