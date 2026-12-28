import InfiniteRoads
open Garden Letter Mode
-- FALSE ON PURPOSE: the folded theorem with the "not open" condition removed. This file must not compile.
theorem at_most_two_in_every_mode {m p q r} (Lp : legal p) (hq : meet m p q) (hr : meet m p r) (dq : p ≠ q) (dr : p ≠ r) : q = r :=
  folded_at_most_two (by assumption) Lp hq hr dq dr
