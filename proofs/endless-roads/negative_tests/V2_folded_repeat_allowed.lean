import InfiniteRoads
open Garden Letter Mode
-- FALSE ON PURPOSE: the folded theorem without asking for a legal road. This file must not compile.
theorem at_most_two_without_the_closed_door {p q r : Road} (hq : meet fold p q) (hr : meet fold p r) (dq : p ≠ q) (dr : p ≠ r) : q = r :=
  folded_at_most_two (by decide) (by assumption) hq hr dq dr
