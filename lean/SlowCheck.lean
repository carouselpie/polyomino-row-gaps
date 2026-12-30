import Gaps.Small

/-! Optional check, not part of `lake build`: about 80 seconds and 5 GB of memory.
Run it with `lake env lean SlowCheck.lean`. With 6 cells: 0 gaps, 1 gap, 2 gaps, all polyominoes. -/

namespace Gaps
theorem brute_force_6 : (count 0 6, count 1 6, count 2 6, (Ps 5).length) = (196, 20, 0, 216) := by
  rw [count_eq_list, count_eq_list, count_eq_list]; decide +kernel
end Gaps
