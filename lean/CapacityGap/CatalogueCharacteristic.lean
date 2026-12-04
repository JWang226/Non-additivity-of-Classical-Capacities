import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

namespace Nonadditivity.DeterministicCatalogue

theorem odd_characteristic {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p : ℝ)) :
    (2 : ZMod p) ≠ 0 := by
  have hp := Real.log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos)
  have large : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith)
  exact fun eq => (Nat.not_dvd_of_pos_of_lt (by decide) large)
    ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using eq))

end Nonadditivity.DeterministicCatalogue
