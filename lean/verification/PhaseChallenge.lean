import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-- Averaging upper triangular form coefficients removes all words with a nonzero row pairing. -/
theorem Nonadditivity.Verification.averagedPhase
    {ι τ : Type*} [Fintype ι] [LinearOrder ι] [Fintype τ] [LinearOrder τ] {p : ℕ} [NeZero p]
    (W : τ → ι → ZMod p) :
    (∑ J : {e : ι × ι // e.1 < e.2} → ZMod p,
      ZMod.stdAddChar (∑ s, ∑ t, if s < t then ∑ e,
        J e * (W s e.val.1 * W t e.val.2 - W s e.val.2 * W t e.val.1) else 0)) /
      (Fintype.card ({e : ι × ι // e.1 < e.2} → ZMod p) : ℂ) =
      if ∀ e : {e : ι × ι // e.1 < e.2}, (∑ s, ∑ t, if s < t then
        W s e.val.1 * W t e.val.2 - W t e.val.1 * W s e.val.2 else 0) = 0 then 1 else 0 := by
  sorry
