import Nonadditivity.Channels

open scoped Matrix ComplexOrder

/-- Existence of a normalized finite Kraus channel with the specified classical flag. -/
theorem Nonadditivity.Verification.flaggedChannel
    {d F K : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F] [Fintype K]
    (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) :
    ∃ T : Nonadditivity.Channels.KrausChannel d (F × d) K,
      ∀ (X : Matrix d d ℂ) (a b : F) (i j : d), (T.map X) (a, i) (b, j) =
        if a = b then ∑ k, if flag k = a then
          (p k : ℂ) * ((U k : Matrix d d ℂ) * X * (U k : Matrix d d ℂ)ᴴ) i j else 0 else 0 := by
  sorry
