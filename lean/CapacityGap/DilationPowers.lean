import CapacityGap.DilationCapacity
import CapacityGap.SubsetPowers

/-! All-blocklength upper rate for the same finite dilation channel. -/

noncomputable section
namespace Nonadditivity.Dilation

open Entropy Channels RegularizedHolevo LocalChart
open scoped Matrix ComplexOrder Classical

variable {p g m h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]

/-- The finite tensor power has the same Holevo information as one flagged
channel on the flattened register of multipliers and hidden interval indices. -/
theorem partner_power [Nonempty d] (hh : 0 < h)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (n : ℕ)
    (S : PhysicalSprinkling.System p ((n + 1) * m) (Fin (n + 1) → d))
    (tensor : ∀ v (a b : Fin (n + 1) → d), (S.U v : Matrix _ _ ℂ) a b =
      ∏ j, (U (BlockCoordinates.blocks (n + 1) m v j) : Matrix d d ℂ) (a j) (b j)) :
    (positiveTensorPower (partner hh U) n).holevo = (partner hh S.U).holevo := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  let f := (ChartPresentation.reshape (ZMod p)ˣ (n + 1) m).symm
  let y := (ChartPresentation.reshape (Fin h) (n + 1) m).symm
  apply SubsetCapacity.pair_power _ n f y
  intro t r a b
  have block : BlockCoordinates.blocks (p := p) (n + 1) m (word (f t) (y r)) =
      fun j => word (t j) (r j) := by
    funext j i
    let site := finProdFinEquiv (j, i)
    have at_site {D : Type} (v : Fin (n + 1) → Fin m → D) :
        (ChartPresentation.reshape D (n + 1) m).symm v site = v j i :=
      congrFun (congrFun ((ChartPresentation.reshape D (n + 1) m).apply_symm_apply v) j) i
    change (f t site : ZMod p) * ((y r site).val : ZMod p) =
      (t j i : ZMod p) * ((r j i).val : ZMod p)
    rw [at_site t, at_site r]
  change (starRingEnd ℂ) ((S.U (word (f t) (y r)) : Matrix _ _ ℂ) a b) =
    ∏ j, (starRingEnd ℂ) ((U (word (t j) (r j)) : Matrix d d ℂ) (a j) (b j))
  rw [tensor, block, map_prod]

/-- For every positive tensor power of the physical dilation channel, the
upper bound in nats is the same one-use estimate per coordinate. -/
theorem chart_all_powers (A : Chart p g) (hh : 0 < h) (hhp : h ≤ p) (n : ℕ)
    (u : ℝ) (hu : u = ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (positiveTensorPower (partner hh (ChartPresentation.unitaries A)) n).holevo ≤
      (((n + 1) * (2 * g ^ 2) : ℕ) : ℝ) *
        (Real.log (1 + ((p : ℝ) - 1) * u ^ 2) / 2 + UniformRadial.slack p g) := by
  let m := 2 * g ^ 2
  let e := ChartPresentation.blockBasis A (n + 1)
  let S := SubsetCapacity.relabelSystem e (A.system (n + 1))
  have tensor (v : Fin ((n + 1) * m) → ZMod p) (a b : Fin (n + 1) → Fin (p ^ (m / 2))) :
      (S.U v : Matrix _ _ ℂ) a b = ∏ j, (ChartPresentation.unitaries A
        (BlockCoordinates.blocks (n + 1) m v j) : Matrix _ _ ℂ) (a j) (b j) := by
    have entries := ChartPresentation.tensor_entries A (n + 1) (BlockCoordinates.blocks (n + 1) m v) a b
    unfold ChartPresentation.blockUnitaries at entries
    rw [LinearEquiv.symm_apply_apply] at entries
    exact entries
  rw [partner_power hh (ChartPresentation.unitaries A) n S tensor]
  apply partner_holevo hh hhp S
  intro ρ
  have trace (v : Fin ((n + 1) * m) → ZMod p) : (ρ.matrix * S.W v).trace =
      ((ρ.reindex e.symm).matrix * (A.system (n + 1)).W v).trace := SubsetCapacity.reindex_trace e ρ _
  dsimp only
  rw [← hu]
  simp_rw [trace]
  rw [add_comm _ (UniformRadial.slack p g)]
  exact SubsetCapacity.chart_radial A (n + 1) u hu0 hu1 (ρ.reindex e.symm)

end Nonadditivity.Dilation
