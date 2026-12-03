import CapacityGap.NonadditiveRestrictionTransfer
import CapacityGap.DilationPowers
import CapacityGap.MaskCapacity

/-! Physical rate estimates inherited from a larger square chart, for the
actual channels of a nonsingular principal coordinate subform. -/

noncomputable section
namespace Nonadditivity.NonadditiveRestriction

open LocalChart CoreTensor Channels Entropy RegularizedHolevo
open scoped Classical Matrix ComplexOrder

variable {p g m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (A : Chart p g) (e : Fin m ↪o Fin (2*g^2))

abbrev form := (ChartCore.matrix (NonadditiveForm.restrict e A.J)).toBilin'

variable (hn : (form A e).Nondegenerate) (X : Representation (form A e) d)
  (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)

abbrev unitaries := DualMask.displacement (form A e) (ChartCore.matrix_isAlt _ A.two_ne_zero) hn X

/-- The tensor-power Weyl system for the specified small channel. -/
abbrev blockSystem (n : ℕ) := SprinklingChart.block (form A e)
  (ChartCore.matrix_isAlt _ A.two_ne_zero) hn A.two_ne_zero X hd n

include hd

omit [Nonempty d] in
theorem coherent (n : ℕ) (v : Fin (n*m) → ZMod p) (a b : Fin n → d) :
    ((blockSystem A e hn X hd n).U v : Matrix _ _ ℂ) a b =
      ∏ j, (unitaries A e hn X (BlockCoordinates.blocks n m v j) : Matrix _ _ ℂ) (a j) (b j) :=
  congrFun (congrFun (SprinklingChart.displacement_blocks (form A e) (ChartCore.matrix_isAlt _ A.two_ne_zero) hn A.two_ne_zero X hd n v) a) b

private theorem lift_block (n : ℕ) :
    Nonempty (Lift (blockEmbedding e.toEmbedding n) (blockSystem A e hn X hd n).W (A.system n).W) :=
  block_lift e A.J hn A.regular_form A.two_ne_zero X A.physical hd A.cardinality n

/-- The mask-channel deficit bound for the same subform holds for every
entangled input and every positive blocklength. The right hand side is
still expressed using the enclosing chart size \(2g^2\). -/
theorem mask_deficit (l ceiling margin : ℝ) (good : A.shortfall l ceiling margin)
    (n : ℕ) (ρ : DensityMatrix (Fin (n+1) → d)) :
    (∑ b, Tilt.maskMass l b * (Real.log (Fintype.card (Fin (n+1) → d)) -
      ((MaskAction.conditionalChannel b (blockSystem A e hn X hd (n+1)).U).output ρ).vonNeumann)) ≤
      (((n+1) * (2*g^2) : ℕ) : ℝ) * (ceiling - margin) := by
  let lift := Classical.choice (lift_block A e hn X hd (n+1))
  apply (lift.mean_mask (P := blockSystem A e hn X hd (n+1)) (Q := A.system (n+1)) ρ l).symm.le.trans
  have bits (b : Fin ((n+1) * (2*g^2)) → Bool) :
      (fun i => decide (i ∈ Collision.trueSites b)) = b := by
    funext i
    simp [Collision.trueSites]
  simpa only [Chart.meanDeficit, Collision.coreState, bits] using good n (lift.state ρ)

/-- Each blocklength of the actual restricted mask channel inherits the
large chart's Holevo bound. -/
theorem mask_rate (l ceiling margin : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1)
    (good : A.shortfall l ceiling margin) (n : ℕ) :
    (positiveTensorPower (Flagged.maskChannel l lo hi (unitaries A e hn X)) n).holevo ≤
      (((n+1) * (2*g^2) : ℕ) : ℝ) * (ceiling - margin) := by
  rw [MaskCapacity.power l lo hi (unitaries A e hn X) n (blockSystem A e hn X hd (n+1)).U (coherent A e hn X hd (n+1))]
  apply FlagEntropy.mask_holevo
  exact mask_deficit A e hn X hd l ceiling margin good n

/-- A principal subform inherits the physical Weyl moment at any one
chosen weight. The extension is a tensor product of the same embeddings
even for an input entangled across the uses. -/
theorem weighted_moment (n : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ρ : DensityMatrix (Fin (n+1) → d)) :
    (∑ v, u^(Finset.univ.filter (fun i => v i ≠ 0)).card *
      Complex.normSq (ρ.matrix * (blockSystem A e hn X hd (n+1)).W v).trace) ≤
      Real.exp ((((n+1)*(2*g^2) : ℕ) : ℝ)*
        (Real.log (1+((p : ℝ)-1)*u^2)/2 + UniformRadial.slack p g)) := by
  let lift := Classical.choice (lift_block A e hn X hd (n+1))
  apply (lift.radial ρ u).symm.le.trans
  rw [add_comm _ (UniformRadial.slack p g)]
  exact SubsetCapacity.chart_radial A (n+1) u hu0 hu1 (lift.state ρ)

/-- The upper rate for the dilation partner comes from the same extension
of the same form, since the padded state has zero off-subspace coefficients. -/
theorem dilation_rate {h : ℕ} (hh : 0 < h) (hhp : h ≤ p) (n : ℕ)
    (u : ℝ) (hu : u = ((p : ℝ)-h) / ((h : ℝ)*((p : ℝ)-1))) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (positiveTensorPower (Dilation.partner hh (unitaries A e hn X)) n).holevo ≤
      (((n+1) * (2*g^2) : ℕ) : ℝ) *
        (Real.log (1+((p : ℝ)-1)*u^2)/2 + UniformRadial.slack p g) := by
  rw [Dilation.partner_power hh (unitaries A e hn X) n (blockSystem A e hn X hd (n+1)) (coherent A e hn X hd (n+1))]
  apply Dilation.partner_holevo hh hhp (blockSystem A e hn X hd (n+1))
  intro ρ
  dsimp only
  rw [← hu]
  exact weighted_moment A e hn X hd n u hu0 hu1 ρ

end Nonadditivity.NonadditiveRestriction
