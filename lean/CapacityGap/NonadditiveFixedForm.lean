import CapacityGap.NonadditiveTypicalClaim
import CapacityGap.NonadditiveRealization
import CapacityGap.NonadditiveSeparation

/-! Direct physical bounds for a specified form of any even size. The moment
and the entropy deficit refer to tensor powers of one representation. -/

noncomputable section
namespace Nonadditivity.Dilation
open Channels RegularizedHolevo ActualConsequences CoreTensor QualitativeParameters
open scoped Matrix

abbrev dilationCeiling {p : ℕ} (q : Bounds p) := Real.log (1+q.k*q.u^2)/2
abbrev maskCeiling {p : ℕ} (q : Bounds p) := q.l*q.theta - dilationCeiling q

variable {p m : ℕ} [Fact p.Prime]

/-- Only the moment at α is required. The block matrices are the tensor
products of this same one-use Weyl representation for every number of uses. -/
def SingleMoment (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (X : Representation B (Fin (p^(m/2))))
    (u rate : ℝ) : Prop :=
  ∀ n : ℕ, ∀ ρ : Entropy.DensityMatrix (Fin (n+1) → (Fin (p^(m/2)))),
    (∑ v : Fin ((n+1)*m) → ZMod p, u ^ (Finset.univ.filter (fun i => v i ≠ 0)).card *
      Complex.normSq (ρ.matrix * (BlockCoordinates.representation (n+1) B X).W v).trace) ≤
      Real.exp ((((n+1)*m : ℕ) : ℝ)*rate)

variable (J : RandomForm.UpperPairs (Fin m) → ZMod p) (two : (2 : ZMod p) ≠ 0)
  (hn : (ChartCore.matrix J).toBilin'.Nondegenerate)
  (X : Representation (ChartCore.matrix J).toBilin' (Fin (p^(m/2)))) (hm : Even m)

abbrev fixedBlock (n : ℕ) := SprinklingChart.block (ChartCore.matrix J).toBilin'
  (ChartCore.matrix_isAlt J two) hn two X (word_card p m hm) n

def MaskShortfall (l ceiling τ : ℝ) : Prop :=
  ∀ n : ℕ, ∀ ρ : Entropy.DensityMatrix (Fin (n+1) → (Fin (p^(m/2)))),
    (∑ b, Tilt.maskMass l b * (Real.log (Fintype.card (Fin (n+1) → (Fin (p^(m/2))))) -
      ((MaskAction.conditionalChannel b (fixedBlock J two hn X hm (n+1)).U).output ρ).vonNeumann)) ≤
      (((n+1)*m : ℕ) : ℝ)*(ceiling-τ)

private theorem fixed_coherent (n : ℕ) (v : Fin (n*m) → ZMod p) (i j : Fin n → (Fin (p^(m/2)))) :
    ((fixedBlock J two hn X hm n).U v : Matrix _ _ ℂ) i j =
      ∏ a, (DualMask.displacement _ (ChartCore.matrix_isAlt J two) hn X
        (BlockCoordinates.blocks n m v a) : Matrix (Fin (p^(m/2))) (Fin (p^(m/2))) ℂ) (i a) (j a) :=
  congrFun (congrFun (SprinklingChart.displacement_blocks _ (ChartCore.matrix_isAlt J two)
    hn two X (word_card p m hm) n v) i) j

include hm in
/-- The dilation-channel converse at each blocklength uses exactly the
moment in the manuscript's admissibility hypothesis. -/
theorem fixed_dilation_rate (q : Bounds p) (η : ℝ)
    (rad : SingleMoment _ X q.u (dilationCeiling q + η)) (n : ℕ) :
    let hh := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
    let U := DualMask.displacement _ (ChartCore.matrix_isAlt J two) hn X
    (positiveTensorPower (partner hh U) n).holevo ≤
      (((n+1)*m : ℕ) : ℝ)*(dilationCeiling q + η) := by
  dsimp only
  rw [partner_power _ _ n (fixedBlock J two hn X hm (n+1)) (fixed_coherent J two hn X hm (n+1))]
  apply partner_holevo _ (Nat.sqrt_le_self p)
  intro ρ
  simpa only [q.u_eq, q.root_eq] using rad n ρ

/-- Assemble the actual Kraus channels, both regularized capacities and the
Bell comparison once the fixed form's mask estimate is known. -/
theorem form_rates_of_shortfall (q : Bounds p) (τ : ℝ)
    (short : MaskShortfall J two hn X hm q.l (maskCeiling q) τ)
    (rad : SingleMoment _ X q.u (dilationCeiling q + (m : ℝ)^(-(1/8 : ℝ))))
    (small : (m : ℝ)^(-(1/8 : ℝ)) ≤ τ/2) : FormRates p m τ J := by
  let B := (ChartCore.matrix J).toBilin'
  let d := (Fin (p^(m/2)))
  let h := Nat.sqrt p
  have ha : B.IsAlt := ChartCore.matrix_isAlt J two
  have hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d := word_card p m hm
  let U := DualMask.displacement B ha hn X
  have hh : 0 < h := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have lo : 0 ≤ q.l := by linarith only [q.retention_lo]
  have hi : q.l ≤ 1 := by linarith only [q.retention_hi]
  let P := Flagged.maskChannel q.l lo hi U
  let Q := partner hh U
  let T := FiniteQuantumChannel.ofKraus P
  let S := FiniteQuantumChannel.ofKraus Q
  let η := (m : ℝ)^(-(1/8 : ℝ))
  let rate := (m : ℝ)*q.l*q.theta/Real.log 2
  have mask := cap_of_block_bounds T ((m : ℝ)*(maskCeiling q-τ)) (fun n => by
    apply ActualPair.normalized
    change (positiveTensorPower (Flagged.maskChannel q.l lo hi U) n).holevo ≤ _
    rw [MaskCapacity.power q.l lo hi U n (fixedBlock J two hn X hm (n+1)).U
      (fixed_coherent J two hn X hm (n+1))]
    exact FlagEntropy.mask_holevo _ _ _ _ _ (short n))
  have dil := cap_of_block_bounds S ((m : ℝ)*(dilationCeiling q+η)) (fun n =>
    ActualPair.normalized _ n _ _ (fixed_dilation_rate J two hn X hm q η rad n))
  have separate : T.regularizedHolevo + S.regularizedHolevo + (m : ℝ)*τ/(2*Real.log 2) ≤ rate := by
    apply (le_div_iff₀ Scalar.log_two_pos).mpr
    have convert : (m : ℝ)*τ/(2*Real.log 2)*Real.log 2 = (m : ℝ)*τ/2 := by
      field_simp [Scalar.log_two_pos.ne']
    rw [add_mul, add_mul, convert]
    have room := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    dsimp only [maskCeiling] at mask
    dsimp only [η] at dil
    nlinarith only [mask, dil, room]
  have bell : (m : ℝ)*q.l*Real.log ((p : ℝ)/h)/Real.log 2 ≤ (P.tensor Q).holevoBits :=
    div_le_div_of_nonneg_right (representation_bell B ha hn two X hd hh q.l lo hi)
      Scalar.log_two_pos.le
  let θ := Real.log ((p : ℝ)/h)
  let l := ((p : ℝ)-h) / ((p : ℝ)+(h : ℝ)^2-2*h)
  let u := ((p : ℝ)-h) / ((h : ℝ)*((p : ℝ)-1))
  let V := Real.log (1+((p : ℝ)-1)*u^2)/2
  have hl : q.l = l := by rw [q.l_eq, q.root_eq]
  have ht : q.theta = θ := by rw [q.theta_eq, q.root_eq]
  have hu : q.u = u := by rw [q.u_eq, q.root_eq]
  have hv : dilationCeiling q = V := by dsimp only [dilationCeiling]; rw [q.k_eq, hu]
  have hb : maskCeiling q = l*θ-V := by dsimp only [maskCeiling]; rw [hv, hl, ht]
  have rate_eq : rate = (m : ℝ)*l*θ/Real.log 2 := by dsimp only [rate]; rw [hl, ht]
  refine ⟨fun x => X.W (-x), DualMask.dual B hn, ?_, ?_, ?_, ?_, ?_, U, fun _ => rfl,
    P, Q, ?_, ?_, ?_, ?_, ?_, ?_, separate.trans_eq rate_eq, ?_⟩
  · simpa only [neg_zero] using X.zero
  · intro x y
    change X.W (-x) * X.W (-y) = ZMod.stdAddChar (RandomForm.alternating J x y/2) • X.W (-(x+y))
    have form_eq : B x y = RandomForm.alternating J x y := PhysicalWeyl.alternating_eq J x y
    rw [← form_eq, X.mul]
    simp [B, add_comm]
  · intro x
    exact X.adjoint (-x)
  · intro x
    simpa only [neg_eq_zero] using X.trace (-x)
  · intro y w
    exact (PhysicalWeyl.alternating_eq J _ _).symm.trans (DualMask.pairing B hn y w)
  · intro k b i j
    simp only [P, Flagged.maskChannel, Flagged.independentChannel, TensorFlags.flagged_kraus, hl]
    rfl
  · intro k a i j
    simp only [Q, partner, SubsetCapacity.pairChannel, TensorFlags.flagged_kraus, SubsetCapacity.prob]
    rfl
  · intro n
    refine ⟨(fixedBlock J two hn X hm (n+1)).U, fixed_coherent J two hn X hm (n+1), ?_⟩
    simpa only [hl, hb] using short n
  · exact mask.trans_eq (congrArg (fun x : ℝ => (m : ℝ)*(x-τ)) hb)
  · exact dil.trans_eq (congrArg (fun x : ℝ => (m : ℝ)*(x+η)) hv)
  · intro r s
    exact (add_le_add (add_le_add (T.normalizedPowerHolevo_le_regularized r)
      (S.normalizedPowerHolevo_le_regularized s)) le_rfl).trans (separate.trans_eq rate_eq)
  · exact (congrArg (fun x : ℝ => (m : ℝ)*x*θ/Real.log 2) hl).symm.le.trans bell

end Nonadditivity.Dilation
