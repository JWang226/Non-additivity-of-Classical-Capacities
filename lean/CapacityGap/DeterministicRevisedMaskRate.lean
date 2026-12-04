import CapacityGap.DeterministicCatalogueMask
import CapacityGap.DeterministicCatalogueKept
import CapacityGap.DeterministicChannelsMoment
import CapacityGap.DeterministicEntropyShortfall
import CapacityGap.DeterministicRevisedBounds
import CapacityGap.DeterministicRevisedRates

/-! Finite separate mask capacity for the good subproduct of the specified catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open PhysicalSprinkling DeterministicFrequency ActualConsequences Channels RegularizedHolevo Entropy
open scoped ComplexOrder Matrix
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1400000 in
theorem revised_passing_mask_rate {h n : ℕ} (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (big : 10^8 ≤ Real.log (p:ℝ)) (large : p^128 ≤ 2*h) (hn : 0<n)
    (A : Fin n → Form (ZMod p) (2*h)) (pass : ∀ j, Passes q.u q.l (upper p (A j))) (r : ℕ) :
    let xs := List.ofFn fun j => (⟨h,A j⟩ : WeylBlock p)
    let lo : 0 ≤ q.l := by linarith only [q.retention_lo]
    let hi : q.l ≤ 1 := by linarith only [q.retention_hi]
    normalizedPowerHolevo (maskProduct xs two q.l lo hi).channel r ≤
      ((n*(2*h):ℕ):ℝ) * (q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p) -
        QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2 - 1/(p:ℝ)^12) := by
  intro xs lo hi
  let b := 2*h
  let D := Fin (p^(b/2))
  let a (j : Fin n) := (⟨h,A j⟩ : WeylBlock p)
  let S (j : Fin n) : System p b D := (a j).system two
  let R := q.l*q.theta - Real.log (1+q.k*q.u^2)/2 - Real.log 2*((p:ℝ)^12)⁻¹
  have raw := ordered_mask_rate S q.l lo hi r R
  have fact : maskProduct xs two q.l lo hi = channelProduct
      (List.ofFn (fun j => (a j).mask two q.l lo hi)) := by
    simp [maskProduct,xs,a,Function.comp_def]
  rw [fact]
  apply le_trans (raw ?_)
  · change ((n*b:ℕ):ℝ) * R / Real.log 2 ≤ _
    dsimp only [R]
    rw [q.k_eq, q.theta_eq, q.root_eq]
    unfold QIT.log2
    apply le_of_eq
    field_simp [(Real.log_pos one_lt_two).ne',
      (pow_ne_zero 12 (show (p:ℝ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).pos.ne'))]
    ring
  · intro ρ full
    let N := (r+1)*n
    let piece (j : Fin N) := a (finProdFinEquiv.symm j).2
    let J (j : Fin N) : RandomForm.UpperPairs (Fin b) → ZMod p := upper p (piece j).form
    let passes (j : Fin N) : Passes q.u q.l (J j) := pass _
    let F (j : Fin N) : LocalChart.RecoveryFrame p b := frame (piece j) two q (passes j)
    let B (j : Fin N) : LinearMap.BilinForm (ZMod p) (Fin b → ZMod p) := (ChartCore.matrix (J j)).toBilin'
    let X (j : Fin N) : CoreTensor.Representation (B j) D := (piece j).weyl two
    let Y := manyRepresentation (n:=N) (m:=b) (d:=D) B X
    have hd := Dilation.word_card p b (even_two_mul h)
    have hp := (Fact.out : p.Prime).pos
    have pp : (0:ℝ) < p := by exact_mod_cast hp
    have hb : 0 < b := (pow_pos hp _).trans_le large
    have hη : (b:ℝ)^(-(1/8:ℝ)) ≤ ((p:ℝ)^12)⁻¹ := by
      have cmp := revised_finite_size_error pp (by exact_mod_cast large : (p:ℝ)^128 ≤ (b:ℝ))
      have powers : (p:ℝ)^12 ≤ (p:ℝ)^16 := pow_le_pow_right₀
        (by exact_mod_cast (Fact.out : p.Prime).one_le) (by decide)
      have tmp : (b:ℝ)^(-(1/8:ℝ)) ≤ ((p:ℝ)^16)⁻¹ := by
        change 4 * (b:ℝ)^(-(1/8:ℝ)) ≤ 4 * ((p:ℝ)^16)⁻¹ at cmp
        linarith only [cmp]
      exact tmp.trans (inv_anti₀ (pow_pos pp _) powers)
    have hraw := DeterministicEntropy.Physical.revised_mask_deficit F two Y (BlockCoordinates.cardinality N hd)
      q (by rwa [q.L_eq]) hb (Nat.mul_pos (Nat.succ_pos _) hn) large ρ full
      ((b:ℝ)^(-(1/8:ℝ))) hη (fun j => frame_mean (piece j) two q (passes j))
      (fun j => (passes j).2.2) (product_moment_radius J X two q hb passes ρ)
    have he := many_system_eq (n:=N) (m:=b) (d:=D) B (fun j => ChartCore.matrix_isAlt (J j) two)
      (fun j => (piece j).nondegenerate) X two hd
    let value (T : System p (N*b) (Fin N → D)) := MaskDerivative.mean (deficit T ρ) q.l
    exact (congrArg value he.symm).le.trans hraw

theorem revised_kept_mask_rate {H : ℕ} (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (big : 10^8 ≤ Real.log (p:ℝ)) (hm : revisedThresholdSize p ≤ 2*H) (r : ℕ) :
    let kept := (orderedBlocks p H).filter (fun a => !blockBad q.u q.l a)
    let lo : 0 ≤ q.l := by linarith only [q.retention_lo]
    let hi : q.l ≤ 1 := by linarith only [q.retention_hi]
    normalizedPowerHolevo (maskProduct kept two q.l lo hi).channel r ≤
      (G p H q.u q.l : ℝ) * (q.l * QIT.log2 ((p:ℝ)/Nat.sqrt p) -
        QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2 - 1/(p:ℝ)^12) := by
  intro kept lo hi
  have width := width_at_revised_threshold big hm
  have wide := wide_at_revised_threshold big hm
  obtain ⟨n,A,eq,pass,nh⟩ := kept_presentation H wide q.u q.l
  have pos := revised_good_positive big hm ⟨q.u_pos.le,q.u_lt_one.le⟩
    (show q.l ∈ Set.Icc 0 1 from ⟨lo,hi⟩)
  have hn : 0<n := by
    by_contra! he
    simp [show n=0 by omega] at nh
    omega
  change kept = _ at eq
  rw [eq, ← nh]
  exact revised_passing_mask_rate two q big width hn A pass r

end Nonadditivity.DeterministicCatalogue
