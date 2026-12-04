import CapacityGap.CatalogueSharpMoment
import CapacityGap.CatalogueWideTrial
import CapacityGap.CatalogueCurrentFrame
import CapacityGap.DeterministicCatalogueMask

/-! Apply the heterogeneous deficit to every positive blocklength of the mask product. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open PhysicalSprinkling DeterministicFrequency ActualConsequences Channels RegularizedHolevo Entropy
open scoped ComplexOrder Matrix
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1400000 in
theorem wide_passing_mask_rate {h n : ℕ} (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (big : 336 ≤ Real.log (p:ℝ)) (large : 2*sharpHalfWidth p ≤ 2*h) (hn : 0<n)
    (A : Fin n → Form (ZMod p) (2*h)) (pass : ∀ j, CurrentPasses q.u q.l (upper p (A j))) (r : ℕ) :
    let xs := List.ofFn fun j => (⟨h,A j⟩ : WeylBlock p)
    let lo : 0 ≤ q.l := by linarith only [q.retention_lo]
    let hi : q.l ≤ 1 := by linarith only [q.retention_hi]
    normalizedPowerHolevo (maskProduct xs two q.l lo hi).channel r ≤
      ((n*(2*h):ℕ):ℝ) * (q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p) -
        QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2 + 4*QIT.log2 p/Real.sqrt (2*h) - sharpShortfall p) := by
  intro xs lo hi
  let b := 2*h
  let D := Fin (p^(b/2))
  let a (j : Fin n) := (⟨h,A j⟩ : WeylBlock p)
  let S (j : Fin n) : System p b D := (a j).system two
  let η := 4*Real.log p/Real.sqrt (b:ℝ)
  let R := q.l*q.theta - Real.log (1+q.k*q.u^2)/2 + η - Real.log 2*sharpShortfall p
  have raw := ordered_mask_rate S q.l lo hi r R
  have fact : maskProduct xs two q.l lo hi = channelProduct
      (List.ofFn (fun j => (a j).mask two q.l lo hi)) := by
    simp [maskProduct,xs,a,Function.comp_def]
  rw [fact]
  apply le_trans (raw ?_)
  · change ((n*b:ℕ):ℝ) * R / Real.log 2 ≤ _
    apply le_of_eq
    dsimp only [R,η,b]
    rw [q.k_eq,q.theta_eq,q.root_eq]
    unfold QIT.log2
    push_cast
    field_simp [(Real.log_pos one_lt_two).ne']
  · intro ρ _
    let N := (r+1)*n
    let piece (j : Fin N) := a (finProdFinEquiv.symm j).2
    let J (j : Fin N) : RandomForm.UpperPairs (Fin b) → ZMod p := upper p (piece j).form
    let sharp (j : Fin N) : CurrentPasses q.u q.l (J j) := pass _
    let F (j : Fin N) : LocalChart.RecoveryFrame p b := currentFrame (piece j) two q (sharp j)
    let B (j : Fin N) : LinearMap.BilinForm (ZMod p) (Fin b → ZMod p) := (ChartCore.matrix (J j)).toBilin'
    let X (j : Fin N) : CoreTensor.Representation (B j) D := (piece j).weyl two
    let Y := manyRepresentation (n:=N) (m:=b) (d:=D) B X
    have hd := Dilation.word_card p b (even_two_mul h)
    have hb : 0 < b := (by decide : 0<400).trans_le (wide_width_scale big large).2.2
    have hη : 0 ≤ η := div_nonneg (by linarith only [big]) (Real.sqrt_nonneg _)
    have hraw := DeterministicEntropy.Physical.wide_mask_deficit F two Y (BlockCoordinates.cardinality N hd)
      q (by rwa [q.L_eq]) hb (Nat.mul_pos (Nat.succ_pos _) hn) large ρ η hη
      (fun j => current_frame_mean (piece j) two q (sharp j)) (fun j => (sharp j).2.2)
      (sharp_product_moment J X two q hb (fun j => (sharp j).1) ρ)
    have he := many_system_eq (n:=N) (m:=b) (d:=D) B (fun j => ChartCore.matrix_isAlt (J j) two)
      (fun j => (piece j).nondegenerate) X two hd
    let value (T : System p (N*b) (Fin N → D)) := MaskDerivative.mean (deficit T ρ) q.l
    exact (congrArg value he.symm).le.trans hraw

end Nonadditivity.DeterministicCatalogue
