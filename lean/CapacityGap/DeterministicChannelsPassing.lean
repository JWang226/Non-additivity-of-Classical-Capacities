import CapacityGap.DeterministicChannelsDilationRate
import CapacityGap.DeterministicCatalogueBounds

/-! The good-list dilation converse uses only the local passing-form predicate. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences DeterministicFrequency PhysicalSprinkling RegularizedHolevo
open scoped Matrix Kronecker Matrix.Norms.L2Operator

theorem threshold_exp {p b : ℕ} [Fact p.Prime] (hb : 0 < b) (α : ℝ) :
    threshold p b α = Real.exp ((b : ℝ) * (Real.log (1 + ((p : ℝ)-1)*α^2)/2 +
      (b : ℝ)^(-(1/8 : ℝ)))) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : 0 < 1 + ((p : ℝ)-1)*α^2 := by positivity
  have bp : (0 : ℝ) < b := by exact_mod_cast hb
  have ex : (b : ℝ) * (b : ℝ)^(-(1/8 : ℝ)) = (b:ℝ)^(7/8:ℝ) := by
    have h := Real.rpow_add bp 1 (-(1/8:ℝ))
    norm_num at h
    exact h.symm
  rw [mul_add, Real.exp_add, ex, Real.exp_nat_mul, Real.exp_half, Real.exp_log pos]
  exact mul_comm _ _

/-- The physical dilation rate in bits per use for any list of passing
forms of the stated width. The error is at most two bits times b^(-1/8)
per coordinate, with no loss as the code blocklength varies. -/
theorem passing_dilation_rate {p t n : ℕ} [Fact p.Prime] (two : (2 : ZMod p) ≠ 0)
    (q : QualitativeParameters.Bounds p) (ht : 0 < t) (A : Fin n → Form (ZMod p) (2*t))
    (pass : ∀ j, Passes q.u q.l (upper p (A j))) (s : ℕ) :
    let b := 2*t
    let xs := List.ofFn (fun j => (⟨t,A j⟩ : WeylBlock p))
    normalizedPowerHolevo (dilationProduct xs two).channel s ≤
      ((n*b : ℕ) : ℝ) * (QIT.log2 (1 + ((p : ℝ)-1)*q.u^2)/2 + 2*(b : ℝ)^(-(1/8 : ℝ))) := by
  intro b xs
  let blk (j : Fin n) := (⟨t,A j⟩ : WeylBlock p)
  let S (j : Fin n) : System p b (Fin (p ^ (b / 2))) := (blk j).system two
  let D := Real.log (1 + ((p : ℝ)-1)*q.u^2)/2
  let η := (b : ℝ)^(-(1/8 : ℝ))
  let r := (b : ℝ) * (D + η)
  have hb : 0 < b := by dsimp [b]; omega
  let w (v : Fin b → ZMod p) := q.u ^ (Finset.univ.filter (fun i => v i ≠ 0)).card
  let B (j : Fin n) := ∑ v, (w v : ℂ) • ((S j).W v ⊗ₖ ((S j).W v)ᴴ)
  have herm (j : Fin n) : (B j).IsHermitian :=
    Moment.doubled_isHermitian w (S j).W (fun v => by simp [w]) ((blk j).weyl two).adjoint
  have bound (j : Fin n) : ‖B j‖ ≤ Real.exp r := by
    rw [← threshold_exp hb]
    simpa only [B, w, Complex.ofReal_pow] using
      passing_doubled_norm (upper p (A j)) ((blk j).weyl two) two (pass j)
  have ub := ordered_dilation_rate S (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) (Nat.sqrt_le_self p)
    r s
  dsimp only at ub
  have hu : q.u = ((p:ℝ) - (Nat.sqrt p : ℝ)) / ((Nat.sqrt p : ℝ)*((p:ℝ)-1)) := by
    rw [q.u_eq, q.root_eq]
  rw [← hu] at ub
  have rate := ub herm bound
  have fact : dilationProduct xs two = channelProduct (List.ofFn (fun j => (blk j).dilation two)) := by
    simp [dilationProduct, xs, blk, Function.comp_def]
  rw [fact]
  apply rate.trans
  change (n:ℝ)*((b:ℝ)*(D+η))/Real.log 2 ≤
    ((n*b:ℕ):ℝ)*(QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2+2*η)
  have hη : 0 ≤ η := Real.rpow_nonneg (Nat.cast_nonneg b) _
  have hl : 0 ≤ 2 * Real.log 2 - 1 := by linarith only [Real.log_two_gt_d9]
  have corr : η / Real.log 2 ≤ 2 * η := by
    apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
    nlinarith only [mul_nonneg hη hl]
  have hD : D/Real.log 2 = QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2 := by unfold D QIT.log2; ring
  rw [Nat.cast_mul n b]
  calc
    _ = ((n : ℝ) * b) * (D / Real.log 2 + η / Real.log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add hD.le corr) (by positivity)

end Nonadditivity.DeterministicCatalogue
