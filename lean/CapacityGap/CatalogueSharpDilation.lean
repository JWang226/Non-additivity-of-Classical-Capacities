import CapacityGap.CatalogueSharpMoment
import CapacityGap.DeterministicChannelsDilationRate

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences DeterministicFrequency PhysicalSprinkling RegularizedHolevo
open scoped Matrix Kronecker Matrix.Norms.L2Operator

/-- Separate dilation rate in bits, on the actual products and at every blocklength. -/
theorem sharp_dilation_rate {p t n : ℕ} [Fact p.Prime] (two : (2 : ZMod p) ≠ 0)
    (q : QualitativeParameters.Bounds p) (ht : 0 < t) (A : Fin n → Form (ZMod p) (2*t))
    (pass : ∀ j, ‖RandomMoment.radialOperator (upper p (A j)) q.u‖ ≤ sharpNormThreshold p (2*t) q.u) (s : ℕ) :
    let b := 2*t
    let xs := List.ofFn (fun j => (⟨t,A j⟩ : WeylBlock p))
    normalizedPowerHolevo (dilationProduct xs two).channel s ≤
      ((n*b : ℕ) : ℝ) * (QIT.log2 (1 + ((p : ℝ)-1)*q.u^2)/2 + 4*QIT.log2 p/Real.sqrt b) := by
  intro b xs
  let blk (j : Fin n) := (⟨t,A j⟩ : WeylBlock p)
  let S (j : Fin n) : System p b (Fin (p ^ (b / 2))) := (blk j).system two
  let D := Real.log (1 + ((p : ℝ)-1)*q.u^2)/2
  let η := 4*Real.log p/Real.sqrt b
  let r := (b : ℝ) * (D + η)
  have hb : 0 < b := by dsimp [b]; omega
  let w (v : Fin b → ZMod p) := q.u ^ (Finset.univ.filter (fun i => v i ≠ 0)).card
  let B (j : Fin n) := ∑ v, (w v : ℂ) • ((S j).W v ⊗ₖ ((S j).W v)ᴴ)
  have herm (j : Fin n) : (B j).IsHermitian :=
    Moment.doubled_isHermitian w (S j).W (fun v => by simp [w]) ((blk j).weyl two).adjoint
  have bound (j : Fin n) : ‖B j‖ ≤ Real.exp r := by
    rw [← sharp_threshold_exp hb]
    simpa only [B, w, Complex.ofReal_pow] using
      sharp_doubled_norm (upper p (A j)) ((blk j).weyl two) two (pass j)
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
  apply rate.trans_eq
  change (n:ℝ)*((b:ℝ)*(D+η))/Real.log 2 =
    ((n*b:ℕ):ℝ)*(QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2+4*QIT.log2 p/Real.sqrt b)
  dsimp only [D,η,b,QIT.log2]
  push_cast
  ring

end Nonadditivity.DeterministicCatalogue
