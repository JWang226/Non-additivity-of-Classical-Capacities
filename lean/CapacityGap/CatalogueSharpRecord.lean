import CapacityGap.CatalogueSharpQuery
import CapacityGap.DeterministicEntropyTrial
import CapacityGap.IntegratedRecovery
import CapacityGap.TrialBounds
import CapacityGap.MemoryBudget
import CapacityGap.QueryAccounting
import CapacityGap.SMCoreTest

/-! A single Fourier record for the sharpened heterogeneous trial. Its
information, word entropy, packing and error rate refer to the same tests. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical

open LocalChart PhysicalSprinkling SprinkledMask MaskDerivative QueryAccounting Entropy Affinity Finset
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin (n*m) → Bool

set_option maxHeartbeats 1500000 in
/-- Integrating the state's Fourier expansion over both masks produces one
record. Its mean row error is the normalized physical translated-test cost. -/
theorem sharp_common_record (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
    (ρ : DensityMatrix d) (L : Mask → Fin (n*m) → Mat d) (l t k : ℝ)
    (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1) (hk : 0<k)
    (tests : ∀ b i, 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) (noise A Y)).map (L b i)=L b i ∧
      (MaskAction.conditionalChannel b (noise A Y)).map (L b i)≤(k/p) • 1) :
    let S := system A h₂ Y hd
    let C := completion A
    let f := deficit S ρ
    let mask := fun b c => joinMask (bits (C b)) c
    let err := fun b c i => residualRejection (state S ρ (mask b c)) (L b i) (k/p)
    ∃ R : Assignment A, R.Packed k ∧
      TrialBounds.gain C f l t ≤ R.wordRate l t ∧ R.infoRate l t ≤ TrialBounds.memory C f (Real.log p) l ∧
      R.errorRate l t = average C l t err / ((n*m:ℕ):ℝ) := by
  intro S C f mask err
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' := div_pos hk hp
  have ext (b : Mask) (j : Fin (n*m)) (on : b j=true) : coreMask A b j = true := by
    rw [←completion_bits A b]
    exact decide_eq_true (contains A b (by simp [sites,on]))
  have coreTests (b : Mask) (i : Fin (n*m)) (off : coreMask A b i=false) := by
    obtain ⟨pos,con,fixed,pack⟩ := tests b i
    have incl (j : Fin (n*m)) : Function.update b i true j = true →
        Function.update (coreMask A b) i true j = true := by
      by_cases eq : j=i
      · subst j; simp
      · simpa only [Function.update_of_ne eq] using ext b j
    have packed := MaskIntersection.completed_mask_test S.U S.W S.card S.orth S.conj b (coreMask A b)
      (ext b) i off (L b i) fixed
    exact And.intro pos (And.intro con (And.intro (SMFiniteShift.fixed_on_larger S _ _ incl _ fixed) (packed.le.trans pack)))
  choose R word info effect pack readout _ using fun (b c : Mask) =>
    fourier_record A Y h₂ hd ρ b c (L b) (k/p) hp' (coreTests b)
  refine ⟨R, fun b c => ⟨effect b c, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [show (p:ℝ)*(k/p)=k by field_simp] using pack b c
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (n*m))
    have point (b c : Mask) : f (mask b c)-f (bits (C b)) ≤ shannon (R b c).prob := by
      simp only [mask,show ∀ b : Mask, bits (C b)=coreMask A b from completion_bits A]
      exact word b c
    exact MemoryBudget.mean_le hl fun b => MemoryBudget.mean_le ht (point b)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (n*m))
    let bound (b : Mask) := ((C b).card:ℝ)*Real.log p-2*f (bits (C b))
    have point (b c : Mask) : (R b c).information ≤ bound b := by
      simpa only [bound,show ∀ b : Mask, bits (C b)=coreMask A b from completion_bits A] using info b c
    have integrated := MemoryBudget.mean_le hl (fun b => MemoryBudget.mean_le ht (point b))
    change RegularMasks.joint l t (fun b c => (R b c).information) ≤
      RegularMasks.joint l t (fun b _ => bound b) at integrated
    rwa [IntegratedRecovery.joint_first] at integrated
  · have rows (b c : Mask) : (∑ j, ∑ i, (R b c).error j i) =
        ∑ i, if joinMask (bits (C b)) c i then 0 else err b c i := by
      simp_rw [readout b c]
      dsimp only [err, mask]
      rw [completion_bits A b]
      exact sum_rows A b c (fun i => residualRejection (output A Y ρ (joinMask (coreMask A b) c)) (L b i) (k/p))
    change RegularMasks.joint l t (fun b c => ∑ j, ∑ i, (R b c).error j i) / ((n*m:ℕ):ℝ) = _
    simp_rw [rows]
    rfl

end Nonadditivity.DeterministicEntropy.Physical
