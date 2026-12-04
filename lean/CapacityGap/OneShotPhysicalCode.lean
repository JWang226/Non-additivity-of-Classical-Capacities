import CapacityGap.OneShotLinearCode
import CapacityGap.OneShotReadout
import CapacityGap.OneShotConcentration

/-! From the flagged Bell law to a maximal-error code for an actual
one-use basis measurement. The decoder takes the physical outcome,
including both classical records, and reports a message or an erasure. -/
noncomputable section
namespace Nonadditivity.OneShot
open DeterministicCatalogue ActualConsequences Operational Dilation
open scoped Classical Matrix

/-- A classical code obtained by restricting an actual quantum encoding and
postprocessing its measurement outcomes. -/
structure PhysicalCode {T : FiniteQuantumChannel} (s : BasisReadout T) (M : Type) where
  encode : M → s.Message
  decide : s.Outcome → Option M

/-- Conditional probability of a wrong answer (including an erasure), summed
with the Born probabilities of the channel output. -/
def PhysicalCode.error {T : FiniteQuantumChannel} {s : BasisReadout T} {M : Type}
    (code : PhysicalCode s M) (u : M) : ℝ :=
  ∑ o, s.law (code.encode u) o * (if code.decide o = some u then 0 else 1)

variable {p m : ℕ} [Fact p.Prime]

private def compatible (f : BellFlags p m) : Finset (Word p m) :=
  BellReadout.noiseSupport (bellErrors (Nat.sqrt_le_self p) f.2) f.1

private theorem compatible_nonempty (f : BellFlags p m) : (compatible f).Nonempty := by
  apply Fintype.piFinset_nonempty.mpr
  intro i
  split
  · apply Finset.card_pos.mp
    simpa [bellErrors] using Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  · exact Finset.univ_nonempty

private theorem compatible_fraction (f : BellFlags p m) :
    ((compatible f).card : ℝ) / (p : ℝ)^m = ((Nat.sqrt p : ℝ) / p) ^ retained f.1 := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [compatible, BellReadout.noiseSupport, Fintype.card_piFinset, Nat.cast_prod]
  have denom : (p : ℝ)^m = ∏ _i : Fin m, (p : ℝ) := by simp
  rw [denom, ← Finset.prod_div_distrib]
  calc
    _ = ∏ i, if f.1 i then (Nat.sqrt p : ℝ) / p else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      cases f.1 i <;> simp [bellErrors, hp]
    _ = _ := by rw [← Finset.prod_filter]; simp [retained, div_pow]

private def mass (l : ℝ) (f : BellFlags p m) (z : Word p m) : ℝ :=
  BellReadout.maskMass l f.1 * SubsetCapacity.prob _ f.2 * Bell.uniformOn (compatible f) z

private theorem sum_mass (l : ℝ) (f : BellFlags p m) :
    ∑ z, mass l f z = BellReadout.maskMass l f.1 * SubsetCapacity.prob _ f.2 := by
  simp [mass, ← Finset.mul_sum, Bell.uniform_sums_one _ (compatible_nonempty f)]

/-- Every Bell coordinate chart admits a code whose error for *each* message
is controlled by the same finite sum over the physical mask law. -/
theorem exists_physical_code {T : FiniteQuantumChannel} {s : BasisReadout T} {l : ℝ}
    (C : BellCoordinates (p := p) s m l) (lo : 0 ≤ l) (hi : l ≤ 1) (j : ℕ) :
    ∃ code : PhysicalCode s (Word p j), ∀ u, code.error u ≤
      ∑ b : Fin m → Bool, BellReadout.maskMass l b *
        min 1 (((p ^ j - 1 : ℕ) : ℝ) * ((Nat.sqrt p : ℝ) / p) ^ retained b) := by
  have nonneg (f : BellFlags p m) (z : Word p m) : 0 ≤ mass l f z := by
    have hb : 0 ≤ BellReadout.maskMass l f.1 :=
      Finset.prod_nonneg (fun i _ => by split <;> linarith)
    have ha : 0 ≤ SubsetCapacity.prob _ f.2 := by unfold SubsetCapacity.prob; positivity
    unfold mass Bell.uniformOn
    split <;> positivity
  have supported (f : BellFlags p m) (z : Word p m) (hz : z ∉ compatible f) : mass l f z = 0 := by
    simp [mass, Bell.uniformOn, hz]
  obtain ⟨G, bound⟩ := exists_linear_code (j := j) compatible (mass l) nonneg supported
  let code : PhysicalCode s (Word p j) := {
    encode := fun u => C.input (G *ᵥ u)
    decide := fun o => let (f, a) := C.outcome.symm o; decode (compatible f) G a }
  refine ⟨code, fun u => ?_⟩
  have measured : code.error u = error compatible (mass l) G u := by
    unfold PhysicalCode.error
    rw [← Equiv.sum_comp C.outcome, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Equiv.sum_comp (Equiv.addLeft (G *ᵥ u))]
    apply Finset.sum_congr rfl
    intro z _
    simp [code, C.law, mass, compatible, readoutLaw]
  rw [measured]
  refine (bound u).trans_eq ?_
  let h (b : Fin m → Bool) := min 1 (((p ^ j - 1 : ℕ) : ℝ) * ((Nat.sqrt p : ℝ) / p) ^ retained b)
  change (∑ f : BellFlags p m, (∑ z, mass l f z) * _) = ∑ b, BellReadout.maskMass l b * h b
  simp_rw [sum_mass, mul_div_assoc, compatible_fraction]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have law : (∑ A : Fin m → (ZMod p)ˣ, SubsetCapacity.prob _ A) = 1 := by
    simp [SubsetCapacity.prob]
  change (∑ A, (BellReadout.maskMass l b * SubsetCapacity.prob _ A) * h b) = _
  rw [← Finset.sum_mul, ← Finset.mul_sum, law, mul_one]

end Nonadditivity.OneShot
