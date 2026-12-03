import CapacityGap.SMUniformRowsDepth
import CapacityGap.SMUniformRowsGain

/-! The independent-row argument for words uniform on a finite subset. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d] {p q B b : ℕ}

/-- SM Lemma S21, Step 2. The quantum system, tests, and set of words are
fixed throughout the independent row draws. Only the uniformity of the word
law on this set is used. -/
theorem uniform_support_information (hp : 1 < p) (hq : 0 < q) (hB : 0 < B)
    (hbig : 10^8 ≤ Real.log p) (cardY : Fintype.card Y = p) (words : Fintype.card X ≤ p^b)
    (f : Fin q → X → Y) (recovers : NonadditiveList.Recovers f p B)
    (ρ : X → DensityMatrix d) (E : Fin q → Y → Matrix d d ℂ)
    (lo : ∀ i y, 0 ≤ E i y) (hi : ∀ i y, E i y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (smallH : Real.log H ≤ Real.log p/2)
    (pack : ∀ i, ∑ y, E i y ≤ H • (1 : Matrix d d ℂ)) (s : Finset X) (hs : s.Nonempty) :
    (32/100:ℝ)*(Real.log s.card - Real.log (B:ℝ) - Real.log p)
       - ((b:ℝ)*Real.log p/q) * (∑ x, Bell.uniformOn s x *
         (∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re))) ≤
      (DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
        - ∑ x, Bell.uniformOn s x*(ρ x).vonNeumann := by
  let L := Real.log p
  let cost (x : X) := (L/q)*(∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re))
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hp.le)
  have costpos (x : X) : 0 ≤ cost x := by
    apply mul_nonneg (div_nonneg hL (Nat.cast_nonneg _))
    apply Finset.sum_nonneg
    intro i _
    apply sub_nonneg.mpr
    simpa only [Matrix.mul_one, (ρ x).normalized, Complex.one_re] using
      Affinity.trace_mono _ (ρ x).positive (hi i (f i x))
  obtain ⟨ℓ,hb,rangeLog,depth⟩ := query_depth hp hB hs.card_pos ((Finset.card_le_univ s).trans words)
  have bound := independent_transcript_gain hp hq hB hbig cardY f recovers ρ E lo hi H hH
    smallH pack s hs ℓ depth
  let χ := (DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
        - ∑ x, Bell.uniformOn s x*(ρ x).vonNeumann
  rw [fiberInformation_uniform ρ s hs] at bound
  change (ℓ:ℝ)*((s.card:ℝ)*((32/100:ℝ)*L) - ∑ x ∈ s, cost x) ≤ s.card*χ at bound
  have sc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have charge : (∑ x ∈ s, cost x) = s.card * (∑ x, Bell.uniformOn s x * cost x) := by
    rw [uniform_average,mul_div_cancel₀ _ sc.ne']
  rw [charge] at bound
  have step : (32/100:ℝ)*(ℓ*L) - ℓ*(∑ x, Bell.uniformOn s x * cost x) ≤ χ := by
    apply (mul_le_mul_iff_of_pos_left sc).mp
    linarith only [bound]
  have posmean := Finset.sum_nonneg (s:=univ) (fun x _ => mul_nonneg (uniform_nonneg s x) (costpos x))
  have bcost := mul_le_mul_of_nonneg_right (show (ℓ:ℝ) ≤ b by exact_mod_cast hb) posmean
  have replace : (32/100:ℝ)*(Real.log s.card - Real.log (B:ℝ) - L) -
      b*(∑ x, Bell.uniformOn s x * cost x) ≤ χ := by
    linarith only [rangeLog,step,bcost]
  have mean : (∑ x, Bell.uniformOn s x * cost x) =
      (L/q) * ∑ x, Bell.uniformOn s x * (∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by dsimp [cost]; ring
  rw [mean] at replace
  simpa only [L, mul_div_assoc, mul_assoc] using replace

end Nonadditivity.SMUniformRows
