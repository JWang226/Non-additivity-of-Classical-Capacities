import CapacityGap.DilationMoment
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The Holevo converse for a public multiplier and a hidden interval sample. -/

noncomputable section
namespace Nonadditivity.Dilation

open Channels Entropy
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]

/-- After conditioning on a multiplier, the hidden symbol is uniform on its
reported interval of \(h\) field elements. -/
private def supportFlag (hhp : h ≤ p) (a : (ZMod p)ˣ) : SubsetCapacity.Flag p h :=
  ⟨symbols hhp a, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_symbols hhp a⟩⟩

private theorem support_coefficient (hhp : h ≤ p) (a : (ZMod p)ˣ) (v : ZMod p) :
    ListMoment.coefficient h (supportFlag hhp a).val v = coefficient h a v := by
  simp [ListMoment.coefficient, supportFlag, symbols, symbolEmbedding, coefficient]

/-- The conjugated physical channel has the entropy of the unconjugated
channel on the conjugate input. The equivalence enumerates the actual
interval with the sender's hidden index. -/
private theorem conditional_entropy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty d]
    (hh : 0 < h) (hhp : h ≤ p) (A : ι → (ZMod p)ˣ)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) (ρ : DensityMatrix d) :
    letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
    ((KrausChannel.uniformUnitary (fun r : ι → Fin h =>
      BellOutput.conjugateUnitary (U (word A r)))).output ρ).vonNeumann =
      ((SubsetCapacity.conditional hh (fun i => supportFlag hhp (A i)) U).output ρ.conjugate).vonNeumann := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  let L := fun i => supportFlag hhp (A i)
  let E : (ι → Fin h) ≃ SubsetCapacity.Noise L := Equiv.piCongrRight fun i => symbolEquiv hhp (A i)
  let S := KrausChannel.uniformUnitary (fun r : ι → Fin h => BellOutput.conjugateUnitary (U (word A r)))
  let T := (SubsetCapacity.conditional hh L U).conjugate
  have same (r : ι → Fin h) : S.kraus r = T.kraus (E r) := by
    ext i j : 1
    change (Real.sqrt (1 / (Fintype.card (ι → Fin h) : ℝ)) : ℂ) * star ((U (word A r) : Matrix d d ℂ) i j) =
      star ((Real.sqrt (1 / (Fintype.card (SubsetCapacity.Noise L) : ℝ)) : ℂ) *
        ((U (fun k => ((E r) k).val) : Matrix d d ℂ) i j))
    rw [← Fintype.card_congr E, star_mul', Complex.star_def, Complex.conj_ofReal]
    rfl
  have eq : S.output ρ = T.output ρ :=
    DensityMatrix.ext (KrausChannel.map_eq_of_kraus_equiv T S E.symm same ρ.matrix)
  change (S.output ρ).vonNeumann = _
  rw [eq]
  exact KrausChannel.conjugate_output_entropy_all _ _

/-- Jensen's inequality converts a mean normalized purity estimate for any
uniformly flagged ensemble into an upper bound on its mean entropy deficit. -/
private theorem mean_deficit {F : Type*} [Fintype F] [Nonempty F] [Nonempty d]
    (σ : F → DensityMatrix d) (R : ℝ)
    (purity : (∑ a, (Fintype.card d : ℝ) * (σ a).purity / (Fintype.card F : ℝ)) ≤ Real.exp R) :
    (∑ a, (Real.log (Fintype.card d) - (σ a).vonNeumann) / (Fintype.card F : ℝ)) ≤ R := by
  let w := SubsetCapacity.prob F
  let P (a : F) := (Fintype.card d : ℝ) * (σ a).purity
  have hw (a : F) : 0 < w a := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hp (a : F) : 0 < P a := mul_pos hd (σ a).purity_pos
  have bound : (∑ a, w a * P a) ≤ Real.exp R := by
    simpa only [w, P, SubsetCapacity.prob, div_eq_inv_mul] using purity
  have jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := P)
    (fun a _ => (hw a).le) (SubsetCapacity.prob_sum F) (fun a _ => hp a)
  calc
    _ ≤ ∑ a, w a * Real.log (P a) := by
      apply Finset.sum_le_sum
      intro a _
      rw [div_eq_inv_mul, show Real.log (P a) = _ from Real.log_mul hd.ne' (σ a).purity_pos.ne']
      exact mul_le_mul_of_nonneg_left (by linarith only [(σ a).vonNeumann_ge_neg_log_purity]) (hw a).le
    _ ≤ Real.log (∑ a, w a * P a) := jensen
    _ ≤ R := (Real.log_le_iff_le_exp (Finset.sum_pos (fun a _ => mul_pos (hw a) (hp a))
      Finset.univ_nonempty)).2 bound

/-- One system, of arbitrary total coordinate count, obeys the dilation
converse under its weighted Weyl moment bound. -/
theorem partner_holevo [Nonempty d] (hh : 0 < h) (hhp : h ≤ p)
    (S : PhysicalSprinkling.System p N d) (R : ℝ) (rad : ∀ ρ : DensityMatrix d,
      let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
      (∑ v, u ^ (Finset.univ.filter (fun i => v i ≠ 0)).card *
        Complex.normSq (ρ.matrix * S.W v).trace) ≤ Real.exp R) :
    (partner hh S.U).holevo ≤ R := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  apply SubsetCapacity.pair_holevo _ R
  intro ρ
  simp_rw [conditional_entropy hh hhp]
  let L (A : Fin N → (ZMod p)ˣ) := fun i => supportFlag hhp (A i)
  let σ := fun A => (SubsetCapacity.conditional hh (L A) S.U).output ρ.conjugate
  apply mean_deficit σ R
  have physical (A v) : ((σ A).matrix * S.W v).trace =
      (∏ i, coefficient h (A i) (v i)) * (ρ.conjugate.matrix * S.W v).trace := by
    simpa only [σ, KrausChannel.output_matrix, L, support_coefficient] using
      SubsetCapacity.action hh (L A) S.U S.W S.conj ρ.conjugate.matrix v
  have equality := expected_normalized_purity hh hhp S.W S.card S.orth ρ.conjugate σ physical
  simpa only [Fintype.card_fun, Nat.cast_pow] using equality.le.trans (rad ρ.conjugate)

end Nonadditivity.Dilation
