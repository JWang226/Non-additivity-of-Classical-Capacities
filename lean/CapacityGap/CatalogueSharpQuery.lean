import CapacityGap.MaskEffectInclusion
import CapacityGap.SMFiniteOmittedLaw
import CapacityGap.QueryLaw

/-! Normalized sampling of residual rows in a product of different good blocks. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Affinity Entropy Channels PhysicalSprinkling MaskDerivative SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Averaging the two-factor bound keeps both expectations on the same law. -/
theorem sharp_query_jensen {ι : Type*} [Fintype ι]
    (w D δ err : ι → ℝ) {a q κ : ℝ} (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i=1)
    (point : ∀ i, Real.exp (-D i - a*δ i) - q ≤ κ*(1-err i)) :
    Real.exp (-(∑ i, w i*D i) - a*(∑ i, w i*δ i)) - q ≤ κ*(1-∑ i, w i*err i) := by
  have exp := convexOn_exp.map_sum_le (t:=univ) (p:=fun i => -D i - a*δ i) (w:=w)
    (fun i _ => hw i) mass (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib,
    mul_left_comm (w _) a,←mul_sum] at exp
  have total := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (point i) (hw i)
  simp only [mul_left_comm (w _) κ,←mul_sum,mul_sub,mul_one,sum_sub_distrib,←sum_mul,mass,one_mul] at total
  simpa only [mul_sub,mul_one] using (sub_le_sub_right exp q).trans total

variable {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin N → Bool

omit [Nonempty d] in
/-- A fixed observable has the same expectation before and after the mask twirl. -/
theorem fixed_expectation (P : System p N d) (ρ : DensityMatrix d) (T : Mask) (E : Mat d)
    (fixed : (MaskAction.conditionalChannel T P.U).map E = E) :
    ((state P ρ T).matrix*E).trace = (ρ.matrix*E).trace := by
  let A (z : Fin N → ZMod p) := P.U (MaskAction.erase T z)
  have add (y z : Fin N → ZMod p) : MaskAction.erase T (y+z) = MaskAction.erase T y + MaskAction.erase T z := by
    ext i; cases h : T i <;> simp [MaskAction.erase,h]
  have act (y z : Fin N → ZMod p) (X : Mat d) :
      Collision.translate A y (Collision.translate A z X) = Collision.translate A (y+z) X :=
    (Collision.translate_add P.U P.mul _ _ _).trans (congrArg (fun q => Collision.translate P.U q X) (add y z).symm)
  have term (y : Fin N → ZMod p) :
      ((A y : Mat d)*ρ.matrix*(A y : Mat d)ᴴ*E).trace = (ρ.matrix*E).trace := by
    have inv := Collision.conjugate_average A act E y
    change (KrausChannel.uniformUnitary A).map E = E at fixed
    rw [fixed] at inv
    change (A y : Mat d)*E*(A y : Mat d)ᴴ = E at inv
    have unit : (A y : Mat d)ᴴ*(A y : Mat d)=1 := Unitary.coe_star_mul_self _
    have reverse : (A y : Mat d)ᴴ*E*(A y : Mat d) = E := by
      calc
        _ = (A y : Mat d)ᴴ*((A y : Mat d)*E*(A y : Mat d)ᴴ)*(A y : Mat d) := by rw [inv]
        _ = ((A y : Mat d)ᴴ*(A y : Mat d))*E*((A y : Mat d)ᴴ*(A y : Mat d)) := by noncomm_ring
        _ = _ := by rw [unit,Matrix.one_mul,Matrix.mul_one]
    calc
      _ = ((A y : Mat d)*(ρ.matrix*(A y : Mat d)ᴴ*E)).trace := by congr 1; noncomm_ring
      _ = (ρ.matrix*((A y : Mat d)ᴴ*E*(A y : Mat d))).trace := by rw [Matrix.trace_mul_comm]; congr 1; noncomm_ring
      _ = _ := by rw [reverse]
  change (((KrausChannel.uniformUnitary A).map ρ.matrix)*E).trace = _
  simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map, Matrix.sum_mul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,term,sum_const,card_univ,nsmul_eq_mul,
    one_div,Complex.ofReal_inv,Complex.ofReal_natCast,←mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α:=Fin N → ZMod p)),one_mul]

/-- Thinning eligible coordinates cannot increase the original total rejection.
The left hand side uses the actual masks of the heterogeneous trial. -/
theorem sharp_omitted_subset (C : Mask → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l t : ℝ} (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hn : 0<N) (hl1 : l<1)
    (o : Mask → Fin N → ℝ) (ho : ∀ b i, 0≤o b i) :
    average C l t (fun b _ i => o b i)/(N:ℝ) ≤
      (1-l)*∑ j, SMFiniteBin.omittedWeight l j * o j.1 j.2 := by
  let f (b : Mask) := ∑ i, if b i then 0 else o b i
  let g (b : Mask) := ∑ i, if i∈C b then 0 else o b i
  have less (b) : g b ≤ f b := by
    apply sum_le_sum
    intro i _
    cases hb : b i
    · by_cases h : i ∈ C b <;> simp [h,ho]
    · have h : i∈C b := inc b (by simp [sites,hb])
      simp [h]
  have posg (b) : 0≤g b := sum_nonneg fun i _ => by split_ifs <;> simp [ho]
  have mg : 0 ≤ mean g l := sum_nonneg fun b _ => mul_nonneg
    (prod_nonneg fun i _ => by cases b i <;> simp [bit,hl.1,sub_nonneg.mpr hl.2]) (posg b)
  have bnd : (1-t)*mean g l ≤ mean f l :=
    (mul_le_of_le_one_left mg (by linarith only [ht.1])).trans (MemoryBudget.mean_le hl less)
  rw [thinning]
  change (1-t)*mean g l/N ≤ _
  apply (div_le_div_of_nonneg_right bnd (Nat.cast_nonneg _)).trans_eq
  have each (b : Mask) (i : Fin N) : SMFiniteBin.omittedWeight l (b,i)*o b i =
      Tilt.maskMass l b * (if b i then 0 else o b i)/(N*(1-l)) := by
    cases hi : b i <;> simp [SMFiniteBin.omittedWeight,hi,div_mul_eq_mul_div]
  rw [Fintype.sum_prod_type]
  simp only [each,←sum_div,←mul_sum]
  change mean f l / (N:ℝ) = (1-l)*(mean f l/((N:ℝ)*(1-l)))
  field_simp [(Nat.cast_pos.mpr hn : (0:ℝ)<N).ne',(sub_pos.mpr hl1).ne']

end Nonadditivity.DeterministicEntropy.Physical
