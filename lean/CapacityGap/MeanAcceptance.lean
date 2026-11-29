import CapacityGap.Affinity

/-! Averaged finite-query acceptance, with constants uniform in all quantum dimensions. -/
noncomputable section
namespace Nonadditivity.MeanAcceptance
open Affinity Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {I : Type*} [Fintype I]

/-- Jensen for the square-root penalty in gentle measurement, including
zero-rejection outcomes and zero-mass queries. -/
theorem sqrt_mean (w δ : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i≤1)
    (hδ : ∀ i,0 ≤ δ i) : (∑ i,w i*Real.sqrt (δ i)) ≤ Real.sqrt (∑ i,w i*δ i) := by
  let m := ∑ i,w i*Real.sqrt (δ i)
  have var := Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_nonneg (hw i) (sq_nonneg (Real.sqrt (δ i)-m))
  have terms (i : I) : w i*(Real.sqrt (δ i)-m)^2 = w i*δ i - (w i*Real.sqrt (δ i))*(2*m) + w i*m^2 := by
    rw [sub_sq',Real.sq_sqrt (hδ i)]
    ring
  simp only [terms,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul] at var
  apply Real.le_sqrt_of_sq_le
  change m^2≤_
  change 0 ≤ _ - m*(2*m) + (∑ i,w i)*m^2 at var
  linarith only [var,mul_le_mul_of_nonneg_right hs (sq_nonneg m)]

/-- The accepted mass of the true commutator-shift test satisfies the
exponential bound for the mean enlarged divergence; the old rejection
enters only through its mean square-root penalty. -/
theorem rejection (w D δ acc : I → ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1) (k : ℝ) (hk : 0 ≤ k)
    (hδ : ∀ i,0 ≤ δ i) (h : ∀ i,k*(Real.exp (-D i)-4*Real.sqrt (δ i)) ≤ acc i) :
    (∑ i,w i*(1-acc i)) ≤ 1-k*Real.exp (-(∑ i,w i*D i)) + 4*k*Real.sqrt (∑ i,w i*δ i) := by
  have he := convexOn_exp.map_sum_le (t:=Finset.univ) (p:=fun i => -D i) (w:=w)
    (fun i _ => hw i) hs (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,mul_neg,Finset.sum_neg_distrib] at he
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  have term (i : I) : w i*(k*(Real.exp (-D i)-4*Real.sqrt (δ i))) =
    k*(w i*Real.exp (-D i))-(4*k)*(w i*Real.sqrt (δ i)) := by ring
  simp only [term,Finset.sum_sub_distrib,←Finset.mul_sum] at hh
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hs]
  linarith only [hh,mul_le_mul_of_nonneg_left he hk,
    mul_le_mul_of_nonneg_left (sqrt_mean w δ hw hs.le hδ) (show 0≤4*k by positivity)]

/-- This family can change quantum dimension between queries; its
acceptance factors may already include the normalization p/(h exp ω). -/
theorem physical {d : I → Type*} [∀ i,Fintype (d i)] [∀ i,DecidableEq (d i)]
    (w acc : I → ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1) (k : ℝ) (hk : 0 ≤ k)
    (a b : ∀ i, DensityMatrix (d i)) (P : ∀ i, Mat (d i)) (K : I → ℝ)
    (hd : ∀ i,(a i).matrix ≤ K i • (b i).matrix) (hP : ∀ i,0 ≤ P i ∧ P i ≤ 1)
    (hacc : ∀ i,k*(P i*CFC.sqrt (b i).matrix*P i*CFC.sqrt (b i).matrix).trace.re = acc i) :
    (∑ i,w i*(1-acc i)) ≤ 1-k*Real.exp (-(∑ i,w i*relativeEntropy (a i) (b i))) +
      4*k*Real.sqrt (∑ i,w i*(1-((a i).matrix*P i).trace.re)) := by
  apply rejection w _ _ acc hw hs k hk
  · intro i
    have h := Affinity.trace_mono _ (a i).positive (hP i).2
    simpa only [Matrix.mul_one,(a i).normalized,Complex.one_re,sub_nonneg] using h
  · intro i
    rw [←hacc i]
    exact mul_le_mul_of_nonneg_left (effect_affinity _ _ _ (hd i) (hP i).1 (hP i).2) hk

/-- The tangent form applies to the paper's unnormalized query measure.
Its mass may vanish. The divergence term is exactly the centered sum
estimated by the enlarged-mask derivative. -/
theorem subprobability (w D δ acc : I → ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i≤1)
    (θ ω : ℝ) (hδ : ∀ i,0≤δ i)
    (h : ∀ i,Real.exp (θ-ω)*(Real.exp (-D i)-4*Real.sqrt (δ i)) ≤ acc i) :
    (∑ i,w i*(1-acc i)) ≤ (1-Real.exp (-ω))*(∑ i,w i) +
      Real.exp (-ω)*(∑ i,w i*(D i-θ)) + 4*Real.exp (θ-ω)*Real.sqrt (∑ i,w i*δ i) := by
  have each (i : I) : 1-acc i ≤ (1-Real.exp (-ω)) + Real.exp (-ω)*(D i-θ) +
      (4*Real.exp (θ-ω))*Real.sqrt (δ i) := by
    have tangent := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (θ-D i)) (Real.exp_pos (-ω)).le
    have eq : Real.exp (-ω)*Real.exp (θ-D i) = Real.exp (θ-ω)*Real.exp (-D i) := by
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      ring
    rw [eq] at tangent
    linarith only [h i,tangent]
  have total := Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (each i) (hw i)
  let A := Real.exp (-ω)
  let K := Real.exp (θ-ω)
  have terms (i : I) : w i*((1-A)+A*(D i-θ)+4*K*Real.sqrt (δ i)) =
      (1-A)*w i + A*(w i*(D i-θ)) + (4*K)*(w i*Real.sqrt (δ i)) := by ring
  change _ ≤ ∑ i,w i*((1-A)+A*(D i-θ)+4*K*Real.sqrt (δ i)) at total
  simp only [terms,Finset.sum_add_distrib,← Finset.mul_sum] at total
  apply total.trans
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (sqrt_mean w δ hw hs hδ) (by positivity)

/-- The unnormalized eligible-row estimate for arbitrary physical queries;
k is the old test's packing coefficient and the trace identity is the one
produced by the single-coordinate Fourier test. -/
theorem physical_subprobability {d : I → Type*} [∀ i,Fintype (d i)] [∀ i,DecidableEq (d i)]
    (w acc δ : I → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i≤1) (θ ω k : ℝ)
    (hk : k=Real.exp (ω-θ)) (a b : ∀ i,DensityMatrix (d i)) (P : ∀ i,Mat (d i)) (K : I → ℝ)
    (hd : ∀ i,(a i).matrix ≤ K i • (b i).matrix) (hP : ∀ i,0 ≤ P i ∧ P i ≤ 1)
    (hδ : ∀ i,δ i=1-((a i).matrix*P i).trace.re)
    (hacc : ∀ i,k*acc i=(P i*CFC.sqrt (b i).matrix*P i*CFC.sqrt (b i).matrix).trace.re) :
    (∑ i,w i*(1-acc i)) ≤ (1-Real.exp (-ω))*(∑ i,w i) +
      Real.exp (-ω)*(∑ i,w i*(relativeEntropy (a i) (b i)-θ)) +
      4*Real.exp (θ-ω)*Real.sqrt (∑ i,w i*δ i) := by
  apply subprobability w _ δ acc hw hs θ ω
  · intro i
    have h := Affinity.trace_mono _ (a i).positive (hP i).2
    simpa only [hδ,Matrix.mul_one,(a i).normalized,Complex.one_re,sub_nonneg] using h
  · intro i
    have h := effect_affinity _ _ _ (hd i) (hP i).1 (hP i).2
    rw [←hδ,←hacc] at h
    have r := mul_le_mul_of_nonneg_left h (Real.exp_pos (θ-ω)).le
    rwa [←mul_assoc,hk,←Real.exp_add,show (θ-ω)+(ω-θ)=0 by ring,Real.exp_zero,one_mul] at r

end Nonadditivity.MeanAcceptance
