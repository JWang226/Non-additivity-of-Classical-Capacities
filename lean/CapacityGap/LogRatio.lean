import CapacityGap.FineWindow
import Mathlib.Analysis.Convex.Slope

/-! Quantitative spectral concentration from the order-two collision shortfall. -/
noncomputable section
namespace Nonadditivity.FineWindow
open Affinity Entropy
open scoped Matrix MatrixOrder
/-- Uniform linear control of the absolute log ratio outside any band of
width δ. Thus a small Jensen remainder controls the first absolute moment. -/
theorem abs_le_exp_remainder (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |x| ≤ δ + C*(Real.exp x-1-x) := by
  let g (x : ℝ) := Real.exp x-1-x
  let c := min (g δ / δ) (g (-δ) / δ)
  have hgp (x : ℝ) (hx : x ≠ 0) : 0 < g x := by
    dsimp [g]
    linarith only [Real.add_one_lt_exp hx]
  have hc : 0 < c := lt_min (div_pos (hgp δ hδ.ne') hδ)
    (div_pos (hgp (-δ) (neg_ne_zero.mpr hδ.ne')) hδ)
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro x
  have hg : 0 ≤ g x := by dsimp [g]; linarith only [Real.add_one_le_exp x]
  change |x| ≤ δ + c⁻¹ * g x
  by_cases h : |x| ≤ δ
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hc.le) hg))
  have hxδ := lt_of_not_ge h
  have hmul : c * |x| ≤ g x := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx] at hxδ ⊢
      have hpos := hδ.trans hxδ
      have hs := convexOn_exp.secant_mono (Set.mem_univ 0) (Set.mem_univ δ) (Set.mem_univ x)
        hδ.ne' hpos.ne' hxδ.le
      simp only [Real.exp_zero, sub_zero] at hs
      have hcross := (div_le_div_iff₀ hδ hpos).mp hs
      have hcδ := (le_div_iff₀ hδ).mp (min_le_left (g δ / δ) (g (-δ) / δ))
      change c*δ ≤ g δ at hcδ
      dsimp only [g] at hcδ ⊢
      apply (le_of_mul_le_mul_right _ hδ)
      nlinarith only [hcross, mul_le_mul_of_nonneg_right hcδ hx]
    · have hx' := lt_of_not_ge hx
      rw [abs_of_neg hx'] at hxδ ⊢
      have hy : x ≤ -δ := by linarith
      have hs := convexOn_exp.secant_mono (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ (-δ))
        hx'.ne (neg_ne_zero.mpr hδ.ne') hy
      simp only [Real.exp_zero, sub_zero, div_neg] at hs
      have hs' : (1-Real.exp (-δ))/δ ≥ (1-Real.exp x)/(-x) := by
        simpa only [div_neg, ← neg_div, neg_sub] using hs
      have hcross := (div_le_div_iff₀ (neg_pos.mpr hx') hδ).mp hs'
      have hcδ := (le_div_iff₀ hδ).mp (min_le_right (g δ / δ) (g (-δ) / δ))
      change c*δ ≤ g (-δ) at hcδ
      dsimp only [g] at hcδ ⊢
      apply (le_of_mul_le_mul_right _ hδ)
      nlinarith only [hcross, mul_le_mul_of_nonneg_right hcδ (neg_nonneg.mpr hx'.le)]
  have hdiv : |x| ≤ g x / c := (le_div_iff₀ hc).mpr (mul_comm |x| c ▸ hmul)
  rw [inv_mul_eq_div]
  linarith

universe u v
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Mean log-eigenvalue mismatch in nats for the actual spectral pair law. -/
def logRatioLoss (a b : DensityMatrix d) (K : ℝ) : ℝ :=
  ∑ i, ∑ j, (a.weights i * mix (basis a) (basis b) i j) * |Real.log (a.weights i/K)-Real.log (b.weights j)|

/-- Near equality of the mean half-moment bound forces a small expected
absolute log ratio, with a coercivity constant depending only on δ.
All averages below are computed from the physical eigenbases. -/
theorem spectral_log_loss (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ {d : Type u} [Fintype d] [DecidableEq d] (a b : DensityMatrix d) (K : ℝ) (_ : 0 < K) {M : ℝ}, a.matrix ≤ M • b.matrix →
      logRatioLoss a b K ≤ 2*δ + 2*C*(Real.exp (-Real.log K/2)*Real.sqrt (collision a b) - 1 -
        (relativeEntropy a b-Real.log K)/2) := by
  obtain ⟨C, hC, h⟩ := abs_le_exp_remainder δ hδ
  refine ⟨C, hC, ?_⟩
  intro d _ _ a b K hK M hd
  let μ (r : d × d) := a.weights r.1 * mix (basis a) (basis b) r.1 r.2
  let v (r : d × d) := Real.log (a.weights r.1)-Real.log (b.weights r.2)
  let x (r : d × d) := (v r - Real.log K)/2
  let F := Real.exp (-Real.log K/2)
  have hμ (r : d×d) : 0 ≤ μ r := mul_nonneg (a.weights_nonneg r.1) (Complex.normSq_nonneg _)
  have hsum : ∑ r, μ r = 1 := by simp only [Fintype.sum_prod_type, μ, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]
  have he : (∑ r, μ r * Real.exp (x r)) = F * halfMoment a b := by
    have ht : halfMoment a b = ∑ r, μ r * Real.exp (v r/2) := by rw [Fintype.sum_prod_type]; rfl
    rw [ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [show x r = -Real.log K/2 + v r/2 by dsimp [x]; ring, Real.exp_add]
    change μ r * (F * Real.exp (v r / 2)) = F * (μ r * Real.exp (v r / 2))
    ring
  have hm : (∑ r, μ r * x r) = (relativeEntropy a b - Real.log K)/2 := by
    calc
      _ = ∑ r, (μ r*v r - μ r*Real.log K)/2 := by
        apply Finset.sum_congr rfl
        intro r _
        dsimp [x]
        ring
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
          relativeEntropy_pairs, Fintype.sum_prod_type]
  have ha : logRatioLoss a b K = 2 * ∑ r, μ r*|x r| := by
    rw [logRatioLoss, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : a.weights i = 0
    · simp [μ, hi]
    rw [Real.log_div hi hK.ne']
    dsimp [x, μ, v]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show Real.log (a.weights i) - Real.log K - Real.log (b.weights j) =
      (Real.log (a.weights i) - Real.log (b.weights j) - Real.log K) by ring]
    ring
  have hagg := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    mul_le_mul_of_nonneg_left (h (x r)) (hμ r))
  have hexpand : (∑ r, μ r*(δ+C*(Real.exp (x r)-1-x r))) =
      δ+C*(F*halfMoment a b-1-(relativeEntropy a b - Real.log K)/2) := by
    calc
      _ = ∑ r, (μ r*δ+C*(μ r*Real.exp (x r) - μ r - μ r*x r)) := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, he, hm, one_mul]
  rw [hexpand] at hagg
  have hcollision := mul_le_mul_of_nonneg_left (positive_half_collision a b hd) (Real.exp_pos (-Real.log K/2)).le
  rw [ha]
  change _ ≤ 2*δ+2*C*(F*Real.sqrt (collision a b)-1-(relativeEntropy a b-Real.log K)/2)
  nlinarith only [hagg, mul_le_mul_of_nonneg_left hcollision hC.le]

/-- Direct equality-case bound from the collision/slope slack. This uses
the scalar 2√u ≤ u+1 and requires no uniform upper bound on the collision. -/
theorem log_loss_from_gap (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ {d : Type u} [Fintype d] [DecidableEq d] (a b : DensityMatrix d) (K : ℝ) (_ : 0 < K) {M : ℝ}, a.matrix ≤ M • b.matrix →
      logRatioLoss a b K ≤ 2*δ + C*(collision a b/K-1-(relativeEntropy a b-Real.log K)) := by
  obtain ⟨C,hC,h⟩ := spectral_log_loss δ hδ
  refine ⟨C,hC,?_⟩
  intro d _ _ a b K hK M hdom
  have hh := h a b K hK hdom
  let F := Real.exp (-Real.log K/2)
  let G := collision a b
  let z := F*Real.sqrt G
  have hp : 0 < Real.sqrt G :=
    lt_of_lt_of_le (Real.exp_pos _) ((positive_half_jensen a b).trans (positive_half_collision a b hdom))
  have hF : F = (Real.sqrt K)⁻¹ := by
    dsimp [F]
    rw [Real.exp_half, Real.exp_neg, Real.exp_log hK, Real.sqrt_inv]
  have hz : z^2 = G/K := by
    dsimp only [z]
    rw [mul_pow, hF, inv_pow, Real.sq_sqrt hK.le, Real.sq_sqrt (Real.sqrt_pos.mp hp).le]
    ring
  have ham : 2*z ≤ G/K + 1 := by nlinarith only [hz, sq_nonneg (z-1)]
  change logRatioLoss a b K ≤ 2*δ+2*C*(z-1-(relativeEntropy a b-Real.log K)/2) at hh
  change _ ≤ 2*δ+C*(G/K-1-(relativeEntropy a b-Real.log K))
  nlinarith only [hh, mul_le_mul_of_nonneg_left ham hC.le]

/-- The two numerical shortfalls in a finite collection control the mean
log-eigenvalue mismatch even when its members have different dimensions. -/
theorem mean_loss_from_gap (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type v} [Fintype I] (d : I → Type u) [∀ i, Fintype (d i)]
      [∀ i, DecidableEq (d i)] (a b : ∀ i, DensityMatrix (d i)) (w : I → ℝ)
      (_ : ∀ i, 0 ≤ w i) (_ : ∑ i, w i ≤ 1) (K : ℝ) (_ : 0 < K)
      (M : I → ℝ) (_ : ∀ i, (a i).matrix ≤ M i • (b i).matrix),
      (∑ i, w i * logRatioLoss (a i) (b i) K) ≤ 2*δ +
        C*((∑ i, w i*(collision (a i) (b i)/K-1)) -
          (∑ i, w i*(relativeEntropy (a i) (b i)-Real.log K))) := by
  obtain ⟨C,hC,h⟩ := log_loss_from_gap δ hδ
  refine ⟨C,hC,?_⟩
  intro I _ d _ _ a b w hw hs K hK M hdom
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h (a i) (b i) K hK (hdom i)) (hw i))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    mul_left_comm (w _) C, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib] at total ⊢
  linarith only [total, mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*δ by positivity)]

/-- A simultaneous limit statement: the constant is fixed before the index,
the number of queries, and every matrix dimension. Query weights may have
total mass below one, as in the paper's 1/N-normalized bracket. -/
theorem mean_loss_vanish {A : Type*} (F : Filter A)
    (I : A → Type v) [∀ n, Fintype (I n)] (d : (n : A) → I n → Type u)
    [∀ n i, Fintype (d n i)] [∀ n i, DecidableEq (d n i)]
    (a b : ∀ n i, DensityMatrix (d n i)) (w : ∀ n, I n → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) (hs : ∀ n, ∑ i, w n i ≤ 1) (K : ℝ) (hK : 0 < K)
    (M : ∀ n, I n → ℝ) (hd : ∀ n i, (a n i).matrix ≤ M n i • (b n i).matrix)
    (hgap : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F,
      (∑ i, w n i*(collision (a n i) (b n i)/K-1)) -
        (∑ i, w n i*(relativeEntropy (a n i) (b n i)-Real.log K)) ≤ ε) :
    Filter.Tendsto (fun n => ∑ i, w n i * logRatioLoss (a n i) (b n i) K) F (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hC,h⟩ := mean_loss_from_gap (ε/8) (by positivity)
  have H := hgap (ε/(4*C)) (by positivity)
  filter_upwards [H] with n hn
  have hlocal := h (d n) (a n) (b n) (w n) (hw n) (hs n) K hK (M n) (hd n)
  have ht := (le_div_iff₀ (show 0 < 4*C by positivity)).mp hn
  have hloss (i : I n) : 0 ≤ logRatioLoss (a n i) (b n i) K :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg
      (mul_nonneg ((a n i).weights_nonneg j) (Complex.normSq_nonneg _)) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw n i) (hloss i))]
  nlinarith only [hlocal, ht, hε]

private theorem loss_bound_rewrite (a b : DensityMatrix d) (K σ : ℝ) :
    (∑ i, ∑ j, a.weights i * mix (basis a) (basis b) i j *
      (1+|Real.log (a.weights i/K)-Real.log (b.weights j)|/σ)) =
      1 + logRatioLoss a b K / σ := by
  have hp : ∑ i, ∑ j, a.weights i * mix (basis a) (basis b) i j = 1 := by
    simp only [← Finset.mul_sum, mix_row, mul_one, a.weights_sum]
  rw [logRatioLoss]
  simp only [mul_add, mul_one, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div, hp]

/-- A single width suffices throughout a weighted family of physical
queries. Each test is explicitly a sum of matched spectral windows, so
its inherited symmetries are retained. -/
theorem mean_window_test {I : Type*} [Fintype I] (d : I → Type u) [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (J : I → Type v) [∀ i, Fintype (J i)]
    (T : ∀ i, Channels.KrausChannel (d i) (d i) (J i)) (a : ∀ i, DensityMatrix (d i))
    (K σ : ℝ) (q : ℕ) (hK : 1 ≤ K) (hσ : 0 < σ) (hq : 0 < q)
    (hfix : ∀ i k, Commute ((T i).output (a i)).matrix ((T i).kraus k))
    {M : I → ℝ} (hdom : ∀ i, (a i).matrix ≤ M i • ((T i).output (a i)).matrix)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) :
    ∃ (n : I → ℕ) (τ υ : ∀ i, ℝ → Option (Fin (n i))),
      let P := fun i => binnedEffect (a i) ((T i).output (a i)) (τ i) (υ i)
      (∀ i, 0 ≤ P i ∧ P i ≤ 1 ∧ (T i).map (P i) ≤ (K⁻¹ * Real.exp (q*σ)) • (1 : Mat (d i))) ∧
      (∑ i, w i * (1-((a i).matrix*P i).trace.re)) ≤
        2/q + (2/(q*σ)) * ∑ i, w i * logRatioLoss (a i) ((T i).output (a i)) K := by
  choose n τ υ H using fun i => finite_log_window_test (T i) (a i) K σ q hK hσ hq (hfix i) (hdom i)
  refine ⟨n, τ, υ, fun i => ⟨(H i).1, (H i).2.1, (H i).2.2.1⟩, ?_⟩
  let P := fun i => binnedEffect (a i) ((T i).output (a i)) (τ i) (υ i)
  let loss := fun i => logRatioLoss (a i) ((T i).output (a i)) K
  have hQ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have each (i : I) : 1-((a i).matrix*P i).trace.re ≤ 2/q + (2/(q*σ))*loss i := by
    have h := (H i).2.2.2
    rw [loss_bound_rewrite] at h
    apply h.trans_eq
    dsimp only [loss]
    ring
  have all := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (each i) (hw i)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm (w _) (2/(_*σ)),
    ← Finset.mul_sum] at all
  have hm : (∑ i, w i)*(2/q) ≤ 2/(q:ℝ) := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hs (show 0 ≤ 2/(q:ℝ) by positivity))
  exact all.trans (add_le_add hm le_rfl)

end Nonadditivity.FineWindow
