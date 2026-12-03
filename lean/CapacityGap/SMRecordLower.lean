import CapacityGap.SMRegularBlocks
import CapacityGap.SMBlockInformation
import CapacityGap.SMPhysicalRowsTrial
import CapacityGap.NonadditiveFrameShortfall
import CapacityGap.NonadditiveListForms

/-! The SM's record lower bound on the actual Fourier ensemble. The same
conditional states and the same Born errors appear on both sides of the
per-mask estimate. Its excess terms vanish independently of blocklength. -/

noncomputable section
namespace Nonadditivity.SMPhysicalRows
open Finset Filter LocalChart SprinkledGeometry SprinkledRecovery SchurRectangle
open RegularMasks IntegratedRecovery
open scoped Classical Matrix MatrixOrder ComplexOrder Topology

variable {p m n B : ℕ} [Fact p.Prime]

private def perBlock (p m B : ℕ) : ℝ :=
  0.32*(Real.log (1+(m:ℝ)*Real.log p) + Real.log (B:ℝ) + Real.log p)

private theorem per_mask (A : RecoveryFrame p m) (hm : 0 < m)
    (Q : QualitativeParameters.Bounds p) (big : 10^8 ≤ Q.L) (hB : 0 < B)
    (lists : NonadditiveList.OnForm A.J B) (R : Assignment A n) (packed : R.Packed Q.root)
    (b c : Fin (n*m) → Bool) :
    let t := 15/Real.log (p:ℝ)
    let reg := SMRows.regularBlocks t A.C b c
    0.32*Entropy.shannon (R b c).prob -
      (n*perBlock p m B + regᶜ.card*(0.32*m*Real.log p)) -
      8*t*Real.log p*(∑ j, ∑ i, (R b c).error j i) ≤ (R b c).information := by
  intro t reg
  let added j := (positions (color A b c j) 1).card
  have hL : 0 < Real.log (p:ℝ) := by rw [← Q.L_eq]; linarith only [big]
  have ht : 0 < t := div_pos (by norm_num) hL
  have shape (j : Fin n) (hj : j ∈ reg) :
      (m:ℝ)/4 ≤ q A b c j ∧ (added j : ℝ) ≤ 2*t*m := (mem_filter.mp hj).2
  have positive (j : Fin n) (hj : j ∈ reg) : 0 < q A b c j := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (m:ℝ)/4) (shape j hj).1)
  have bound (j : Fin n) : added j ≤ m :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  have ratio (j : Fin n) (hj : j∈reg) : (added j : ℝ) ≤ 8*t*q A b c j := by
    linarith only [(shape j hj).2, mul_le_mul_of_nonneg_left (shape j hj).1 ht.le]
  have recovers (j : Fin n) (hj : j∈reg) :
      NonadditiveList.Recovers (fun i x => parity A b c j i x) p B := by
    have cols : (added j:ℝ)*Real.log p ≤ 200*m := by
      have bd := mul_le_mul_of_nonneg_right (shape j hj).2 hL.le
      have eq : 2*t*m*Real.log p = 30*m := by dsimp [t]; field_simp; ring
      rw [eq] at bd
      linarith only [bd,Nat.cast_nonneg (α:=ℝ) m]
    exact lists (color A b c j) (shape j hj).1 cols (invertible A b c j)
  have cap : 1 ≤ Q.root := by
    rw [Q.root_eq]
    exact_mod_cast Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  exact SMRows.block_information (Q.L_eq ▸ big) hB Q.root cap (Q.L_eq ▸ Q.log_root)
    added (q A b c) reg positive bound ratio ht.le (R b c).prob (R b c).prob_nonneg
    (R b c).unitMass (R b c).density (coordinate A b c) (separates A b c)
    (fun j i x => parity A b c j i x) (R b c).effect
    (fun j i y => ((packed b c).1 j i y).1) (fun j i y => ((packed b c).1 j i y).2)
    (fun j _ => (packed b c).2 j) recovers

/-- The finite normalized record lower bound. Every block incurs the
logarithmic overhead, while an irregular block can additionally lose its
entire entropy. The error coefficient is exactly 8t log p. -/
theorem record_lower (A : RecoveryFrame p m) (hm : 0 < m) (hn : 0 < n)
    (Q : QualitativeParameters.Bounds p) (big : 10^8 ≤ Q.L) (hB : 0 < B)
    (lists : NonadditiveList.OnForm A.J B) (R : Assignment A n) (packed : R.Packed Q.root) :
    let t := 15/Real.log (p:ℝ)
    let frac := joint Q.l t (fun b c : Fin (n*m) → Bool =>
      ((SMRows.regularBlocks t A.C b c)ᶜ.card : ℝ))/(n:ℝ)
    0.32*R.wordRate Q.l t -
      (perBlock p m B/m + frac*(0.32*Real.log p)) -
      8*t*Real.log p*R.errorRate Q.l t ≤ R.infoRate Q.l t := by
  intro t frac
  let L := Real.log (p:ℝ)
  let D (b c : Fin (n*m) → Bool) : ℝ := (SMRows.regularBlocks t A.C b c)ᶜ.card
  let W (b c) := Entropy.shannon (R b c).prob
  let I (b c) := (R b c).information
  let E (b c) := ∑ j, ∑ i, (R b c).error j i
  have point (b c) : 0.32*W b c ≤ I b c + (n*perBlock p m B) +
      (0.32*m*L)*D b c + (8*t*L)*E b c := by
    have h := per_mask A hm Q big hB lists R packed b c
    change 0.32*W b c - (n*perBlock p m B + D b c*(0.32*m*L)) -
      8*t*L*E b c ≤ I b c at h
    linarith only [h]
  have hl : Q.l ∈ Set.Icc 0 1 := ⟨by linarith only [Q.retention_lo], by linarith only [Q.retention_hi]⟩
  have lp : 0 < L := by dsimp [L]; rw [← Q.L_eq]; linarith only [big]
  have ht : t ∈ Set.Icc 0 1 := ⟨div_nonneg (by norm_num) lp.le, (div_le_iff₀ lp).2 (by
    dsimp [L]; rw [← Q.L_eq]; linarith only [big])⟩
  have avg : joint Q.l t (fun b c => 0.32*W b c) ≤
      joint Q.l t (fun b c => I b c + (n*perBlock p m B) +
        (0.32*m*L)*D b c + (8*t*L)*E b c) :=
    MemoryBudget.mean_le hl fun b => MemoryBudget.mean_le ht (point b)
  rw [joint_scale, joint_add, joint_add, joint_add, joint_const, joint_scale, joint_scale] at avg
  have pn := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have pm := (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  change 0.32*(joint Q.l t W / ((n*m:ℕ):ℝ)) -
    (perBlock p m B/m + joint Q.l t D/n*(0.32*L)) -
    8*t*L*(joint Q.l t E / ((n*m:ℕ):ℝ)) ≤ joint Q.l t I / ((n*m:ℕ):ℝ)
  push_cast
  apply (mul_le_mul_iff_of_pos_right (mul_pos pn pm)).mp
  field_simp [pn.ne', pm.ne']
  linarith only [avg]

private theorem perBlock_cofinal (p B : ℕ) {m : ℕ → ℕ} (sizes : Tendsto m atTop atTop)
    (lp : 0 < Real.log (p:ℝ)) :
    Tendsto (fun i => perBlock p (m i) B/(m i:ℝ)) atTop (𝓝 0) := by
  let L := Real.log (p:ℝ)
  have realdim : Tendsto (fun i => (m i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp sizes
  have grow : Tendsto (fun i => 1 + (m i:ℝ)*L) atTop atTop :=
    tendsto_const_nhds.add_atTop (realdim.atTop_mul_const lp)
  have raw := (Real.tendsto_pow_log_div_mul_add_atTop L⁻¹ (-L⁻¹) 1 (inv_ne_zero lp.ne')).comp grow
  have logRate : Tendsto (fun i => Real.log (1+(m i:ℝ)*L)/(m i:ℝ)) atTop (𝓝 0) := by
    refine raw.congr fun i => ?_
    dsimp only [Function.comp_apply]
    rw [pow_one]
    congr 1
    field_simp [show L ≠ 0 from lp.ne']
    ring
  have constant := (tendsto_const_div_atTop_nhds_zero_nat (Real.log (B:ℝ) + L)).comp sizes
  convert (logRate.add constant).const_mul (0.32:ℝ) using 1
  · ext i
    dsimp only [perBlock, Function.comp_apply, L]
    ring
  · norm_num

/-- The normalized form of the SM's record lower bound with an error tending
to zero for arbitrary blocklengths. All three rates come from the same
assignment of physical Fourier records. -/
theorem record_lower_cofinal {p : ℕ} [Fact p.Prime] (Q : QualitativeParameters.Bounds p)
    (big : 10^8 ≤ Q.L) (B : ℕ) (m : ℕ → ℕ)
    (F : ∀ i, RecoveryFrame p (m i)) (n : ℕ → ℕ)
    (hn : ∀ i,0<n i) (hm : ∀ i,0<m i) (sizes : Tendsto m atTop atTop)
    (est : ∀ i, NonadditiveFrameShortfall.Estimates (F i) Q B) (lists : ∀ i, NonadditiveList.OnForm (F i).J B)
    (R : ∀ i, Assignment (F i) (n i)) (packed : ∀ i,(R i).Packed Q.root) :
    ∃ overhead : ℕ→ℝ, Tendsto overhead atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      0.32*(R i).wordRate Q.l (15/Q.L) - overhead i -
      8*(15/Q.L)*Q.L*(R i).errorRate Q.l (15/Q.L) ≤ (R i).infoRate Q.l (15/Q.L) := by
  let L := Real.log (p:ℝ)
  let t := 15/L
  let frac (i) := joint Q.l t (fun b c : Fin (n i*m i) → Bool =>
    ((SMRows.regularBlocks t (F i).C b c)ᶜ.card : ℝ))/(n i:ℝ)
  have pos : 0 < L := by dsimp [L]; rw [← Q.L_eq]; linarith only [big]
  have ex : Tendsto frac atTop (𝓝 0) := SMRows.regular_complement_cofinal m n sizes hn
    (fun i => (F i).C) (fun i => (F i).contains) Q.l Q.retention_lo Q.retention_hi (Q.L_eq ▸ big)
    (fun i => (est i).cost)
  refine ⟨fun i => perBlock p (m i) B/(m i:ℝ) + frac i*(0.32*L), ?_, ?_⟩
  · simpa using (perBlock_cofinal p B sizes pos).add (ex.mul_const (0.32*L))
  · rw [Q.L_eq]
    exact .of_forall fun i => record_lower (F i) (hm i) (hn i) Q big
      ((est i).count ▸ (F i).wordCount_pos) (lists i) (R i) (packed i)

end Nonadditivity.SMPhysicalRows
