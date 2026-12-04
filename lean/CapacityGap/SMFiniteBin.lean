import CapacityGap.SMFiniteBinEffect
import CapacityGap.SMFiniteBinOffset
import CapacityGap.SMFiniteTilt
import CapacityGap.SMFiniteOmittedLaw
import CapacityGap.PhysicalSprinkling
import CapacityGap.MaskIntersection
import CapacityGap.MeanAcceptance

/-! Finite single-coordinate tests on the original mask, in bits. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem pairMass_nonneg (a b : DensityMatrix d) (r : d × d) : 0 ≤ pairMass a b r :=
  mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _)

private theorem pairMass_total (a b : DensityMatrix d) : ∑ r, pairMass a b r = 1 := by
  simp only [Fintype.sum_prod_type, pairMass, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]

/-- Probability of a spectral pair staying in the same bin, averaged over
a uniform offset. Distances and the width are measured in bits. -/
def matchProb (a b : DensityMatrix d) (K ω : ℝ) : ℝ :=
  ∑ r, pairMass a b r * max (1 - |mismatch a b K r| / ω) 0

/-- Sharp finite acceptance and packing for a physical bin test. Choosing an
offset at least as good as its mean gives a single effect on the input space.
A zero eigenvalue of either state contributes no positive spectral-pair mass. -/
theorem spectral_test {J : Type*} [Fintype J] (T : KrausChannel d d J) (a : DensityMatrix d)
    {K ω D : ℝ} (hK : 0 < K) (hω : 0 < ω)
    (hfix : ∀ z, Commute (T.output a).matrix (T.kraus z)) (dom : a.matrix ≤ D • (T.output a).matrix) :
    let b := T.output a
    ∃ L : Mat d, 0 ≤ L ∧ L ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
      T.map L ≤ K⁻¹ • (1 : Mat d) ∧
      (∀ X : Mat d, Commute a.matrix X → Commute b.matrix X → Commute L X) ∧
      (2:ℝ)^(-ω) * (matchProb a b K ω)^2 ≤ (a.matrix*L).trace.re := by
  classical
  let b := T.output a
  let width := ω * Real.log 2
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hp : 0 < width := mul_pos hω hlog
  let coord (s x : ℝ) := (Real.log x-Real.log s)/width
  let μ := pairMass a b
  obtain ⟨u, hu, cuts⟩ := exists_bin_offset μ
    (fun r => coord K (a.weights r.1)) (fun r => coord 1 (b.weights r.2)) (pairMass_nonneg a b)
  let key (s x : ℝ) := binIndex u (coord s x)
  let labels := Finset.univ.image (fun i => key K (a.weights i)) ∪
    Finset.univ.image (fun j => key 1 (b.weights j))
  have left (i : d) : key K (a.weights i) ∈ labels :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have right (j : d) : key 1 (b.weights j) ∈ labels :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let tag (s x : ℝ) : Option {l // l ∈ labels} :=
    if 0 < x then if h : key s x ∈ labels then some ⟨_, h⟩ else none else none
  let z (l : {l // l ∈ labels}) := Real.exp (width*((l.val:ℝ)-1+u))
  have endpoint (s x : ℝ) (hs : 0 < s) (hx : 0 < x) :
      s*Real.exp (width*((key s x : ℝ)-1+u)) ≤ x ∧
      x ≤ s*(Real.exp width*Real.exp (width*((key s x : ℝ)-1+u))) := by
    have ends := binIndex_endpoints hu (coord s x)
    have id : width * coord s x = Real.log (x/s) := by
      dsimp only [coord]
      rw [Real.log_div hx.ne' hs.ne']
      field_simp
    have he : s*Real.exp (width*coord s x) = x := by rw [id, Real.exp_log (div_pos hx hs), mul_div_cancel₀ _ hs.ne']
    constructor
    · calc _ ≤ s*Real.exp (width*coord s x) :=
             mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ends.1 hp.le)) hs.le
           _ = x := he
    · calc x = s*Real.exp (width*coord s x) := he.symm
           _ ≤ s*Real.exp (width*((key s x:ℝ)+u)) :=
             mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ends.2 hp.le)) hs.le
           _ = _ := by rw [←Real.exp_add]; congr 2; ring
  have cover (i : d) : tag K (a.weights i) = none → a.weights i = 0 := by
    intro h
    by_contra hn
    have pos := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm hn)
    simp [tag, pos, left] at h
  have lower (l) (i : d) (hl : tag K (a.weights i) = some l) : K*z l ≤ a.weights i := by
    by_cases pos : 0 < a.weights i
    · simp only [tag, if_pos pos, dif_pos (left i),Option.some.injEq] at hl
      subst l
      exact (endpoint _ _ hK pos).1
    · simp [tag, pos] at hl
  have upper (l) (j : d) (hl : tag 1 (b.weights j) = some l) : b.weights j ≤ Real.exp width*z l := by
    by_cases pos : 0 < b.weights j
    · simp only [tag, if_pos pos, dif_pos (right j),Option.some.injEq] at hl
      subst l
      simpa only [one_mul] using (endpoint 1 _ zero_lt_one pos).2
    · simp [tag, pos] at hl
  let P := binnedEffect a b (tag K) (tag 1)
  let scale := (2:ℝ)^(-ω)
  have scalePos : 0 < scale := Real.rpow_pos_of_pos (by norm_num) _
  have scaleId : scale * Real.exp width = 1 := by
    rw [show scale = Real.exp (Real.log 2 * -ω) by exact Real.rpow_def_of_pos (by norm_num) _,
      ← Real.exp_add, show Real.log 2 * -ω + width = 0 by dsimp [width]; ring, Real.exp_zero]
  have facts := binned_local_test T a (tag K) (tag 1) z K width hK (fun _ => Real.exp_pos _) cover hfix lower upper
  have pack : T.map (scale • P) ≤ K⁻¹ • (1 : Mat d) := by
    change T.linearMap (scale • P) ≤ _
    rw [T.linearMap.map_smul_of_tower]
    calc _ ≤ scale • ((K⁻¹*Real.exp width) • (1 : Mat d)) :=
           smul_le_smul_of_nonneg_left facts.2.2.2 scalePos.le
         _ = _ := by rw [smul_smul, mul_left_comm, scaleId, mul_one]
  refine ⟨scale • P, smul_nonneg scalePos.le facts.1,
    smul_le_smul_of_nonneg_left facts.2.1 scalePos.le, pack,
    fun X ha hb => (FineWindow.binned_commutes a b _ _ X ha hb).smul_left scale, ?_⟩
  have keyDiff (r : d × d) : |coord K (a.weights r.1)-coord 1 (b.weights r.2)| =
      |mismatch a b K r|/ω := by
    simp only [coord, mismatch, Real.log_one, sub_zero, ←sub_div, abs_div, abs_of_pos hp, abs_of_pos hlog]
    rw [div_div, show Real.log (a.weights r.1)-Real.log K-Real.log (b.weights r.2) =
        Real.log (a.weights r.1)-Real.log (b.weights r.2)-Real.log K by ring]
    dsimp only [width]
    rw [mul_comm ω]
  have dis (i j : d) : (if tag K (a.weights i) = tag 1 (b.weights j) then 0 else μ (i,j)) =
      μ (i,j) * (if key K (a.weights i) = key 1 (b.weights j) then 0 else 1) := by
    by_cases hi : a.weights i = 0
    · simp [μ, pairMass, hi]
    by_cases hj : b.weights j = 0
    · simp [μ, pairMass, kernel_orthogonality_of_le a b dom i j
        (lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm hi)) hj]
    have ha := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm hi)
    have hb := lt_of_le_of_ne (b.weights_nonneg j) (Ne.symm hj)
    by_cases eq : key K (a.weights i) = key 1 (b.weights j) <;> simp [tag, ha, hb, left, right, eq]
  have fail := disagreement_eq a b (tag K) (tag 1) cover
  change 1-agreedMass a b (tag K) (tag 1) = ∑ i, ∑ j, if tag K (a.weights i) = tag 1 (b.weights j) then 0 else μ (i,j) at fail
  simp_rw [dis] at fail
  simp_rw [keyDiff] at cuts
  change (∑ r, μ r * (if key K (a.weights r.1) = key 1 (b.weights r.2) then 0 else 1)) ≤ _ at cuts
  rw [Fintype.sum_prod_type] at cuts
  have total := pairMass_total a b
  change ∑ r, μ r = 1 at total
  have dual (r : d × d) : max (1-|mismatch a b K r|/ω) 0 = 1-min (|mismatch a b K r|/ω) 1 := by
    rcases le_total (|mismatch a b K r|/ω) 1 with h|h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]
  have raw : matchProb a b K ω = 1-∑ r, μ r*min (|mismatch a b K r|/ω) 1 := by
    simp only [matchProb, dual, mul_sub, mul_one, Finset.sum_sub_distrib, μ, pairMass_total]
  have hm := (show 0 ≤ matchProb a b K ω from Finset.sum_nonneg fun r _ =>
    mul_nonneg (pairMass_nonneg _ _ r) (le_max_right ..))
  have gain : matchProb a b K ω ≤ agreedMass a b (tag K) (tag 1) := by linarith only [raw, cuts, fail]
  have hit := (pow_le_pow_left₀ hm gain 2).trans (binned_acceptance_sq a b (tag K) (tag 1))
  change scale * (matchProb a b K ω)^2 ≤ (a.matrix*(scale • P)).trace.re
  simpa only [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using mul_le_mul_of_nonneg_left hit scalePos.le

/-- The clipped-distance estimate, for every width in the stated range and
without a separate restriction on the size of the mean defect. -/
theorem match_from_defect {I : Type*} [Fintype I] (w ξ : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) :
    max (1 - 5*Real.sqrt (∑ i, w i * defect (ξ i)) / ω) 0 ≤
      ∑ i, w i * max (1 - |ξ i|/ω) 0 := by
  let φ := fun i => defect (ξ i)
  have nonneg (i : I) : 0 ≤ φ i := by have := clipped_sq (ξ i); dsimp [φ]; nlinarith only [this, sq_nonneg (min |ξ i| 1)]
  have each (i : I) : 1-5*Real.sqrt (φ i)/ω ≤ max (1-|ξ i|/ω) 0 := by
    have clipped : min |ξ i| 1 ≤ 5*Real.sqrt (φ i) := by
      nlinarith only [clipped_sq (ξ i), Real.sq_sqrt (nonneg i), Real.sqrt_nonneg (φ i),
        le_min (abs_nonneg (ξ i)) zero_le_one, sq_nonneg (5*Real.sqrt (φ i) + min |ξ i| 1)]
    by_cases small : |ξ i| ≤ 1
    · apply le_trans _ (le_max_left ..)
      apply sub_le_sub_left (div_le_div_of_nonneg_right _ hω.le)
      simpa only [min_eq_left small] using clipped
    · apply le_trans _ (le_max_right ..)
      rw [sub_nonpos, le_div_iff₀ hω, one_mul]
      exact hω1.trans ((min_eq_right (le_of_not_ge small)) ▸ clipped)
  have pos : 0 ≤ ∑ i, w i * max (1-|ξ i|/ω) 0 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (le_max_right ..)
  refine max_le ?_ pos
  have lower := Finset.sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (each i) (hw i)
  have term (i : I) : w i*(1-5*Real.sqrt (φ i)/ω) = w i - (5/ω)*(w i*Real.sqrt (φ i)) := by ring
  simp only [term, Finset.sum_sub_distrib, ←Finset.mul_sum, hn] at lower
  have jensen := MeanAcceptance.sqrt_mean w φ hw hn.le nonneg
  have scaled := mul_le_mul_of_nonneg_left jensen (div_nonneg (by norm_num : (0:ℝ)≤5) hω.le)
  dsimp only [φ] at lower scaled
  rw [show 5*Real.sqrt (∑ i, w i * defect (ξ i))/ω = (5/ω)*Real.sqrt (∑ i, w i * defect (ξ i)) by ring]
  linarith only [lower, scaled]

theorem omitted_probability {m : ℕ} (hm : 0 < m) {l : ℝ} (hl : 0 ≤ l) (hl' : l < 1) :
    (∀ j : (Fin m → Bool) × Fin m, 0 ≤ omittedWeight l j) ∧
      (∑ j : (Fin m → Bool) × Fin m, omittedWeight l j) = 1 := by
  have hd : 0 < (m:ℝ)*(1-l) := mul_pos (Nat.cast_pos.mpr hm) (sub_pos.mpr hl')
  refine ⟨fun j => div_nonneg ?_ hd.le, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun i _ => by cases j.1 i <;> simp [hl, sub_nonneg.mpr hl'.le]
  · have mass : ∑ b : Fin m → Bool, Tilt.maskMass l b = 1 := by
      simpa [Tilt.maskMass] using Tilt.supportSurvival l (∅ : Finset (Fin m))
    have marginal (i : Fin m) :
        (∑ b : Fin m → Bool, if b i then 0 else Tilt.maskMass l b) = 1-l := by
      have retained : (∑ b : Fin m → Bool, Tilt.maskMass l b * (if b i then 1 else 0)) = l := by
        simpa [Tilt.maskMass] using Tilt.supportSurvival l ({i} : Finset (Fin m))
      have flip (b : Fin m → Bool) : (if b i then 0 else Tilt.maskMass l b) =
          Tilt.maskMass l b - Tilt.maskMass l b * (if b i then 1 else 0) := by
        cases b i <;> simp
      simp only [flip, Finset.sum_sub_distrib, mass, retained]
    simp only [omittedWeight, ← Finset.sum_div, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [marginal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_self hd.ne']

/-- The three terms of (S19) on the actual eigenvalue-pair law. This
includes zero eigenvalues and uses the inverse-free domination hypothesis. -/
theorem spectral_defect_bounds (a b : DensityMatrix d) {K M : ℝ} (hK : 0 < K)
    (dom : a.matrix ≤ M • b.matrix) :
    let Δ := ∑ j, pairMass a b j * defect (mismatch a b K j)
    let x := collision a b / K
    let D := relativeEntropy a b / Real.log 2
    let v := Real.log 2 * (D - Real.logb 2 K)
    0 ≤ Δ ∧ Δ ≤ Real.sqrt x - 1 - v/2 ∧
      Real.sqrt x - 1 - v/2 ≤ (x-1-v)/2 := by
  intro Δ x D v
  have value : v = relativeEntropy a b - Real.log K := by
    dsimp only [v, D, Real.logb]
    field_simp
  have nonnegative : 0 ≤ collision a b := zero_le_one.trans (SMFiniteTilt.one_le_collision a b dom)
  have root : Real.exp (-Real.log K/2)*Real.sqrt (collision a b) = Real.sqrt x := by
    have rootK : Real.sqrt K = Real.exp (Real.log K/2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hK, mul_one_div]
    dsimp only [x]
    rw [show -Real.log K/2 = -(Real.log K/2) by ring, Real.exp_neg,
      ←rootK, Real.sqrt_div nonnegative, inv_mul_eq_div]
  refine ⟨Finset.sum_nonneg ?_, ?_, ?_⟩
  · intro j _
    apply mul_nonneg (mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _))
    unfold defect
    linarith only [Real.add_one_le_exp (Real.log 2 * mismatch a b K j / 2)]
  · simpa only [Δ, root, value] using SMBinWidth.spectral_defect a b K dom
  · nlinarith only [sq_nonneg (Real.sqrt x-1),Real.sq_sqrt (div_nonneg nonnegative hK.le)]

/-- A normalized finite distribution of original mask/site pairs. The
returned effects are fixed by the mask with the tested site restored;
their packing is computed by the original mask channel on the same input.
The manuscript takes the normalized law in `omitted_probability`. Singular inputs are allowed. -/
theorem original_mask_test {p m : ℕ} [NeZero p] [Nonempty d] {I : Type*} [Fintype I]
    (S : PhysicalSprinkling.System p m d) (ρ : DensityMatrix d)
    (mask : I → Fin m → Bool) (site : I → Fin m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {K ω : ℝ} (hK : 0 < K) (hω : 0 < ω) (hω1 : ω ≤ 1) :
    let original := fun i => MaskAction.conditionalChannel (mask i) S.U
    let restored := fun i => MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U
    let a := fun i => (restored i).output ρ
    let b := fun i => (original i).output ρ
    let Δ := ∑ i, w i * ∑ r, pairMass (a i) (b i) r * defect (mismatch (a i) (b i) K r)
    ∃ L : I → Mat d,
      (∀ i, 0 ≤ L i ∧ L i ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
        (original i).map (L i) ≤ K⁻¹ • (1 : Mat d) ∧ (restored i).map (L i) = L i) ∧
      (2:ℝ)^(-ω) * (max (1 - 5*Real.sqrt Δ/ω) 0)^2 ≤
        ∑ i, w i * ((a i).matrix * L i).trace.re := by
  classical
  intro original restored a b Δ
  have maskId (i : I) : (fun j => mask i j && Function.update (mask i) (site i) true j) = mask i := by
    funext j
    by_cases same : j = site i
    · subst j; simp
    · rw [Function.update_of_ne same]; simp
  have erases (i : I) : (original i).output (a i) = b i := by
    rw [show (original i).output (a i) = _ from
      MaskIntersection.compose S.U S.W S.card S.orth S.conj _ _ ρ, maskId]
  have fixes (i : I) : (restored i).output (b i) = b i := by
    rw [show (restored i).output (b i) = _ from
      MaskIntersection.compose S.U S.W S.card S.orth S.conj _ _ ρ]
    simpa only [Bool.and_comm] using congrArg
      (fun mask => (MaskAction.conditionalChannel mask S.U).output ρ) (maskId i)
  have tests (i : I) := spectral_test (original i) (a i) hK hω
    (MaskCore.mask_core_commutes S.U S.mul _ _) (D:=(p:ℝ)) (by
      rw [erases]; exact MaskAffinity.adjacent_domination S.U _ _ ρ)
  simp only [erases] at tests
  choose L lo hi pack comm hit using tests
  refine ⟨L, fun i => ⟨lo i, hi i, pack i, ?_⟩, ?_⟩
  · have hcomm (y) := comm i ((restored i).kraus y) (MaskCore.mask_core_commutes S.U S.mul _ ρ y)
      (by rw [←fixes i]; exact MaskCore.mask_core_commutes S.U S.mul _ (b i) y)
    let T := restored i
    have unital : T.map 1 = 1 := by
      have weights : (∑ _ : Fin m → ZMod p, ((1/(Fintype.card (Fin m → ZMod p):ℝ):ℝ):ℂ)) = 1 := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,
          Complex.ofReal_natCast]
        field_simp [Fintype.card_ne_zero]
      have cancel (y : Fin m → ZMod p) : (S.U y : Mat d)*(S.U y : Mat d)ᴴ = 1 := Unitary.coe_mul_star_self _
      simp only [T,restored,MaskAction.conditionalChannel,KrausChannel.uniformUnitary,
        KrausChannel.randomUnitary_map,Matrix.mul_one,cancel,←Finset.sum_smul,weights,one_smul]
    calc
      _ = ∑ y, L i*(T.kraus y*1*(T.kraus y)ᴴ) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Matrix.mul_one, ←Matrix.mul_assoc, (hcomm y).eq]
      _ = L i*T.map 1 := by simp only [KrausChannel.map, Matrix.mul_sum]
      _ = L i := by rw [unital,Matrix.mul_one]
  · let mass (j : I × (d × d)) := w j.1 * pairMass (a j.1) (b j.1) j.2
    let ξ (j : I × (d × d)) := mismatch (a j.1) (b j.1) K j.2
    have mw (j) : 0 ≤ mass j := mul_nonneg (hw _) (pairMass_nonneg _ _ _)
    have norm : ∑ j, mass j = 1 := by simp only [Fintype.sum_prod_type, mass, ←Finset.mul_sum,
      pairMass, mix_row, mul_one, DensityMatrix.weights_sum, hn]
    have h := match_from_defect mass ξ mw norm hω hω1
    have regroup (g : I → d × d → ℝ) : ∑ j, mass j * g j.1 j.2 =
        ∑ i, w i * ∑ r, pairMass (a i) (b i) r * g i r := by
      rw [Fintype.sum_prod_type]; simp only [mass, mul_assoc, Finset.mul_sum]
    rw [regroup (fun i r => defect (mismatch (a i) (b i) K r)),
      regroup (fun i r => max (1-|mismatch (a i) (b i) K r|/ω) 0)] at h
    let M := fun i => matchProb (a i) (b i) K ω
    let mean := ∑ i, w i * M i
    have hsq := pow_le_pow_left₀ (le_max_right _ 0) h 2
    change _ ≤ mean^2 at hsq
    have var := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => mul_nonneg (hw i) (sq_nonneg (M i - mean)))
    have term (i : I) : w i*(M i-mean)^2 = w i*(M i)^2 - (w i*M i)*(2*mean) + w i*mean^2 := by ring
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ←Finset.sum_mul, hn, one_mul] at var
    change 0 ≤ ((∑ i, w i * (M i)^2) - mean * (2*mean)) + mean^2 at var
    have average : mean^2 ≤ ∑ i, w i*(M i)^2 := by linarith only [var]
    calc
      _ ≤ (2:ℝ)^(-ω) * ∑ i, w i*(M i)^2 :=
        mul_le_mul_of_nonneg_left (hsq.trans average) (Real.rpow_nonneg (by norm_num) _)
      _ = ∑ i, w i*((2:ℝ)^(-ω) * (M i)^2) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hit i) (hw i)

end Nonadditivity.SMFiniteBin
