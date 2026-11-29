import CapacityGap.MaskWindow

/-! A finite grid offset gives a physical spectral test from the mean mismatch
of the two log eigenvalues. -/
noncomputable section
namespace Nonadditivity.FineWindow
open Affinity Channels Entropy
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Every constructed test belongs to the double commutant of the two input
densities: it commutes with every symmetry shared by both physical states. -/
theorem binned_commutes {L : Type*} [Fintype L] [DecidableEq L] (a b : DensityMatrix d)
    (τ υ : ℝ → Option L) (X : Mat d) (ha : Commute a.matrix X) (hb : Commute b.matrix X) :
    Commute (binnedEffect a b τ υ) X := by
  have hh (c : DensityMatrix d) (v : ℝ → Option L) (l : L) (h : Commute c.matrix X) :
      Commute (window c v l) X := by
    rw [show window c v l = cfc (fun x : ℝ => if v x = some l then (1:ℝ) else 0) c.matrix by
      rw [c.positive.isHermitian.cfc_eq]; rfl]
    exact h.cfc_real _
  apply Commute.sum_left
  intro l _
  exact ((hh b υ l hb).mul_left (hh a τ l ha)).mul_left (hh b υ l hb)

private def idx (q t : ℕ) (u : ℝ) := (⌊u⌋₊ + t) / q

private theorem grid_bounds (q t : ℕ) (hq : 0 < q) (u : ℝ) (hu : 0 ≤ u) :
    (q : ℝ)*idx q t u - t ≤ u ∧ u ≤ (q : ℝ)*(idx q t u+1) - t := by
  have hl : q * idx q t u ≤ ⌊u⌋₊+t := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hh : ⌊u⌋₊+t < q*(idx q t u+1) := Nat.lt_mul_div_succ _ hq
  have h₁ : (q:ℝ)*idx q t u ≤ (⌊u⌋₊:ℝ)+t := by exact_mod_cast hl
  have h₂ : (⌊u⌋₊:ℝ)+t+1 ≤ (q:ℝ)*((idx q t u:ℝ)+1) := by
    exact_mod_cast Nat.succ_le_of_lt hh
  constructor
  · linarith only [h₁, Nat.floor_le hu]
  · linarith only [h₂, Nat.lt_floor_add_one u]

private theorem weights_le (a : DensityMatrix d) (i : d) : a.weights i ≤ 1 := by
  rw [← a.weights_sum]
  exact Finset.single_le_sum (fun j _ => a.weights_nonneg j) (Finset.mem_univ i)

/-- For every q and every positive micro-bin width σ, the two actual spectra
produce a matched-bin test whose rejection is bounded by their log-ratio
deviation. The arbitrary input density and the core output may be singular. -/
theorem finite_log_window_test {J : Type*} [Fintype J] (T : KrausChannel d d J) (a : DensityMatrix d)
    (K σ : ℝ) (q : ℕ) (hK : 1 ≤ K) (hσ : 0 < σ) (hq : 0 < q)
    (hfix : ∀ k, Commute (T.output a).matrix (T.kraus k))
    {D : ℝ} (hdom : a.matrix ≤ D • (T.output a).matrix) :
    let b := T.output a
    ∃ (n : ℕ) (τ υ : ℝ → Option (Fin n)),
      let P := binnedEffect a b τ υ
      0 ≤ P ∧ P ≤ 1 ∧ T.map P ≤ (K⁻¹ * Real.exp (q*σ)) • (1 : Mat d) ∧
      1-(a.matrix*P).trace.re ≤
        2*(∑ i, ∑ j, a.weights i * mix (basis a) (basis b) i j *
          (1+|Real.log (a.weights i/K)-Real.log (b.weights j)|/σ))/q := by
  let b := T.output a
  let μ (r : d × d) := a.weights r.1 * mix (basis a) (basis b) r.1 r.2
  let u (s x : ℝ) := -Real.log (x/s)/σ
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have un (s x : ℝ) (hs : 1 ≤ s) (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ u s x :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (div_nonneg hx (zero_le_one.trans hs))
      ((div_le_one (zero_lt_one.trans_le hs)).mpr (hx1.trans hs)))) hσ.le
  have unA (i : d) := un K (a.weights i) hK (a.weights_nonneg i) (weights_le a i)
  have unB (j : d) := un 1 (b.weights j) le_rfl (b.weights_nonneg j) (weights_le b j)
  obtain ⟨t, _, hcut⟩ := MaskCore.exists_common_offset q hq μ
    (fun r => u K (a.weights r.1)) (fun r => u 1 (b.weights r.2))
    (fun r => mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _))
    (fun r => unA r.1) (fun r => unB r.2)
  let key (s x : ℝ) := idx q t (u s x)
  obtain ⟨A, hA⟩ := Finite.bddAbove_range (fun i => key K (a.weights i))
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun i => key 1 (b.weights i))
  let n := max A B + 1
  have hAi (i : d) : key K (a.weights i) < n := by
    exact Nat.lt_succ_of_le ((hA (Set.mem_range_self i)).trans (le_max_left _ _))
  have hBi (j : d) : key 1 (b.weights j) < n := by
    exact Nat.lt_succ_of_le ((hB (Set.mem_range_self j)).trans (le_max_right _ _))
  let tag (s x : ℝ) : Option (Fin n) := if 0<x then if h : key s x < n then some ⟨_,h⟩ else none else none
  let z (l : Fin n) := Real.exp (-σ * ((q:ℝ)*(l+1:ℝ)-t))
  have posA (i : d) (h : 0 < a.weights i) : tag K (a.weights i) = some ⟨_, hAi i⟩ := by
    simp [tag, h, hAi]
  have posB (j : d) (h : 0 < b.weights j) : tag 1 (b.weights j) = some ⟨_, hBi j⟩ := by
    simp [tag, h, hBi]
  have bounds (s x : ℝ) (hs : 0 < s) (hx : 0 < x) (hn : 0 ≤ u s x) :
      s*Real.exp (-σ*((q:ℝ)*(key s x+1)-t)) ≤ x ∧
        x ≤ s*Real.exp ((q:ℝ)*σ)*Real.exp (-σ*((q:ℝ)*(key s x+1)-t)) := by
    have h := grid_bounds q t hq (u s x) hn
    have hlog : -σ * u s x = Real.log (x/s) := by dsimp [u]; field_simp
    have hclose : s*Real.exp (Real.log (x/s)) = x := by
      rw [Real.exp_log (div_pos hx hs), mul_div_cancel₀ _ hs.ne']
    constructor
    · conv_rhs => rw [← hclose]
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply Real.exp_le_exp.mpr
      rw [← hlog]
      exact mul_le_mul_of_nonpos_left h.2 (neg_nonpos.mpr hσ.le)
    · conv_lhs => rw [← hclose]
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply Real.exp_le_exp.mpr
      rw [← hlog]
      have he := mul_le_mul_of_nonpos_left h.1 (neg_nonpos.mpr hσ.le)
      dsimp [key] at *
      linarith only [he]
  have cover (i : d) (h : tag K (a.weights i) = none) : a.weights i = 0 := by
    by_contra hn
    rw [posA i ((a.weights_nonneg i).lt_of_ne (Ne.symm hn))] at h
    cases h
  have lower (l : Fin n) (i : d) (hl : tag K (a.weights i) = some l) : K*z l ≤ a.weights i := by
    by_cases hp : 0 < a.weights i
    · rw [posA i hp, Option.some.injEq] at hl
      subst l
      exact (bounds K _ hKp hp (unA i)).1
    · simp [tag, hp] at hl
  have upper (l : Fin n) (j : d) (hl : tag 1 (b.weights j) = some l) :
      b.weights j ≤ Real.exp ((q:ℝ)*σ)*z l := by
    by_cases hp : 0 < b.weights j
    · rw [posB j hp, Option.some.injEq] at hl
      subst l
      simpa only [one_mul] using (bounds 1 _ zero_lt_one hp (unB j)).2
    · simp [tag, hp] at hl
  have htest := binned_local_test T a (tag K) (tag 1) z K ((q:ℝ)*σ)
    hKp (fun _ => Real.exp_pos _) cover hfix lower upper
  refine ⟨n, tag K, tag 1, htest.1, htest.2.1, htest.2.2.2, ?_⟩
  let L := binnedEffect a b (tag K) (tag 1)
  have ha : 1-2*(1-agreedMass a b (tag K) (tag 1)) ≤ (a.matrix*L).trace.re := htest.2.2.1
  rw [disagreement_eq _ _ _ _ cover] at ha
  have dis (i j : d) : (if tag K (a.weights i) = tag 1 (b.weights j) then 0 else μ (i,j)) =
      μ (i,j) * (if key K (a.weights i) = key 1 (b.weights j) then 0 else 1) := by
    by_cases hi : a.weights i = 0
    · simp [μ, hi]
    have hap := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm hi)
    by_cases hj : b.weights j = 0
    · simp [μ, kernel_orthogonality_of_le a b hdom i j hap hj]
    rw [posA i hap, posB j (lt_of_le_of_ne (b.weights_nonneg j) (Ne.symm hj))]
    by_cases he : key K (a.weights i) = key 1 (b.weights j) <;> simp [he]
  change 1-2*(∑ i, ∑ j, if tag K (a.weights i) = tag 1 (b.weights j) then 0 else μ (i,j)) ≤ _ at ha
  simp_rw [dis] at ha
  have hd (i j : d) : |u K (a.weights i)-u 1 (b.weights j)| =
      |Real.log (a.weights i/K)-Real.log (b.weights j)|/σ := by
    dsimp [u]; rw [div_one, ← sub_div, neg_sub_neg, abs_div, abs_of_pos hσ, abs_sub_comm]
  simp only [Fintype.sum_prod_type, hd] at hcut
  change (∑ i, ∑ j, μ (i,j) * (if key K (a.weights i) = key 1 (b.weights j) then 0 else 1)) ≤ _ at hcut
  change 1-(a.matrix*L).trace.re ≤ _
  calc
    _ ≤ 2 * (∑ i, ∑ j, μ (i,j) * (if key K (a.weights i) = key 1 (b.weights j) then 0 else 1)) := by linarith only [ha]
    _ ≤ _ := by simpa only [mul_div_assoc, μ] using mul_le_mul_of_nonneg_left hcut (by norm_num : (0:ℝ) ≤ 2)

/-- Binary effect existence as a corollary of the explicit spectral test. -/
theorem finite_log_test {J : Type*} [Fintype J] (T : KrausChannel d d J) (a : DensityMatrix d)
    (K σ : ℝ) (q : ℕ) (hK : 1 ≤ K) (hσ : 0 < σ) (hq : 0 < q)
    (hfix : ∀ k, Commute (T.output a).matrix (T.kraus k))
    {D : ℝ} (hdom : a.matrix ≤ D • (T.output a).matrix) :
    let b := T.output a
    ∃ P : Mat d, 0 ≤ P ∧ P ≤ 1 ∧ T.map P ≤ (K⁻¹ * Real.exp (q*σ)) • (1 : Mat d) ∧
      1-(a.matrix*P).trace.re ≤
        2*(∑ i, ∑ j, a.weights i * mix (basis a) (basis b) i j *
          (1+|Real.log (a.weights i/K)-Real.log (b.weights j)|/σ))/q := by
  obtain ⟨n, τ, υ, h⟩ := finite_log_window_test T a K σ q hK hσ hq hfix hdom
  exact ⟨binnedEffect a (T.output a) τ υ, h⟩

end Nonadditivity.FineWindow
