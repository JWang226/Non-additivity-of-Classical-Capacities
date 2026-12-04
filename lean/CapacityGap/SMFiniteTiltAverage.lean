import CapacityGap.SMFiniteTiltFixed
import CapacityGap.PhysicalSprinkling

/-! Passing from the fixed-mask collision gain to the finite original-mask
tilt inequality at the channel weight. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt

open Affinity Collision Entropy Channels NonadditiveSingleWeight Finset
open scoped Matrix MatrixOrder ComplexOrder

private theorem inverse_tilt {u l η k p : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hl : 0 < l) (hl1 : l < 1) (hη : 0 < η) (hη1 : η < 1)
    (atContact : reciprocalTilt u l = p/k) :
    (reciprocalTilt u (l + (1-l)*η))⁻¹ = (k/p) * (l/(l+(1-l)*η)) * (1-η) := by
  let v := l+(1-l)*η
  have hv : 0 < v := add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.mpr hl1.le) hη.le)
  have complement : 1-v = (1-l)*(1-η) := by dsimp only [v]; ring
  have hv' := mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hη1)
  have inv : (k/p) = (reciprocalTilt u l)⁻¹ := by rw [atContact, inv_div]
  change (reciprocalTilt u v)⁻¹ = (k/p)*(l/v)*(1-η)
  rw [inv]
  unfold reciprocalTilt
  rw [complement]
  field_simp [hu.ne', (sub_pos.mpr hu1).ne', hl.ne', (sub_pos.mpr hl1).ne', hv.ne', (sub_pos.mpr hη1).ne']

/-- Solving the stationary logarithmic budget gives the finite ratio without
a Taylor remainder. The masses sum to the fraction of omitted coordinates. -/
private theorem budget_to_ratio {I : Type*} [Fintype I] (w g : I → ℝ) {p k l η c δ : ℝ}
    (hk : 0 < k) (hl : 0 < l) (hl1 : l < 1) (hη : 0 < η)
    (mass : ∑ i, w i = 1-l)
    (ratio : (1-η+η*p*c)/(1-η) = 1+k*η/(1+((1-l)/l)*η))
    (budget : ∑ i, w i * gain p η c (g i) ≤ δ) :
    (∑ i, w i*(k*g i/p)) / (1-l) ≤
      k*(-Real.log (1-η)+Real.log 2*δ/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η)) := by
  let L := Real.log (1+k*η/(1+((1-l)/l)*η))
  have hw := sub_pos.mpr hl1
  have shift : 0 < 1+((1-l)/l)*η :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg hw.le hl.le) hη.le)
  have hL : 0 < L := Real.log_pos (lt_add_of_pos_right _ (div_pos (mul_pos hk hη) shift))
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have point (x : ℝ) : Real.log 2 * gain p η c x = Real.log (1-η) + (x/p)*L := by
    unfold gain Real.logb
    rw [ratio]
    dsimp only [L]
    field_simp [hlog.ne']
  let avg := ∑ i, w i*(g i/p)
  have balance : (1-l)*Real.log (1-η) + avg*L ≤ Real.log 2*δ := by
    calc
      _ = ∑ i, w i*(Real.log (1-η)+(g i/p)*L) := by
        simp only [mul_add, sum_add_distrib, ←mul_assoc, ←sum_mul, mass, avg]
      _ = Real.log 2 * ∑ i, w i * gain p η c (g i) := by
        simp only [←point, mul_left_comm (w _) (Real.log 2), ←mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left budget hlog.le
  have num : (∑ i, w i*(k*g i/p)) = k*avg := by
    simp only [avg,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [num,le_div_iff₀ hL]
  rw [show k * avg / (1-l) * L = k*(avg*L)/(1-l) by ring,
    div_le_iff₀ hw]
  rw [show k * (-Real.log (1-η)+Real.log 2*δ/(1-l))*(1-l) =
    k*(Real.log 2*δ - (1-l)*Real.log (1-η)) by field_simp [hw.ne']; ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [balance]) hk.le

/-- With the collision gain at each original mask, the single radial moment suffices
for the normalized tilt even at singular inputs. No other moment
enters the change of measure. Here m is the total number of sites and
the log-moment slack and the resulting deficit are in bits. -/
theorem original_mask_tilt_of_fixed_gain {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] (S : PhysicalSprinkling.System p m d)
    (ρ : DensityMatrix d) (hm : 0 < m) (r : (Fin m → Bool) → ℕ)
    (e : ∀ T, Fin (r T) ≃ {i : Fin m // i ∉ trueSites T})
    {k u l η slack : ℝ} (hk : 0 < k) (hu : 0 < u) (hu1 : u < 1)
    (hl : 0 < l) (hl1 : l < 1) (hη : 0 < η) (hη' : η ≤ 1/2)
    (rate : (p:ℝ)/k = 1 + ((p:ℝ)-1)*u)
    (contact : l = u*((p:ℝ)/k)/(1+((p:ℝ)-1)*u^2))
    (radial : ∑ v, u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*S.W v).trace ≤
      Real.exp ((m:ℝ)*(Real.log 2 * slack + Real.log (1+((p:ℝ)-1)*u^2)/2)))
    (fixed : ∀ T, FixedMaskGain S.U ρ T (e T) (reciprocalTilt u (l+(1-l)*η)) η) :
    let f := fun T => (Real.log (Fintype.card d)-(coreState S.U ρ (trueSites T)).vonNeumann)/Real.log 2
    let deficit := l*Real.logb 2 ((p:ℝ)/k) - Real.logb 2 (1+((p:ℝ)-1)*u^2)/2 + slack -
      (∑ T, Tilt.maskMass l T * f T)/m
    let G := fun T (j : Fin (r T)) => collision
      (coreState S.U ρ (insert ((e T) j).val (trueSites T))) (coreState S.U ρ (trueSites T))
    ((∑ T, Tilt.maskMass l T * ∑ j, k*G T j/p) / m)/(1-l) ≤
      k*(-Real.log (1-η)+Real.log 2*deficit/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η)) := by
  classical
  intro f deficit G
  let μ := l+(1-l)*η
  let J := reciprocalTilt u μ
  let D := (Fintype.card d : ℝ)
  let H := 1+((p:ℝ)-1)*u^2
  let E := fun T => exteriorMoment S.U ρ (trueSites T) (e T) D J η
  let ψ := fun T => ∑ j, gain p η J⁻¹ (G T j)
  let w := Tilt.maskMass (m:=m) l
  let shift := fun T : Fin m → Bool => completionShift p J (trueSites T) (trueSites T)
  let adjusted := fun T => Real.exp (shift T) * E T
  have hη1 : η < 1 := by linarith only [hη']
  have hmpos : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hp1 : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p))
  have hμ : 0 < μ := add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.mpr hl1.le) hη.le)
  have hμ1 : μ < 1 := by dsimp only [μ]; nlinarith only [mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hη1)]
  have hJ := reciprocalTilt_pos hu hu1 hμ hμ1
  have hul : u ≤ l := by
    rw [contact, rate, le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg hp1 (sq_nonneg u)) (sub_nonneg.mpr hu1.le)]
  have hJ1 := reciprocalTilt_one_le hu hμ1 (hul.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl1.le) hη.le)))
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hw (T) : 0 ≤ w T := prod_nonneg fun i _ => by cases T i <;> simp [hl.le, sub_nonneg.mpr hl1.le]
  have mass : ∑ T, w T = 1 := by simpa [w, Tilt.maskMass] using Tilt.supportSurvival l (∅ : Finset (Fin m))
  have hE (T) : 0 < E T := exteriorMoment_pos S.U ρ _ _ hD hJ hη.le hη1
  have hA (T) : 0 < adjusted T := mul_pos (Real.exp_pos _) (hE T)
  have combined := true_tilted_moment S.U S.mul ρ trueSites r e (fun _ => Subset.rfl)
    hD.le hJ1 hl.le hl1.le hη.le hη1.le
  let big := ∑ T, Tilt.maskMass μ T * (J⁻¹^(trueSites T).card * (D*((MaskAction.conditionalChannel T S.U).output ρ).purity))
  change (∑ T, w T*adjusted T) ≤ big at combined
  have positive : 0 < ∑ T, w T * adjusted T := by
    apply sum_pos _ univ_nonempty
    intro T _
    exact mul_pos (prod_pos fun i _ => by cases T i <;> simp [hl,sub_pos.mpr hl1]) (hA T)
  have logBound := Real.log_le_log positive combined
  have jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t:=univ) (w:=w) (p:=adjusted)
    (fun T _ => hw T) mass (fun T _ => hA T)
  simp only [smul_eq_mul] at jensen
  have hfixed (T) : shift T + (f T + ψ T) * Real.log 2 ≤ Real.log (adjusted T) := by
    have step := fixed T
    change f T + ψ T ≤ Real.log (E T)/Real.log 2 at step
    dsimp only [adjusted]
    rw [Real.log_mul (Real.exp_pos _).ne' (hE T).ne', Real.log_exp]
    exact add_le_add_right ((le_div_iff₀ hlog).mp step) _
  have total := (sum_le_sum (s:=univ) fun T _ => mul_le_mul_of_nonneg_left (hfixed T) (hw T)).trans (jensen.trans logBound)
  have split : (∑ T, w T*(shift T + (f T+ψ T) * Real.log 2)) =
      -((m:ℝ)*l)*Real.log J + ((∑ T, w T * f T)+(∑ T, w T*ψ T))*Real.log 2 := by
    simp only [shift, completionShift, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
      mul_add, add_mul, Finset.sum_add_distrib, mul_neg, neg_mul, Finset.sum_neg_distrib,
      ← mul_assoc, ← Finset.sum_mul]
    rw [show (∑ T, w T*((trueSites T).card:ℝ)) = (m:ℝ)*l from mean_trueSites_card m l]
  rw [split] at total
  have hmask (T : Fin m → Bool) (v : Fin m → ZMod p) :
      (((MaskAction.conditionalChannel T S.U).output ρ).matrix * S.W v).trace =
      if ∀ i ∈ univ.filter (fun i => v i ≠ 0), T i = true then (ρ.matrix*S.W v).trace else 0 := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      MaskAction.conditional_coefficient S.U S.W S.conj T ρ.matrix v
  have station := stationary_purity S.W S.card S.orth ρ _ _ hmask hm hp1 hu hu1 hμ hμ1 rate contact radial
  change Real.log big/m+l*Real.log J ≤ l*Real.log ((p:ℝ)/k)-Real.log H/2-Contact.binaryKL l μ+Real.log 2*slack at station
  have drop := binaryKL_nonneg hl hl1 hμ hμ1
  have budget : (∑ T, w T*ψ T)/m ≤ deficit := by
    have B := mul_le_mul_of_nonneg_right station hmpos.le
    rw [add_mul, div_mul_cancel₀ _ hmpos.ne'] at B
    have D := mul_nonneg drop hmpos.le
    dsimp only [deficit, Real.logb]
    change _ ≤ l*(Real.log ((p:ℝ)/k)/Real.log 2) - (Real.log H/Real.log 2)/2 + slack - (∑ T, w T*f T)/m
    field_simp [hmpos.ne', hlog.ne']
    nlinarith only [B,D,total]
  let I := (T : Fin m → Bool) × Fin (r T)
  let prob (i : I) := w i.1/(m:ℝ)
  have sum_prob (v : I → ℝ) :
      ∑ i, prob i * v i = (∑ T, w T * ∑ j, v ⟨T,j⟩)/m := by
    rw [Fintype.sum_sigma]
    simp only [prob, Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl
    intro T _
    apply sum_congr rfl
    intro j _
    ring
  have indexCount (T : Fin m → Bool) : (r T : ℝ) = m - ((trueSites T).card:ℝ) := by
    have cnt := Fintype.card_congr (e T)
    simp only [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe] at cnt
    rw [cnt, Nat.cast_sub (by simpa using (card_le_univ (trueSites T)))]
  have norm : ∑ i, prob i = 1-l := by
    have eq := sum_prob (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at eq
    simp only [indexCount, mul_sub, sum_sub_distrib, ←sum_mul, mass, one_mul] at eq
    rw [show (∑ T, w T*((trueSites T).card : ℝ)) = (m:ℝ)*l from mean_trueSites_card m l] at eq
    rw [eq]; field_simp [hmpos.ne']
  have hContact := reciprocalTilt_contact ((p:ℝ)-1) u hp1 hu hu1
  rw [←rate, ←contact] at hContact
  have inv := inverse_tilt hu hu1 hl hl1 hη hη1 hContact
  have ratio : (1-η+η*(p:ℝ)*J⁻¹)/(1-η) = 1+k*η/(1+((1-l)/l)*η) := by
    change (1-η+η*(p:ℝ)*(reciprocalTilt u (l+(1-l)*η))⁻¹)/(1-η) = _
    rw [inv]
    have den : 0 < 1+((1-l)/l)*η :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (div_nonneg (sub_nonneg.mpr hl1.le) hl.le) hη.le)
    change 0 < l+(1-l)*η at hμ
    field_simp [hp.ne', hl.ne', hμ.ne', den.ne', (sub_pos.mpr hη1).ne']
  have result := budget_to_ratio prob (fun i => G i.1 i.2) hk hl hl1 hη norm ratio (δ:=deficit) (by
    rw [sum_prob]; exact budget)
  simpa only [sum_prob] using result

end Nonadditivity.SMFiniteTilt
