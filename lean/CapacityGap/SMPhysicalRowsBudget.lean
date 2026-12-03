import CapacityGap.NonadditiveMeanCoreTrial

/-! Physical contact estimates with a freely chosen secant width. Shrinking the width
recovers the entropy and rejection constants of the supplemental row argument. -/

noncomputable section
namespace Nonadditivity.SMPhysicalRows
open Finset MaskDerivative PhysicalSprinkling SprinkledMask QueryAccounting Contact
open TrialBounds NonadditiveMeanCore
open scoped Classical

def slopeError (l δ η z : ℝ) := (δ + η) / z + z / (l * (1-l))
def wordBound (l t θ L δ η r z : ℝ) := (1-l) * t * (θ - slopeError l δ η z) - r*L

def centerBound (l t θ L δ η r z : ℝ) :=
  (1-t) * ((1-l) * slopeError l δ η z + 4*(1-l)*t/l + (δ+η)/t + r*(L/t+θ))

variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

/-- Both entropy estimates and the eligible-row divergence use the same tensor-power
input, completed mask and independent sprinkling. -/
theorem variable_width_budget (P : System p m d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin m)) (r z : ℝ) (hz : 0 < z) (extend : ∀ b,sites b⊆C b)
    (hN : 0<m) (k u l t θ L D δ η : ℝ) (size : mean (added C) l ≤ r) (hk : 0≤k) (hu : 0<u) (hu1 : u<1)
    (hl : l=u*(1+k*u)/(1+k*u^2)) (hlo : z<l) (hl1 : l<1)
    (ht : 0<t) (ht1 : 2*t<1) (hθ : θ=Real.log (1+k*u)) (θpos : 0≤θ)
    (hL : L=Real.log (p:ℝ)) (hD : D=Real.log (1+k*u^2))
    (radial : (∑ w : Fin m → ZMod p,u^(univ.filter (fun i => w i≠0)).card*Complex.normSq (ρ.matrix*P.W w).trace) ≤
      Real.exp ((m:ℝ)*(η+Real.log (1+k*u^2)/2)))
    (near : (m:ℝ)*(l*θ-D/2-δ)≤mean (deficit P ρ) l) :
    let f := deficit P ρ
    let r' := r/(m:ℝ)
    let divg := fun b c i => Affinity.relativeEntropy (state P ρ (Function.update (joinMask (bits (C b)) c) i true))
      (state P ρ (joinMask (bits (C b)) c))
    wordBound l t θ L δ η r' z ≤ gain C f l t ∧
    memory C f L l ≤ ShortfallBudget.memoryBound l θ L D δ r' ∧
    average C l t (fun b c i => divg b c i-θ)/(m:ℝ) ≤ centerBound l t θ L δ η r' z := by
  intro f rr divg
  have Npos : 0<(m:ℝ) := Nat.cast_pos.mpr hN
  have lpos := hz.trans hlo
  have t1 : t≤1 := by linarith
  have tilt := Contact.bellContact k u hk hu hu1
  dsimp only at tilt
  rw [←hl,←hθ,←hD] at tilt
  rw [add_comm η] at radial
  have n' : (m:ℝ)*(Contact.binaryKL l u+Real.log (1+k*u^2)/2-δ) ≤ mean f l := by
    rw [←hD,show Contact.binaryKL l u+D/2=l*θ-D/2 by linarith only [tilt]]
    exact near
  have total := total_gain_mean P ρ C extend r k u l t z δ η size
    hk hu hu1 hl hz hlo hl1 ht ht1 radial n'
  dsimp only at total
  rw [←hθ, ←hL] at total
  let e := slopeError l δ η z
  let A := sprinkled f (fun b => bits (C b)) l
  change (m:ℝ)*((1-l)*t)*(θ-e)-r*L ≤ A t-A 0 ∧
    t*deriv A t ≤ m*((1-l)*t*(θ+e)+4*(1-l)*t^2/l+δ+η)+r*L at total
  have rN : rr*(m:ℝ)=r := div_mul_cancel₀ _ Npos.ne'
  have completionCost := congrArg (fun x : ℝ => x*L) rN
  constructor
  · unfold gain
    rw [gain_eq]
    apply (le_div_iff₀ Npos).2
    dsimp only [wordBound]
    change _ ≤ A t-A 0
    nlinarith only [total.1, completionCost]
  constructor
  · let S (b : Mask) := ((C b).card*L-2*f (bits (C b)))/2
    have bal (b : Mask) : 2*S b≤(C b).card*L-2*f b := by
      have m := MaskLipschitz.nested P.U P.W P.card P.orth P.conj ρ (sites b) (C b) (extend b)
      change 0 ≤ (state P ρ (bits (sites b))).vonNeumann-(state P ρ (bits (C b))).vonNeumann ∧ _ at m
      rw [bits_sites] at m
      dsimp only [S,f,deficit]
      linarith only [m.1]
    have up := core_bound_mean l θ L D δ ⟨lpos.le,hl1.le⟩ (hL ▸ Real.log_natCast_nonneg p)
      C r extend size S f bal near
    have same (b : Mask) : 2*S b=(C b).card*L-2*f (bits (C b)) := by dsimp only [S]; ring
    simp_rw [same] at up
    apply (div_le_iff₀ Npos).2
    dsimp only [ShortfallBudget.memoryBound]
    nlinarith only [up, completionCost]
  · have relative := relative_entropy P ρ C l t
    change average C l t divg = (1-t)*deriv A t at relative
    have upper : t*average C l t divg ≤ (1-t)*(m*((1-l)*t*(θ+e)+4*(1-l)*t^2/l+δ+η)+r*L) := by
      rw [relative,mul_left_comm]
      exact mul_le_mul_of_nonneg_left total.2 (sub_nonneg.mpr t1)
    have c := centered_bound_mean C r l t θ e L δ η extend size ht t1 θpos divg upper
    apply (div_le_iff₀ Npos).2
    apply (le_of_mul_le_mul_left _ ht)
    refine c.trans_eq ?_
    unfold centerBound
    change _ = t*((1-t)*((1-l)*e+4*(1-l)*t/l+(δ+η)/t+rr*(L/t+θ))*(m:ℝ))
    rw [←rN]
    field_simp [ht.ne',lpos.ne']
    ring

end Nonadditivity.SMPhysicalRows
