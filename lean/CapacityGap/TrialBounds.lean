import CapacityGap.LocalChart
import CapacityGap.ShortfallBudget
import CapacityGap.QueryAccounting
import CapacityGap.RegularMasks

/-! Finite-block normalized entropy and divergence budgets on the original
physical input. All four expectations use the same completed core. -/
noncomputable section
namespace Nonadditivity.TrialBounds
open PhysicalSprinkling SprinkledMask MaskDerivative RegularMasks QueryAccounting LocalChart Finset
open scoped Classical
variable {N p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin N → Bool

theorem mean_const (l a : ℝ) : mean (fun _ : Mask => a) l = a := by
  change (∑ b : Mask,(∏ i,bit l (b i))*a)=a
  rw [←sum_mul,MaskCounts.normalized,one_mul]

theorem mean_scale (l a : ℝ) (f : Mask → ℝ) : mean (fun b => a*f b) l=a*mean f l := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

theorem mean_zero (f : Mask → ℝ) : mean f 0=f (fun _ => false) := by
  unfold mean
  rw [sum_eq_single (fun _ => false)]
  · simp [bit]
  · intro b _ hb
    obtain ⟨i,h⟩ := Function.ne_iff.mp hb
    have h' : b i=true := Bool.eq_true_of_not_eq_false h
    rw [prod_eq_zero (mem_univ i) (by simp [h',bit]),zero_mul]
  · simp

theorem gain_eq (f : Mask → ℝ) (C : Mask → Finset (Fin N)) (l t : ℝ) :
    joint l t (fun b c => f (joinMask (bits (C b)) c)-f (bits (C b))) =
      sprinkled f (fun b => bits (C b)) l t-sprinkled f (fun b => bits (C b)) l 0 := by
  have off (b : Mask) : mean (fun c => f (joinMask (bits (C b)) c)) 0=f (bits (C b)) := by
    rw [mean_zero]
    congr 1
    funext i
    simp [joinMask]
  have sub (v : ℝ) (a b : Mask → ℝ) : mean (fun i => a i-b i) v=mean a v-mean b v := by
    simp only [mean,mul_sub,Finset.sum_sub_distrib]
  unfold joint sprinkled
  simp_rw [off]
  simp_rw [sub,mean_const]

def gain (C : Mask → Finset (Fin N)) (f : Mask → ℝ) (l t : ℝ) :=
  joint l t (fun b c => f (joinMask (bits (C b)) c)-f (bits (C b)))/(N:ℝ)
def memory (C : Mask → Finset (Fin N)) (f : Mask → ℝ) (L l : ℝ) :=
  mean (fun b => (C b).card*L-2*f (bits (C b))) l/(N:ℝ)

theorem physical (P : System p N d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin N)) (r : ℕ) (extend : ∀ b,sites b⊆C b)
    (size : ∀ b,(C b).card-(sites b).card≤r) (hN : 0<N)
    (k u l t θ L D δ η : ℝ) (hk : 0≤k) (hu : 0<u) (hu1 : u<1)
    (hl : l=u*(1+k*u)/(1+k*u^2)) (hlo : ShortfallBudget.width<l) (hl1 : l<1)
    (ht : 0<t) (ht1 : 2*t<1) (hθ : θ=Real.log (1+k*u)) (θpos : 0≤θ)
    (hL : L=Real.log (p:ℝ)) (hD : D=Real.log (1+k*u^2))
    (radial : (∑ w : Fin N → ZMod p,u^(univ.filter (fun i => w i≠0)).card*Complex.normSq (ρ.matrix*P.W w).trace) ≤
      Real.exp ((N:ℝ)*(η+Real.log (1+k*u^2)/2)))
    (near : (N:ℝ)*(l*θ-D/2-δ)≤mean (deficit P ρ) l) :
    let f := deficit P ρ
    let r' := (r:ℝ)/(N:ℝ)
    let divg := fun b c i => Affinity.relativeEntropy (state P ρ (Function.update (joinMask (bits (C b)) c) i true))
      (state P ρ (joinMask (bits (C b)) c))
    ShortfallBudget.wordBound l t θ L δ η r' ≤ gain C f l t ∧
    memory C f L l ≤ ShortfallBudget.memoryBound l θ L D δ r' ∧
    average C l t (fun b c i => divg b c i-θ)/(N:ℝ) ≤ ShortfallBudget.centerBound l t θ L δ η r' := by
  intro f rr divg
  have Npos : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have zpos : 0<ShortfallBudget.width := by norm_num [ShortfallBudget.width]
  have lpos := zpos.trans hlo
  have t1 : t≤1 := by linarith
  have tilt := Contact.bellContact k u hk hu hu1
  dsimp only at tilt
  rw [←hl,←hθ,←hD] at tilt
  rw [add_comm η] at radial
  have n' : (N:ℝ)*(Contact.binaryKL l u+Real.log (1+k*u^2)/2-δ) ≤ mean f l := by
    rw [←hD,show Contact.binaryKL l u+D/2=l*θ-D/2 by linarith only [tilt]]
    exact near
  have total := total_gain P ρ C extend r size k u l t ShortfallBudget.width δ η
    hk hu hu1 hl zpos hlo hl1 ht ht1 radial n'
  dsimp only at total
  rw [←hθ, ←hL] at total
  let e := ShortfallBudget.slopeError l δ η
  let A := sprinkled f (fun b => bits (C b)) l
  change (N:ℝ)*((1-l)*t)*(θ-e)-(r:ℝ)*L ≤ A t-A 0 ∧
    t*deriv A t ≤ N*((1-l)*t*(θ+e)+4*(1-l)*t^2/l+δ+η)+(r:ℝ)*L at total
  have rN : rr*(N:ℝ)=r := div_mul_cancel₀ _ Npos.ne'
  have completionCost := congrArg (fun x : ℝ => x*L) rN
  constructor
  · unfold gain
    rw [gain_eq]
    apply (le_div_iff₀ Npos).2
    dsimp only [ShortfallBudget.wordBound]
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
    have up := MemoryBudget.core_bound l θ L D δ ⟨lpos.le,hl1.le⟩ (hL ▸ Real.log_natCast_nonneg p)
      C r extend size S f bal near
    have same (b : Mask) : 2*S b=(C b).card*L-2*f (bits (C b)) := by dsimp only [S]; ring
    simp_rw [same] at up
    apply (div_le_iff₀ Npos).2
    dsimp only [ShortfallBudget.memoryBound]
    nlinarith only [up, completionCost]
  · have relative := relative_entropy P ρ C l t
    change average C l t divg = (1-t)*deriv A t at relative
    have upper : t*average C l t divg ≤ (1-t)*(N*((1-l)*t*(θ+e)+4*(1-l)*t^2/l+δ+η)+(r:ℝ)*L) := by
      rw [relative,mul_left_comm]
      exact mul_le_mul_of_nonneg_left total.2 (sub_nonneg.mpr t1)
    have c := centered_bound C r extend size l t θ e L δ η ⟨lpos.le,hl1.le⟩ ht t1 θpos divg upper
    apply (div_le_iff₀ Npos).2
    apply (le_of_mul_le_mul_left _ ht)
    refine c.trans_eq ?_
    unfold ShortfallBudget.centerBound
    change _ = t*((1-t)*((1-l)*e+4*(1-l)*t/l+(δ+η)/t+rr*(L/t+θ))*(N:ℝ))
    rw [←rN]
    field_simp [ht.ne',lpos.ne']
    ring
end Nonadditivity.TrialBounds
