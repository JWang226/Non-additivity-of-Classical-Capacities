import CapacityGap.EnlargedContact
import CapacityGap.MaskLipschitz
import CapacityGap.ContactIncrement

/-! Enlarged-mask entropy comparisons for actual Kraus outputs of one fixed
input. The core can depend on the first mask. -/
noncomputable section
namespace Nonadditivity.PhysicalSprinkling
open Entropy Channels Finset MaskDerivative SprinkledMask Contact
open scoped Matrix
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool
local notation "V" => Fin m → ZMod p

def sites (b : Mask) := univ.filter fun i => b i=true
def bits (s : Finset (Fin m)) : Mask := fun i => decide (i∈s)

theorem bits_sites (b : Mask) : bits (sites b) = b := by funext i; simp [bits,sites]
theorem sites_bits (a : Finset (Fin m)) : sites (bits a)=a := by ext i; simp [bits,sites]
theorem sites_join (a b : Mask) : sites (joinMask a b) = sites a ∪ sites b := by ext i; simp [sites,joinMask]

structure System (p m : ℕ) (d : Type*) [NeZero p] [Fintype d] [DecidableEq d] where
  U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)
  W : (Fin m → ZMod p) → Matrix d d ℂ
  card : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2
  orth : ∀ v w, ((W v)ᴴ*W w).trace = if v=w then (Fintype.card d:ℂ) else 0
  conj : ∀ y v, (U y : Matrix d d ℂ)ᴴ*W v*(U y : Matrix d d ℂ) =
    ZMod.stdAddChar (∑ i, y i*v i) • W v
  mul : ∀ y z, ∃ c : ℂ, Complex.normSq c=1 ∧ (U y : Matrix d d ℂ)*U z=c • (U (y+z):Matrix d d ℂ)

variable (P : System p m d) (ρ : DensityMatrix d)
def state (b : Mask) := (MaskAction.conditionalChannel b P.U).output ρ
def deficit (b : Mask) := Real.log (Fintype.card d)-(state P ρ b).vonNeumann

theorem cost (core : Mask → Finset (Fin m)) (hcore : ∀ b, sites b ⊆ core b)
    (r : ℕ) (hr : ∀ b, (core b).card-(sites b).card ≤ r) (b c : Mask) :
    let gap := deficit P ρ (joinMask (bits (core b)) c)-deficit P ρ (joinMask b c)
    0 ≤ gap ∧ gap ≤ (r:ℝ)*Real.log p := by
  let a := joinMask b c
  let z := joinMask (bits (core b)) c
  have incl : sites a ⊆ sites z := by
    simp only [a,z,sites_join,sites_bits]
    exact Finset.union_subset_union (hcore b) (Subset.rfl)
  have diff : sites z \ sites a ⊆ core b \ sites b := by
    simp only [a,z,sites_join,sites_bits]
    intro x hx
    simp only [mem_sdiff,mem_union,not_or] at hx ⊢
    exact ⟨hx.1.resolve_right hx.2.2,hx.2.1⟩
  have cnt := card_le_card diff
  rw [card_sdiff_of_subset incl,card_sdiff_of_subset (hcore b)] at cnt
  have limit : (((sites z).card-(sites a).card:ℕ):ℝ) ≤ r := by exact_mod_cast cnt.trans (hr b)
  have bound := MaskLipschitz.nested P.U P.W P.card P.orth P.conj ρ _ _ incl
  let A := fun x => (state P ρ (bits x)).vonNeumann
  change 0 ≤ A (sites a)-A (sites z) ∧ A (sites a)-A (sites z) ≤ _ at bound
  dsimp only [A] at bound
  simp only [bits_sites] at bound
  have logpos := Real.log_natCast_nonneg p
  change 0 ≤ deficit P ρ z-deficit P ρ a ∧ deficit P ρ z-deficit P ρ a ≤ _
  unfold deficit
  constructor <;> linarith only [bound.1,bound.2,mul_le_mul_of_nonneg_right limit logpos]

theorem radial_upper (k u v η : ℝ) (hv : 0<v) (hv' : v<1) (hu : 0<u) (hu' : u<1)
    (radial : (∑ w : V, u^(univ.filter (fun i => w i≠0)).card*Complex.normSq (ρ.matrix*P.W w).trace) ≤
      Real.exp ((m:ℝ)*(Real.log (1+k*u^2)/2+η))) :
    mean (deficit P ρ) v ≤ (m:ℝ)*(binaryKL v u+Real.log (1+k*u^2)/2+η) := by
  let sup (w : V) := univ.filter fun i => w i≠0
  have mask (b : Mask) (w : V) : ((state P ρ b).matrix*P.W w).trace =
      if ∀ i ∈ sup w, b i=true then (ρ.matrix*P.W w).trace else 0 := by
    simpa [state,sup] using MaskAction.conditional_coefficient P.U P.W P.conj b ρ.matrix w
  have h := MaskedPurity.entropyFromMaskedCoefficients P.W P.card P.orth ρ (state P ρ) sup mask hv hv' hu hu' radial
  change mean (deficit P ρ) v ≤ (m:ℝ)*binaryKL v u + (m:ℝ)*(Real.log (1+k*u^2)/2+η) at h
  linarith only [h]

theorem eligible_identity (b : Mask) (i : Fin m) (hi : b i=false) :
    Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ b) =
      deficit P ρ (Function.update b i true)-deficit P ρ b := by
  have h := MaskIncrement.adjacent_entropy P.U P.W P.card P.orth P.conj P.mul b i ρ
  change Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ (Function.update b i false)) =
    (state P ρ (Function.update b i false)).vonNeumann-(state P ρ (Function.update b i true)).vonNeumann at h
  rw [← hi,Function.update_eq_self] at h
  unfold deficit
  linarith only [h]

theorem total_gain (core : Mask → Finset (Fin m)) (hcore : ∀ b, sites b ⊆ core b)
    (r : ℕ) (hr : ∀ b, (core b).card-(sites b).card ≤ r)
    (k u l t z δ η : ℝ) (hk : 0≤k) (hu : 0<u) (hu' : u<1)
    (hl : l = u*(1+k*u)/(1+k*u^2)) (hz : 0<z) (hzl : z<l) (hl1 : l<1)
    (ht : 0<t) (ht' : 2*t<1)
    (radial : (∑ w : V, u^(univ.filter (fun i => w i≠0)).card*Complex.normSq (ρ.matrix*P.W w).trace) ≤
      Real.exp ((m:ℝ)*(Real.log (1+k*u^2)/2+η)))
    (near : (m:ℝ)*(binaryKL l u+Real.log (1+k*u^2)/2-δ) ≤ mean (deficit P ρ) l) :
    let f := deficit P ρ
    let A := sprinkled f (fun b => bits (core b)) l
    let e := (δ+η)/z+z/(l*(1-l))
    (m:ℝ)*((1-l)*t)*(Real.log (1+k*u)-e)-(r:ℝ)*Real.log p ≤ A t-A 0 ∧
      t*deriv A t ≤ (m:ℝ)*((1-l)*t*(Real.log (1+k*u)+e)+4*(1-l)*t^2/l+δ+η)+(r:ℝ)*Real.log p := by
  let f := deficit P ρ
  let C (b : Mask) := bits (core b)
  let A := sprinkled f C l
  let B := binaryKL l u+Real.log (1+k*u^2)/2
  let θ := Real.log (1+k*u)
  let e := (δ+η)/z+z/(l*(1-l))
  have hl0 := hz.trans hzl
  have cv := MaskConvexity.deficit_convex P.U P.W P.card P.orth P.conj P.mul ρ
  have hsec := MaskConvexity.deficit_supermodular P.U P.W P.card P.orth P.conj P.mul ρ
  have cvA := SprinkledMask.convex f C l ⟨hl0.le,hl1.le⟩ hsec
  have ds := ContactIncrement.missing_divergence P.U P.W P.card P.orth P.conj P.mul ρ
    k u l z η δ hk hu hu' hl hz hzl hl1 radial near
  have form (b : Mask) : (∑ i, if b i then 0 else Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ b)) =
      ∑ i, if b i then 0 else f (Function.update b i true)-f b := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : b i <;> simp [h,eligible_identity P ρ,f]
  change (1-l)*(m:ℝ)*(θ-e) ≤ mean (fun b => ∑ i, if b i then 0 else
    Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ b)) l at ds
  simp_rw [form] at ds
  rw [eligible_slope,mul_assoc] at ds
  have slope := (mul_le_mul_iff_of_pos_left (sub_pos.mpr hl1)).mp ds
  have cp (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
      0 ≤ A s-mean f (l+(1-l)*s) ∧ A s-mean f (l+(1-l)*s) ≤ (r:ℝ)*Real.log p :=
    SprinkledMask.coupling f C l s _ ⟨hl0.le,hl1.le⟩ hs (cost P ρ core hcore r hr)
  apply EnlargedContact.secants (mean f) A l t B θ m δ η e ((r:ℝ)*Real.log p)
    hl0 hl1 ht ht'.le (Nat.cast_nonneg _) cv cvA (mean_hasDerivAt f l).differentiableAt
    (EnlargedContact.derivative f C l t).differentiableAt near slope
  · exact sub_nonneg.mp (cp t ⟨ht.le,by linarith⟩).1
  · have h := (cp 0 ⟨le_rfl,zero_le_one⟩).2
    simp only [mul_zero,add_zero] at h
    linarith only [h]
  · let v := l+(1-l)*(2*t)
    have vpos : 0<v := by dsimp [v]; positivity
    have vlt : v<1 := by dsimp [v]; nlinarith only [mul_pos (sub_pos.mpr hl1) (sub_pos.mpr ht')]
    have upper := radial_upper P ρ k u v η vpos vlt hu hu' radial
    have cmp := MaskContact.fixed_tilt_tangent k u hk hu hu'
    rw [← hl] at cmp
    have c := mul_le_mul_of_nonneg_left (cmp v vpos vlt) (Nat.cast_nonneg m : (0:ℝ)≤_)
    have cc := (cp (2*t) ⟨by positivity,ht'.le⟩).2
    have vl : v-l=2*(1-l)*t := by dsimp [v]; ring
    rw [vl] at c
    change A (2*t)-mean f v ≤ _ at cc
    change mean f v ≤ _ at upper
    dsimp only [B,θ]
    nlinarith only [cc,upper,c]

end Nonadditivity.PhysicalSprinkling
