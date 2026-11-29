import CapacityGap.CollisionAffinity
import CapacityGap.LogRatio

/-! Physical tests for one extra retained coordinate, uniformly over blocklengths. -/
noncomputable section
universe u
namespace Nonadditivity.LocalTests
open Entropy Channels Collision Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

/-- The block and its actual Kraus family, completed cores, and input. The ambient
space and the number of tensor copies may vary independently at each index. -/
structure Block (p : ℕ) [NeZero p] where
  m : ℕ
  positive_size : 0 < m
  d : Type u
  [fin : Fintype d]
  [dec : DecidableEq d]
  [nonempty : Nonempty d]
  U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)
  W : (Fin m → ZMod p) → Matrix d d ℂ
  mul_phase : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
    (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ)
  card : Fintype.card (Fin m → ZMod p) = Fintype.card d^2
  orth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0
  conj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
    ZMod.stdAddChar (∑ i, y i*v i) • W v
  ρ : DensityMatrix d
  full_rank : ρ.matrix.PosDef
  C : (Fin m → Bool) → Finset (Fin m)
  contains : ∀ t, trueSites t ⊆ C t

attribute [instance] Block.fin Block.dec Block.nonempty
variable {p : ℕ} [NeZero p]

namespace Block
variable (X : Block.{u} p)
abbrev Mask := Fin X.m → Bool
abbrev rest (t : X.Mask) := {i : Fin X.m // i ∉ X.C t}
abbrev Query := (t : X.Mask) × X.rest t
abbrev mat := Matrix X.d X.d ℂ

def mask (S : Finset (Fin X.m)) : X.Mask := fun i => decide (i ∈ S)
def core (t : X.Mask) := coreState X.U X.ρ (X.C t)
def extra (i : X.Query) := coreState X.U X.ρ (insert i.2.val (X.C i.1))
def channel (t : X.Mask) := MaskAction.conditionalChannel (X.mask (X.C t)) X.U
def extendedChannel (i : X.Query) := MaskAction.conditionalChannel (X.mask (insert i.2.val (X.C i.1))) X.U
def weight (l : ℝ) (i : X.Query) := Tilt.maskMass l i.1 / (X.m:ℝ)
def mean (l : ℝ) (f : X.Query → ℝ) := ∑ i, X.weight l i*f i
def completionRate (l : ℝ) := (∑ t, Tilt.maskMass l t*(((X.C t).card-(trueSites t).card:ℕ):ℝ))/(X.m:ℝ)
def defect (l K : ℝ) := X.mean l (fun i => Affinity.collision (X.extra i) (X.core i.1)/K-1-
  (Affinity.relativeEntropy (X.extra i) (X.core i.1)-Real.log K))
def loss (l K : ℝ) := X.mean l (fun i => FineWindow.logRatioLoss (X.extra i) (X.core i.1) K)

def radial (k η : ℝ) := ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
  (∑ j, z^(Finset.univ.filter (fun i => j i ≠ 0)).card*Complex.normSq (X.ρ.matrix*X.W j).trace) ≤
    Real.exp ((X.m:ℝ)*(η+Real.log (1+k*z^2)/2))
def saturated (k u l K δ : ℝ) := (X.m:ℝ)*(l*Real.log K-Real.log (1+k*u^2)/2-δ) ≤
  ∑ t : X.Mask, Tilt.maskMass l t*(Real.log (Fintype.card X.d)-(coreState X.U X.ρ (trueSites t)).vonNeumann)

theorem mean_eq (l : ℝ) (f : X.Query → ℝ) : X.mean l f =
    (∑ t, Tilt.maskMass l t*∑ j : X.rest t, f ⟨t,j⟩)/(X.m:ℝ) := by
  simp only [mean,weight,Fintype.sum_sigma,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weight_nonneg (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) (i : X.Query) : 0 ≤ X.weight l i :=
  div_nonneg (Finset.prod_nonneg (fun j _ => by cases i.1 j <;> simp [hl,hl1])) (Nat.cast_nonneg _)

theorem total_weight (l : ℝ) : (∑ i : X.Query, X.weight l i) = 1-l-X.completionRate l := by
  have hw : (∑ t : X.Mask, Tilt.maskMass l t) = 1 := by
    change (∑ t : Fin X.m → Bool, ∏ i, if t i then l else 1-l) = 1
    rw [←Fintype.prod_sum (fun (_ : Fin X.m) (v : Bool) => if v then l else 1-l)]
    simp
  have size (t : X.Mask) : (Fintype.card (X.rest t):ℝ) = (X.m:ℝ)-((trueSites t).card:ℝ)-(((X.C t).card-(trueSites t).card:ℕ):ℝ) := by
    have h1 := Finset.card_le_card (X.contains t)
    have h2 : (X.C t).card ≤ X.m := by simpa using Finset.card_le_univ (X.C t)
    simp only [rest,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,Nat.cast_sub h1,Nat.cast_sub h2]
    ring
  have eq := X.mean_eq l (fun _ => 1)
  simp only [mean,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at eq
  rw [eq]
  simp only [size,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw,one_mul,mean_trueSites_card]
  dsimp only [completionRate]
  field_simp [(Nat.cast_pos.mpr X.positive_size : (0:ℝ) < X.m).ne']

theorem weight_le_one (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) : (∑ i : X.Query, X.weight l i) ≤ 1 := by
  have H : 0 ≤ X.completionRate l := div_nonneg (Finset.sum_nonneg (fun t _ =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => by cases t j <;> simp [hl,hl1])) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  rw [X.total_weight]
  linarith only [H,hl]

private theorem nested (S T : Finset (Fin X.m)) (h : S ⊆ T) :
    (MaskAction.conditionalChannel (X.mask S) X.U).output (coreState X.U X.ρ T) = coreState X.U X.ρ S ∧
    (MaskAction.conditionalChannel (X.mask T) X.U).output (coreState X.U X.ρ S) = coreState X.U X.ρ S := by
  have small : (fun i => X.mask S i && X.mask T i) = X.mask S := by
    funext i
    by_cases hi : i ∈ S <;> simp [mask,hi,fun h' : i ∈ S => h h']
  have large : (fun i => X.mask T i && X.mask S i) = X.mask S := by simpa only [Bool.and_comm] using small
  constructor
  · exact (MaskIntersection.compose X.U X.W X.card X.orth X.conj _ _ X.ρ).trans
      (congrArg (fun b => (MaskAction.conditionalChannel b X.U).output X.ρ) small)
  · exact (MaskIntersection.compose X.U X.W X.card X.orth X.conj _ _ X.ρ).trans
      (congrArg (fun b => (MaskAction.conditionalChannel b X.U).output X.ρ) large)

theorem erase_extra (i : X.Query) : (X.channel i.1).output (X.extra i) = X.core i.1 :=
  (X.nested _ _ (Finset.subset_insert _ _)).1

theorem dominate (i : X.Query) : (X.extra i).matrix ≤ (p:ℝ) • (X.core i.1).matrix := by
  have mask_eq : Function.update (X.mask (X.C i.1)) i.2.val true = X.mask (insert i.2.val (X.C i.1)) := by
    funext j
    by_cases h : j=i.2.val
    · subst j; simp [mask]
    · simp [mask,h]
  have hi := MaskAffinity.adjacent_domination X.U (X.mask (X.C i.1)) i.2.val X.ρ
  rw [mask_eq] at hi
  exact hi

/-- Finite spectral tests pack pointwise and commute with the enlarged-core
Kraus operators. Their true mean rejection depends only on the physical loss. -/
theorem finite_tests (K l ω : ℝ) (q : ℕ) (hK : 1 ≤ K) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hω : 0 < ω) (hq : 0 < q) :
    ∃ P : X.Query → X.mat,
      (∀ i, 0 ≤ P i ∧ P i ≤ 1 ∧ (X.channel i.1).map (P i) ≤ (K⁻¹ * Real.exp ω) • (1 : X.mat) ∧
        ∀ y, Commute (P i) ((X.extendedChannel i).kraus y)) ∧
      X.mean l (fun i => 1-((X.extra i).matrix*P i).trace.re) ≤ 2/(q:ℝ)+(2/ω)*X.loss l K := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  let σ := ω / (q:ℝ)
  have hwidth : (q:ℝ)*σ = ω := by dsimp [σ]; field_simp
  obtain ⟨n,τ,υ,tests,reject⟩ := FineWindow.mean_window_test (fun _ : X.Query => X.d)
    (fun _ => Fin X.m → ZMod p) (fun i => X.channel i.1) X.extra K σ q hK (div_pos hω hq') hq
    (fun i y => MaskCore.mask_core_commutes X.U X.mul_phase _ (X.extra i) y)
    (M := fun _ => (p:ℝ)) (fun i => by rw [X.erase_extra]; exact X.dominate i)
    (X.weight l) (X.weight_nonneg l hl hl1) (X.weight_le_one l hl hl1)
  simp only [X.erase_extra,hwidth] at tests reject
  refine ⟨fun i => Affinity.binnedEffect (X.extra i) (X.core i.1) (τ i) (υ i),fun i => ?_,reject⟩
  refine ⟨(tests i).1,(tests i).2.1,(tests i).2.2,fun y => ?_⟩
  apply FineWindow.binned_commutes
  · exact MaskCore.mask_core_commutes X.U X.mul_phase _ X.ρ _
  · have fixed := (X.nested _ _ (Finset.subset_insert i.2.val (X.C i.1))).2
    change (X.extendedChannel i).output (X.core i.1) = X.core i.1 at fixed
    rw [←fixed]
    exact MaskCore.mask_core_commutes X.U X.mul_phase _ _ _


/-- Continuous finite-size upper bound. The last three arguments are the two
input slacks, normalized completion size, and reciprocal number of coordinates. -/
def major (p : ℕ) (K k u l s z : ℝ) (q : ℕ) (h c v : ℝ) :=
  let a := s*(1-((p:ℝ)/K-2)*s)
  let A := (1-1/K)^2 + k/K^2
  (h + A*(1+k*u^2)*((1-l)*s)^2/2 + Real.log ((p:ℝ)*K)*c + 2*q*v +
    (((p:ℝ)/K-1)*s^2+a*(6*(p:ℝ)^2/q)/K)*(1-l-c))/a +
    (1-l)*(h/z+z/(l*(1-l))) + (Real.log p-Real.log K)*c

theorem finite_defect (K k u l s z δ η : ℝ) (q : ℕ) (hq : 0 < q) (hk : 0 ≤ k)
    (hu : 0 < u) (hu1 : u < 1) (hK : K = 1+k*u) (hl : l=u*K/(1+k*u^2))
    (hl0 : 0 ≤ l) (hl1 : l < 1) (hz : 0 < z) (hzl : z < l) (hs : 0 < s)
    (hs' : s ≤ 1/2) (hslin : 0 < 1-((p:ℝ)/K-2)*s) (hrad : X.radial k η) (hsat : X.saturated k u l K δ) :
    X.defect l K ≤ major p K k u l s z q (η+δ) (X.completionRate l) (X.m:ℝ)⁻¹ := by
  classical
  let r := fun t => Fintype.card (X.rest t)
  let e := fun t => (Fintype.equivFin (X.rest t)).symm
  have coreBound := conditional_defect_bound X.positive_size X.U X.mul_phase X.W X.card X.orth X.conj
    X.ρ X.full_rank X.C r e X.contains hq hk hu hu1 hK hl hl0 hl1 hz hzl hs hs' hslin hrad hsat
  let f := fun i : X.Query => Affinity.collision (X.extra i) (X.core i.1)/K-1-
    (Affinity.relativeEntropy (X.extra i) (X.core i.1)-Real.log K)
  have eqS (t : X.Mask) : (∑ j : Fin (r t), f ⟨t,e t j⟩) = ∑ j : X.rest t, f ⟨t,j⟩ :=
    Equiv.sum_comp (e t) (fun j => f ⟨t,j⟩)
  have R : (∑ t : X.Mask, Tilt.maskMass l t*(r t:ℝ))/(X.m:ℝ) = 1-l-X.completionRate l := by
    have bound := X.mean_eq l (fun _ => 1)
    simp only [mean,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bound
    rw [X.total_weight] at bound
    simpa only [r,mul_one] using bound.symm
  let D := ∑ t : X.Mask, Tilt.maskMass l t*(((X.C t).card-(trueSites t).card:ℕ):ℝ)
  let R' := ∑ t : X.Mask, Tilt.maskMass l t*(r t:ℝ)
  let a := s*(1-((p:ℝ)/K-2)*s)
  let A := (1-1/K)^2 + k/K^2
  change (∑ t, Tilt.maskMass l t*(∑ j : Fin (r t),f ⟨t,e t j⟩))/(X.m:ℝ) ≤
    (((X.m:ℝ)*(η+δ+A*(1+k*u^2)*((1-l)*s)^2/2) + Real.log ((p:ℝ)*K)*D+2*q+
      (((p:ℝ)/K-1)*s^2+a*(6*(p:ℝ)^2/q)/K)*R')/(X.m:ℝ))/a +
      (1-l)*((δ+η)/z+z/(l*(1-l))) + (Real.log p-Real.log K)*D/(X.m:ℝ) at coreBound
  simp_rw [eqS] at coreBound
  change X.mean l f ≤ _
  rw [X.mean_eq]
  apply coreBound.trans_eq
  change R'/(X.m:ℝ) = _ at R
  have hD : D/(X.m:ℝ) = X.completionRate l := rfl
  have hm : (X.m:ℝ) ≠ 0 := (Nat.cast_pos.mpr X.positive_size).ne'
  have num (v x y : ℝ) : ((X.m:ℝ)*v+x*D+2*q+y*R')/(X.m:ℝ) =
      v+x*X.completionRate l+2*q*(X.m:ℝ)⁻¹+y*(1-l-X.completionRate l) := by
    rw [←R,←hD]
    field_simp
  rw [num,mul_div_assoc (Real.log p-Real.log K),hD,add_comm δ η]
  rfl


/-- Commutation of a local effect with the enlarged-core Kraus operators
puts the effect in the range of the enlarged-core conditional expectation. -/
theorem fixed_of_commutes (i : X.Query) (P : X.mat)
    (h : ∀ y, Commute P ((X.extendedChannel i).kraus y)) : (X.extendedChannel i).map P = P := by
  let T := X.extendedChannel i
  have unital : T.map 1 = 1 := by
    have weights : (∑ _ : Fin X.m → ZMod p, ((1/(Fintype.card (Fin X.m → ZMod p):ℝ):ℝ):ℂ)) = 1 := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,
        Complex.ofReal_natCast]
      field_simp [Fintype.card_ne_zero]
    have cancel (y : Fin X.m → ZMod p) : (X.U y : X.mat)*(X.U y : X.mat)ᴴ = 1 :=
      Unitary.coe_mul_star_self (X.U y)
    simp only [T,extendedChannel,MaskAction.conditionalChannel,KrausChannel.uniformUnitary,
      KrausChannel.randomUnitary_map,Matrix.mul_one,cancel,
      ←Finset.sum_smul,weights,one_smul]
  calc
    _ = ∑ y, P*(T.kraus y*1*(T.kraus y)ᴴ) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Matrix.mul_one,←Matrix.mul_assoc,(h y).eq]
    _ = P*T.map 1 := by simp only [KrausChannel.map,Matrix.mul_sum]
    _ = P := by rw [unital,Matrix.mul_one]

/-- The actual expected completion rate is bounded by the maximal number of
added sites per coordinate, independent of the blocklength. -/
theorem completion_le (l c : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (h : ∀ t : X.Mask, (((X.C t).card-(trueSites t).card:ℕ):ℝ) ≤ c*(X.m:ℝ)) : X.completionRate l ≤ c := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun t _ => mul_le_mul_of_nonneg_left (h t)
    (show 0 ≤ Tilt.maskMass l t from Finset.prod_nonneg fun i _ => by cases t i <;> simp [hl,hl1]))
  have hw : (∑ t : X.Mask, Tilt.maskMass l t) = 1 := by
    change (∑ t : Fin X.m → Bool, ∏ i, if t i then l else 1-l) = 1
    rw [←Fintype.prod_sum (fun (_ : Fin X.m) (v : Bool) => if v then l else 1-l)]
    simp
  dsimp only [completionRate]
  apply (div_le_iff₀ (Nat.cast_pos.mpr X.positive_size)).2
  simpa only [←Finset.sum_mul,hw,one_mul] using H

theorem completion_nonneg (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) : 0 ≤ X.completionRate l :=
  div_nonneg (Finset.sum_nonneg (fun t _ =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => by cases t j <;> simp [hl,hl1])) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

end Block

private def step (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

private theorem step_pos (j : ℕ) : 0 < step j := by dsimp [step]; positivity

private theorem step_zero : Tendsto step atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Pinching resolution, sprinkling, and contact slopes are fixed before the
block index is sent to infinity. The remaining error then tends to zero. -/
private theorem choose_parameters (p : ℕ) (K k u l ε : ℝ) (hl : 0 < l) (hl1 : l < 1)
    (he : 0 < ε) : ∃ (q : ℕ) (s : ℝ), 0 < q ∧ 0 < s ∧ s < l ∧ s ≤ 1/2 ∧
      0 < 1-((p:ℝ)/K-2)*s ∧ Block.major p K k u l s s q 0 0 0 < ε := by
  let D := (p:ℝ)/K-2
  let M := ((1-1/K)^2+k/K^2)*(1+k*u^2)*(1-l)^2/2
  let N := (p:ℝ)/K-1
  let H := 6*(p:ℝ)^2/K
  let A := M+N*(1-l)
  let B := H*(1-l)+(1-l)/(l*(1-l))
  let f (s : ℝ) := A*s/(1-D*s)+B*s
  have hden : Tendsto (fun j => 1-D*step j) atTop (nhds 1) := by
    simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub (step_zero.const_mul D)
  have fl : Tendsto (fun j => f (step j)) atTop (nhds 0) := by
    simpa only [f,mul_zero,zero_div,zero_add] using
      (((step_zero.const_mul A).div hden one_ne_zero).add (step_zero.const_mul B))
  have ev := (fl.eventually_lt_const he).and ((hden.eventually_const_lt (by norm_num : (0:ℝ)<1)).and
    ((step_zero.eventually_lt_const hl).and (step_zero.eventually_lt_const (by norm_num : (0:ℝ)<1/2))))
  obtain ⟨j,hj⟩ := ev.exists
  refine ⟨j+1,step j,by omega,step_pos j,hj.2.2.1,hj.2.2.2.le,hj.2.1,?_⟩
  apply lt_of_eq_of_lt _ hj.1
  have hq : (6*(p:ℝ)^2/(j+1:ℕ))/K = H*step j := by
    dsimp [H,step]; push_cast; ring
  have hM : ((1-1/K)^2+k/K^2)*(1+k*u^2)*((1-l)*step j)^2/2 = M*(step j)^2 := by dsimp [M]; ring
  simp only [Block.major,zero_add,mul_zero,add_zero,sub_zero,zero_div,hM]
  rw [mul_div_assoc (step j*(1-D*step j)),hq]
  change (M*(step j)^2+(N*(step j)^2+step j*(1-D*step j)*(H*step j))*(1-l))/(step j*(1-D*step j)) +
    (1-l)*(step j/(l*(1-l))) = (M+N*(1-l))*step j/(1-D*step j)+(H*(1-l)+(1-l)/(l*(1-l)))*step j
  generalize hstep : step j = x
  have hx : 0 < x := hstep ▸ step_pos j
  have hd : 0 < 1-D*x := hstep ▸ hj.2.1
  generalize hyd : 1-D*x = y at hd ⊢
  field_simp [hx.ne',hd.ne',hl.ne',(sub_pos.mpr hl1).ne']
  ring

set_option maxHeartbeats 800000 in
/-- The normalized physical defect has vanishing upper limit for every
sequence of blocklengths at the same p and contact point. -/
theorem defect_vanish (X : ℕ → Block.{u} p) (K k u l : ℝ) (δ η : ℕ → ℝ)
    (hk : 0 ≤ k) (hu : 0 < u) (hu1 : u < 1) (hK : K = 1+k*u) (hl : l=u*K/(1+k*u^2))
    (hl0 : 0 < l) (hl1 : l < 1) (hδ : Tendsto δ atTop (nhds 0)) (hη : Tendsto η atTop (nhds 0))
    (hm : Tendsto (fun n => ((X n).m:ℝ)⁻¹) atTop (nhds 0))
    (hc : Tendsto (fun n => (X n).completionRate l) atTop (nhds 0))
    (hrad : ∀ n, (X n).radial k (η n)) (hsat : ∀ n, (X n).saturated k u l K (δ n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (X n).defect l K ≤ ε := by
  intro ε he
  obtain ⟨q,s,hq,hs,hsl,hs',hd,hr⟩ := choose_parameters p K k u l ε hl0 hl1 he
  have hh : Tendsto (fun n => η n+δ n) atTop (nhds 0) := by simpa only [add_zero] using hη.add hδ
  have hmj : Tendsto (fun n => Block.major p K k u l s s q (η n+δ n) ((X n).completionRate l) ((X n).m:ℝ)⁻¹) atTop
      (nhds (Block.major p K k u l s s q 0 0 0)) := by
    let f (x : ℝ × ℝ × ℝ) := Block.major p K k u l s s q x.1 x.2.1 x.2.2
    have cont : Continuous f := by dsimp only [f,Block.major]; fun_prop
    let v := fun n => (η n+δ n,(X n).completionRate l,((X n).m:ℝ)⁻¹)
    change Tendsto (f ∘ v) atTop (nhds (f (0,0,0)))
    exact (cont.tendsto _).comp (hh.prodMk_nhds (hc.prodMk_nhds hm))
  filter_upwards [hmj.eventually_lt_const hr] with n hn
  exact ((X n).finite_defect K k u l s s (δ n) (η n) q hq hk hu hu1 hK hl hl0.le hl1 hs hsl hs hs' hd (hrad n) (hsat n)).trans hn.le


/-- A positive null sequence has a decreasing null majorant. -/
private theorem decreasing_majorant (f : ℕ → ℝ) (hf : Tendsto f atTop (nhds 0)) (hp : ∀ n, 0 < f n) :
    ∃ g : ℕ → ℝ, Antitone g ∧ Tendsto g atTop (nhds 0) ∧ ∀ n, f n ≤ g n := by
  let T := fun n => f '' Set.Ici n
  have ne (n : ℕ) : (T n).Nonempty := ⟨f n,n,le_refl n,rfl⟩
  have bd (n : ℕ) : BddAbove (T n) := hf.bddAbove_range.mono (Set.image_subset_range _ _)
  have le (n : ℕ) : f n ≤ sSup (T n) := le_csSup (bd n) ⟨n,le_refl n,rfl⟩
  refine ⟨fun n => sSup (T n),?_,?_,le⟩
  · intro n m hnm
    exact csSup_le_csSup (bd n) (ne m) (Set.image_mono (Set.Ici_subset_Ici.mpr hnm))
  · apply tendsto_order.2
    refine ⟨fun r hr => Eventually.of_forall (fun n => hr.trans ((hp n).trans_le (le n))),?_⟩
    intro r hr
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hf.eventually_lt_const (show 0 < r/2 by positivity))
    filter_upwards [eventually_ge_atTop n] with m hm
    apply lt_of_le_of_lt (csSup_le (ne m) ?_) (show r/2 < r by linarith)
    rintro _ ⟨j,hmj,rfl⟩
    exact (hn j (hm.trans hmj)).le

/-- The actual states, packing map, and enlarged-mask symmetries all occur in
the same theorem. Widths decrease to zero, with a single width per block. -/
theorem local_tests (X : ℕ → Block.{u} p) (K k u l : ℝ) (δ η : ℕ → ℝ)
    (hk : 0 ≤ k) (hu : 0 < u) (hu1 : u < 1) (hK : K = 1+k*u) (hl : l=u*K/(1+k*u^2))
    (hl0 : 0 < l) (hl1 : l < 1) (hδ : Tendsto δ atTop (nhds 0)) (hη : Tendsto η atTop (nhds 0))
    (hm : Tendsto (fun n => ((X n).m:ℝ)⁻¹) atTop (nhds 0))
    (hc : Tendsto (fun n => (X n).completionRate l) atTop (nhds 0))
    (hrad : ∀ n, (X n).radial k (η n)) (hsat : ∀ n, (X n).saturated k u l K (δ n)) :
    ∃ (ω : ℕ → ℝ) (P : ∀ n, (X n).Query → (X n).mat),
      Antitone ω ∧ Tendsto ω atTop (nhds 0) ∧ (∀ n, 0 < ω n) ∧
      (∀ n i, 0 ≤ P n i ∧ P n i ≤ 1 ∧
        ((X n).channel i.1).map (P n i) ≤ (K⁻¹ * Real.exp (ω n)) • (1 : (X n).mat) ∧
        ∀ y, Commute (P n i) (((X n).extendedChannel i).kraus y)) ∧
      Tendsto (fun n => (X n).mean l (fun i => 1-(((X n).extra i).matrix*P n i).trace.re)) atTop (nhds 0) := by
  let L := fun n => (X n).loss l K
  have hK1 : 1 ≤ K := by rw [hK]; linarith only [mul_nonneg hk hu.le]
  have hg := defect_vanish X K k u l δ η hk hu hu1 hK hl hl0 hl1 hδ hη hm hc hrad hsat
  have hloss : Tendsto L atTop (nhds 0) := by
    apply FineWindow.mean_loss_vanish atTop (fun n => (X n).Query) (fun n _ => (X n).d)
      (fun n => (X n).extra) (fun n i => (X n).core i.1) (fun n => (X n).weight l)
      (fun n => (X n).weight_nonneg l hl0.le hl1.le) (fun n => (X n).weight_le_one l hl0.le hl1.le)
      K (zero_lt_one.trans_le hK1) (fun _ _ => (p:ℝ)) (fun n => (X n).dominate)
    simpa only [Block.defect,Block.mean,mul_sub,Finset.sum_sub_distrib] using hg
  let v := fun n => Real.sqrt |L n|
  have hv : Tendsto v atTop (nhds 0) := by
    simpa only [abs_zero,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto |(0:ℝ)|).comp hloss.abs
  have hv0 (n : ℕ) : 0 ≤ v n := Real.sqrt_nonneg _
  obtain ⟨ω,ha,hω,hmajor⟩ := decreasing_majorant (fun n => v n+step n)
    (by simpa only [add_zero] using hv.add step_zero) (fun n => add_pos_of_nonneg_of_pos (hv0 n) (step_pos n))
  have hωp (n : ℕ) : 0 < ω n := (add_pos_of_nonneg_of_pos (hv0 n) (step_pos n)).trans_le (hmajor n)
  choose P hP hr using fun n => (X n).finite_tests K l (ω n) (n+1) hK1 hl0.le hl1.le (hωp n) (Nat.succ_pos n)
  refine ⟨ω,P,ha,hω,hωp,hP,?_⟩
  have bound (n : ℕ) : (2/ω n)*L n ≤ 2*v n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (hωp n)]
    have hvle : v n ≤ ω n := (le_add_of_nonneg_right (step_pos n).le).trans (hmajor n)
    have hv2 : v n ^ 2 = |L n| := Real.sq_sqrt (abs_nonneg _)
    nlinarith only [hv2,le_abs_self (L n),mul_le_mul_of_nonneg_left hvle (hv0 n)]
  apply squeeze_zero (f := fun n => (X n).mean l (fun i => 1-(((X n).extra i).matrix*P n i).trace.re))
    (g := fun n => 2*step n+2*v n)
  · intro n
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg ((X n).weight_nonneg l hl0.le hl1.le i)
    have h := Affinity.trace_mono _ ((X n).extra i).positive (hP n i).2.1
    simpa only [Matrix.mul_one,((X n).extra i).normalized,Complex.one_re,sub_nonneg] using h
  · intro n
    have eq : 2/((n+1:ℕ):ℝ) = 2*step n := by dsimp only [step]; push_cast; ring
    exact (hr n).trans (add_le_add eq.le (bound n))
  · simpa only [mul_zero,add_zero] using (step_zero.const_mul 2).add (hv.const_mul 2)


/-- A growing chart dimension suffices, regardless of the multiplicity of
tensor copies in the selected sequence. -/
theorem inv_size_zero (X : ℕ → Block.{u} p) (h : ∀ n, n+1 ≤ (X n).m) :
    Tendsto (fun n => ((X n).m:ℝ)⁻¹) atTop (nhds 0) := by
  apply squeeze_zero (g := step) (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  · intro n
    rw [←one_div]
    exact one_div_le_one_div_of_le (by positivity : (0:ℝ)<(n:ℝ)+1) (by exact_mod_cast h n)
  · exact step_zero

theorem completion_zero (X : ℕ → Block.{u} p) (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) (c : ℕ → ℝ)
    (hc : Tendsto c atTop (nhds 0))
    (bound : ∀ n t, ((((X n).C t).card-(trueSites t).card:ℕ):ℝ) ≤ c n*((X n).m:ℝ)) :
    Tendsto (fun n => (X n).completionRate l) atTop (nhds 0) :=
  squeeze_zero (fun n => (X n).completion_nonneg l hl hl1) (fun n => (X n).completion_le l (c n) hl hl1 (bound n)) hc

end Nonadditivity.LocalTests
