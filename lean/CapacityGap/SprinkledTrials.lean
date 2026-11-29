import CapacityGap.PerMaskRecovery
import CapacityGap.SprinkledRecovery
import CapacityGap.QueryLaw

/-! The one-mask recovery bound for the selected chart's actual completion
and sprinkling, expressed entirely by its physical matrix affinities. -/
noncomputable section
namespace Nonadditivity.SprinkledTrials
open QIT Entropy Channels LocalChart PhysicalSprinkling SprinkledGeometry SprinkledMask
open Finset SchurRectangle
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {p g n : ℕ} [Fact p.Prime] (A : LocalChart.Chart p g)
local notation "m" => (2*g^2)
local notation "Mask" => Fin (n*m)→Bool
local notation "Mat" => CMatrix (Fin n→A.R)

def wordBound (p : ℕ) : ℝ := (p:ℝ)^⌈300*(p:ℝ)/Real.log (p:ℝ)⌉₊

def rejection (z : DensityMatrix (Fin n→A.R)) (P : Mat) (k : ℝ) : ℝ :=
  1-(P*CFC.sqrt z.matrix*P*CFC.sqrt z.matrix).trace.re/k

theorem rejection_eq (z : DensityMatrix (Fin n→A.R)) (P : Mat) {k : ℝ} (hk : 0<k) :
    k*(1-rejection A z P k)=(P*CFC.sqrt z.matrix*P*CFC.sqrt z.matrix).trace.re := by
  unfold rejection
  rw [sub_sub_cancel]
  field_simp

private theorem row_false (b c : Mask) (j : Fin n) (i : Fin (SprinkledRecovery.q A b c j)) :
    coreMask A b (finProdFinEquiv (j,idx A b c 2 j i))=false := by
  have h := ColorGeometry.color_at (color A b c j) 2 i
  change (if localMask A b j (idx A b c 2 j i) then 0 else if LocalChart.sectionMask c j (idx A b c 2 j i) then 1 else 2:Fin 4)=2 at h
  rw [core_at]
  cases e : localMask A b j (idx A b c 2 j i) <;> simp_all

private theorem missing_row (b c : Mask) (k : Fin (n*m)) (h : joinMask (coreMask A b) c k=false) :
    ∃ j : Fin n, ∃ i : Fin (SprinkledRecovery.q A b c j), finProdFinEquiv (j,idx A b c 2 j i)=k := by
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  have he : color A b c j l=2 := by
    simp only [joinMask,core_at] at h
    cases h₁ : localMask A b j l <;> cases h₂ : c (finProdFinEquiv (j,l)) <;>
      simp_all [color,RegularMasks.color,LocalChart.sectionMask]
  have hr : l ∈ Set.range (idx A b c 2 j) := by
    rw [show Set.range (idx A b c 2 j) = (positions (color A b c j) 2 : Set (Fin m)) from ColorGeometry.range_coords _ _]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  obtain ⟨i,hi⟩ := hr
  exact ⟨j,i,by rw [hi]⟩

/-- The conclusion uses the original physical masks and arbitrary state
on all n channel uses, using the fixed one-use chart's actual list guarantees. -/
theorem estimate (hg : 0<g) (ρ : DensityMatrix (Fin n→A.R)) (b c : Mask)
    (P : Fin (n*m) → Mat) (k H ω : ℝ) (hk : 0<k) (hH : 1≤H) (hω : 0≤ω)
    (smallH : Real.log H≤Real.log (p:ℝ)/2) (Hk : (p:ℝ)*k=H*Real.exp ω)
    (tests : ∀ i, coreMask A b i=false → 0≤P i ∧ P i≤1 ∧
      (MaskAction.conditionalChannel (Function.update (coreMask A b) i true) (A.system n).U).map (P i)=P i ∧
      (MaskAction.conditionalChannel (coreMask A b) (A.system n).U).map (P i)≤k • 1) :
    let base := coreMask A b
    let mask := joinMask base c
    let z := state (A.system n) ρ mask
    let L := Real.log (p:ℝ)
    (∀ i,mask i=false →
      let old := state (A.system n) ρ (Function.update base i true)
      let α := state (A.system n) ρ (Function.update mask i true)
      (α.matrix*P i).trace=(old.matrix*P i).trace ∧
      0≤rejection A z (P i) k ∧ rejection A z (P i) k≤1) ∧
    (deficit (A.system n) ρ mask-deficit (A.system n) ρ base)/3 ≤
      (sites base).card*L-2*deficit (A.system n) ρ base +
      ((n:ℝ)*((Real.log 2/3)*(200*wordBound p))+(n:ℝ)*(((78:ℝ)/10/L)*((m:ℕ):ℝ))*(ω+Real.log 2)+
        49*(∑ i,if mask i then 0 else rejection A z (P i) k) +
        ((SprinkledRecovery.regularBlocks A b c)ᶜ.card:ℝ)*(((m:ℕ):ℝ)*L/3)) := by
  let csr := idx A b c 0
  let col := idx A b c 1
  let row := idx A b c 2
  let ccount := fun j => (positions (color A b c j) 0).card
  let dcount := fun j => (positions (color A b c j) 1).card
  let q := SprinkledRecovery.q A b c
  let loc := PerMaskRecovery.loc row
  let base := coreMask A b
  let mask := joinMask base c
  let z := state (A.system n) ρ mask
  let reg := SprinkledRecovery.regularBlocks A b c
  let L := Real.log (p:ℝ)
  have hLp : 0<L := Real.log_pos <| by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hBp : 0<wordBound p := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have prop (j : Fin n) (i : Fin (q j)) := tests (loc j i) (row_false A b c j i)
  have sizes (j : Fin n) (hj : j∈reg) : 0<q j ∧
      (dcount j:ℝ) ≤ ((78:ℝ)/10/L)*((m:ℕ):ℝ) ∧ (dcount j:ℝ)*(3*L/q j)≤49 := by
    simpa only [SprinkledRecovery.V,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
      using SprinkledRecovery.sizes A b c hg hLp j hj
  obtain ⟨err,interval,hit,book⟩ := PerMaskRecovery.per_mask A.J
    (ChartCore.matrix_isAlt A.J A.two_ne_zero) A.regular_form A.two_ne_zero A.physical A.cardinality
    ρ base mask ccount dcount q csr col row (disjoint A b c)
    (fun j i z => ColorGeometry.away _ (by decide : (2:Fin 4)≠0) i z)
    (fun j i z => ColorGeometry.away _ (by decide : (2:Fin 4)≠1) i z)
    (local_core A b c) (core_eq A b c) (enlarged A b c)
    (fun j i => P (loc j i)) k hk (fun j i => ⟨(prop j i).1,(prop j i).2.1⟩)
    (fun j i => (prop j i).2.2.2) (fun j i => (prop j i).2.2.1)
    reg L (wordBound p) H ω ((78:ℝ)/10/L) rfl hLp hBp hH hω (by positivity) smallH Hk
    (fun j hj => (sizes j hj).1) (fun j hj => (sizes j hj).2.1) (fun j hj => (sizes j hj).2.2)
    (fun j hj => SprinkledRecovery.recover A b c j hj)
  have ident (j : Fin n) (i : Fin (q j)) : err j i=rejection A z (P (loc j i)) k := by
    unfold rejection
    have h := (hit j i).2
    change k*(1-err j i)=(P (loc j i)*CFC.sqrt z.matrix*P (loc j i)*CFC.sqrt z.matrix).trace.re at h
    rw [←h]
    field_simp [hk.ne']
    ring
  constructor
  · intro i hi
    obtain ⟨j,i,rfl⟩ := missing_row A b c i hi
    exact ⟨(hit j i).1,(ident j i) ▸ (interval j i)⟩
  · simp_rw [ident] at book
    rw [show (∑ j,∑ i,rejection A z (P (loc j i)) k)=_ from
      SprinkledRecovery.sum_rows A b c (fun i => rejection A z (P i) k)] at book
    change ((Real.log (Fintype.card (Fin n→A.R))-z.vonNeumann)-
      (Real.log (Fintype.card (Fin n→A.R))-(state (A.system n) ρ base).vonNeumann))/3 ≤ _
    rw [show (Real.log (Fintype.card (Fin n→A.R))-z.vonNeumann)-
      (Real.log (Fintype.card (Fin n→A.R))-(state (A.system n) ρ base).vonNeumann)=
      (state (A.system n) ρ base).vonNeumann-z.vonNeumann by ring]
    exact book

end Nonadditivity.SprinkledTrials

namespace Nonadditivity.SprinkledTrials
open Entropy Channels Finset MaskDerivative
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {p : ℕ} [NeZero p] (X : LocalTests.Block p)

def extend (P : X.Query → X.mat) (b : X.Mask) (i : Fin X.m) : X.mat :=
  if h : i∉X.C b then P ⟨b,⟨i,h⟩⟩ else 0

def old (P : X.Query → X.mat) (b : X.Mask) (i : Fin X.m) :=
  1-((Collision.coreState X.U X.ρ (insert i (X.C b))).matrix * extend X P b i).trace.re

/-- Zero extension to all coordinates makes the fixed spectral tests directly
usable in the Bernoulli query law. -/
theorem extended_tests (P : X.Query → X.mat) (k : ℝ)
    (hp : ∀ a,0≤P a ∧ P a≤1 ∧ (X.extendedChannel a).map (P a)=P a ∧
      (X.channel a.1).map (P a)≤k • 1) (b : X.Mask) (i : Fin X.m)
    (hi : PhysicalSprinkling.bits (X.C b) i=false) :
    0≤extend X P b i ∧ extend X P b i≤1 ∧
    (MaskAction.conditionalChannel (Function.update (PhysicalSprinkling.bits (X.C b)) i true) X.U).map (extend X P b i)=
      extend X P b i ∧ (MaskAction.conditionalChannel (PhysicalSprinkling.bits (X.C b)) X.U).map (extend X P b i)≤k • 1 := by
  have h : i∉X.C b := by simpa [PhysicalSprinkling.bits] using hi
  have masks : Function.update (PhysicalSprinkling.bits (X.C b)) i true=X.mask (insert i (X.C b)) := by
    funext j
    by_cases hz : j=i
    · subst j; simp [LocalTests.Block.mask]
    · simp [LocalTests.Block.mask,PhysicalSprinkling.bits,hz]
  rw [masks,extend,dif_pos h]
  exact hp ⟨b,⟨i,h⟩⟩

theorem old_physical (P : X.Query → X.mat) (b : X.Mask) (i : Fin X.m) :
    old X P b i=1-(((MaskAction.conditionalChannel
      (Function.update (PhysicalSprinkling.bits (X.C b)) i true) X.U).output X.ρ).matrix*extend X P b i).trace.re := by
  have masks : Function.update (PhysicalSprinkling.bits (X.C b)) i true=X.mask (insert i (X.C b)) := by
    funext j
    by_cases hz : j=i
    · subst j; simp [LocalTests.Block.mask]
    · simp [LocalTests.Block.mask,PhysicalSprinkling.bits,hz]
  rw [masks]
  rfl

/-- The old-test term in QueryLaw.physical is exactly the original local-test
mean times the query's survival probability, even when no coordinates remain. -/
theorem oldMean (P : X.Query → X.mat) (l t : ℝ) :
    (1-t)*mean (fun b => ∑ i,if i∈X.C b then 0 else old X P b i) l / (X.m:ℝ) =
      (1-t)*X.mean l (fun a => 1-((X.extra a).matrix*P a).trace.re) := by
  rw [X.mean_eq, mul_div_assoc]
  congr 2
  change (∑ b, (∏ i,bit l (b i))*(∑ i,if i∈X.C b then 0 else old X P b i))=_
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  have h : (∑ i : X.rest b,old X P b i.val) =
      ∑ i,if i∈X.C b then 0 else old X P b i := by
    rw [←Finset.sum_subtype (univ.filter (fun i => i∉X.C b)) (by simp) (old X P b),sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈X.C b <;> simp [hi]
  rw [←h]
  apply sum_congr rfl
  intro y _
  simp only [old,extend,dif_pos y.property,LocalTests.Block.extra]

end Nonadditivity.SprinkledTrials
