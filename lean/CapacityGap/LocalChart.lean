import CapacityGap.LocalTests
import CapacityGap.SprinklingChart
import CapacityGap.CommonForm

/-! The local tests on all tensor powers of a single finite symplectic chart. -/
noncomputable section
universe u
namespace Nonadditivity.LocalChart
open LocalTests Entropy CoreTensor BlockCoordinates Filter
open scoped Matrix MatrixOrder ComplexOrder Topology Classical

/-- Package a physical sprinkling system, an input and its completion. -/
def input {p N : ℕ} [NeZero p] {d : Type u} [Fintype d] [DecidableEq d] [Nonempty d]
    (D : PhysicalSprinkling.System p N d) (hN : 0 < N) (ρ : DensityMatrix d) (hρ : ρ.matrix.PosDef)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, Collision.trueSites b ⊆ C b) : Block p where
  m := N
  positive_size := hN
  d := d
  U := D.U
  W := D.W
  mul_phase := D.mul
  card := D.card
  orth := D.orth
  conj := D.conj
  ρ := ρ
  full_rank := hρ
  C := C
  contains := inc

/-- Count the supported flat coordinates on each tensor copy. -/
theorem count_blocks {n m : ℕ} (P : Fin (n*m) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ j : Fin n, (Finset.univ.filter (fun i : Fin m => P (finProdFinEquiv (j,i)))).card := by
  let f (i : Fin (n*m)) : ℕ := if P i then 1 else 0
  have eq : (∑ i, f i) = ∑ j : Fin n, ∑ i : Fin m, f (finProdFinEquiv (j,i)) := by
    rw [←finProdFinEquiv.sum_comp f,Fintype.sum_prod_type]
  simpa only [f,Finset.sum_boole,Nat.cast_id] using eq

/-- Tensor-product exponents in the radial inequality give exactly the
physical weight of the global mask, including at z=0. -/
theorem radial_weight {p n m : ℕ} [Fact p.Prime] (z : ℝ) (y : Fin (n*m) → ZMod p) :
    z^(Finset.univ.filter (fun i => y i ≠ 0)).card =
      ∏ j : Fin n, z^(Finset.univ.filter (fun i => blocks n m y j i ≠ 0)).card := by
  rw [Finset.prod_pow_eq_pow_sum,count_blocks]
  rfl

variable {p g : ℕ} [Fact p.Prime] {d : Type u} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "chartDim" => (2*g^2)
local notation "V" => (Fin chartDim → ZMod p)

/-- Convert the all-tensor-power estimate of fixed_chart to the local collision
hypothesis. Its displacements are the tensor products of the fixed chart. -/
theorem fixed_chart_radial (B : LinearMap.BilinForm (ZMod p) V) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (h₂ : (2:ZMod p) ≠ 0) (Y : Representation B d) (hd : Fintype.card V=Fintype.card d*Fintype.card d)
    (n : ℕ) (hN : 0 < n*chartDim) (ρ : DensityMatrix (Fin n → d)) (hρ : ρ.matrix.PosDef)
    (C : (Fin (n*chartDim) → Bool) → Finset (Fin (n*chartDim))) (inc : ∀ b, Collision.trueSites b ⊆ C b)
    (rad : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      (∑ v : Fin n → V, (∏ j, z^(Finset.univ.filter (fun i => v j i ≠ 0)).card) *
        Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => Y.W (v j))).trace) ≤
        Real.exp (UniformRadial.slack p g * (chartDim*n:ℕ)) * (1+((p:ℝ)-1)*z^2)^(g^2*n)) :
    (input (SprinklingChart.block B ha hn h₂ Y hd n) hN ρ hρ C inc).radial ((p:ℝ)-1) (UniformRadial.slack p g) := by
  intro z hz hz1
  let f := fun v : Fin n → V => (∏ j, z^(Finset.univ.filter (fun i => v j i ≠ 0)).card) *
    Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => Y.W (v j))).trace
  have side := rad z hz hz1
  change (∑ v, f v) ≤ _ at side
  change (∑ v : Fin (n*chartDim) → ZMod p, z^(Finset.univ.filter (fun i => v i ≠ 0)).card *
    Complex.normSq (ρ.matrix * (BlockCoordinates.representation n B Y).W v).trace) ≤ _
  simp_rw [radial_weight (n:=n) (m:=chartDim),BlockCoordinates.physical]
  change (∑ v, f (blocks n chartDim v)) ≤ _
  have reindex : (∑ v, f (blocks n chartDim v)) = ∑ v, f v := (blocks n chartDim).toEquiv.sum_comp f
  rw [reindex]
  apply side.trans_eq
  let H := 1+((p:ℝ)-1)*z^2
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hH : 0 < H := by dsimp [H]; positivity
  change Real.exp (UniformRadial.slack p g*(chartDim*n:ℕ))*H^(g^2*n) =
    Real.exp (((n*chartDim:ℕ):ℝ)*(UniformRadial.slack p g + Real.log H/2))
  calc
    _ = Real.exp (UniformRadial.slack p g*(chartDim*n:ℕ))*(Real.exp (Real.log H))^(g^2*n) := by rw [Real.exp_log hH]
    _ = _ := by rw [←Real.exp_nat_mul,←Real.exp_add]; congr 1; push_cast; ring

/-- Restrict a large mask to a selected tensor copy. -/
def sectionMask {n m : ℕ} (b : Fin (n*m) → Bool) (j : Fin n) (i : Fin m) : Bool := b (finProdFinEquiv (j,i))

/-- Apply the one-use core completion independently on each tensor copy. -/
def complete {n m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin (n*m) → Bool) : Finset (Fin (n*m)) :=
  Finset.univ.filter fun i => (finProdFinEquiv.symm i).2 ∈ C (sectionMask b (finProdFinEquiv.symm i).1)

theorem complete_mem {n m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin (n*m) → Bool)
    (j : Fin n) (i : Fin m) : finProdFinEquiv (j,i) ∈ complete C b ↔ i ∈ C (sectionMask b j) := by
  simp only [complete,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]

theorem contains {n m : ℕ} {C : (Fin m → Bool) → Finset (Fin m)} (inc : ∀ b, Collision.trueSites b ⊆ C b)
    (b : Fin (n*m) → Bool) : Collision.trueSites b ⊆ complete C b := by
  intro x hx
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective x
  exact (complete_mem _ _ _ _).2 (inc _ (by simpa only [Collision.trueSites,Finset.mem_filter,Finset.mem_univ,true_and,sectionMask] using hx))

theorem complete_card {n m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin (n*m) → Bool) :
    (complete C b).card = ∑ j, (C (sectionMask b j)).card := by
  dsimp only [complete]
  rw [count_blocks]
  simp

theorem completion_cost {n m r : ℕ} (C : (Fin m → Bool) → Finset (Fin m))
    (size : ∀ b, (C b).card ≤ (Collision.trueSites b).card+r) (b : Fin (n*m) → Bool) :
    (complete C b).card-(Collision.trueSites b).card ≤ n*r := by
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => size (sectionMask b j))
  have cardS : (Collision.trueSites b).card = ∑ j, (Collision.trueSites (sectionMask b j)).card :=
    count_blocks (fun i => b i=true)
  rw [complete_card,cardS]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  omega


/-- Uniform O(1/g) completion penalty for the actual multi-use masks. -/
theorem rate {n : ℕ} (hg : 0 < g) (D : PhysicalSprinkling.System p (n*chartDim) d) (hN : 0 < n*chartDim)
    (ρ : DensityMatrix d) (hρ : ρ.matrix.PosDef) (C : (Fin chartDim → Bool) → Finset (Fin chartDim))
    (inc : ∀ b, Collision.trueSites b ⊆ C b) (size : ∀ b, (C b).card ≤ (Collision.trueSites b).card+2*g)
    (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    (input D hN ρ hρ (complete C) (contains inc)).completionRate l ≤ 1/(g:ℝ) := by
  apply Block.completion_le _ l _ hl hl1
  intro b
  have h : (((complete C b).card-(Collision.trueSites b).card:ℕ):ℝ) ≤ (n*(2*g):ℕ) := by
    exact_mod_cast completion_cost C size b
  apply h.trans_eq
  change ((n*(2*g):ℕ):ℝ) = 1/(g:ℝ)*((n*chartDim:ℕ):ℝ)
  push_cast
  field_simp [(Nat.cast_pos.mpr hg : (0:ℝ)<g).ne']

/-- One selected finite chart carries its completions, physical Weyl
representation, and list recovery simultaneously at every blocklength. -/
structure Chart (p g : ℕ) [Fact p.Prime] where
  J : RandomForm.UpperPairs (Fin (2*g^2)) → ZMod p
  R : Submodule (ZMod p) (Fin (2*g^2) → ZMod p)
  two_ne_zero : (2:ZMod p) ≠ 0
  regular_form : (ChartCore.matrix J).toBilin'.Nondegenerate
  physical : Representation (ChartCore.matrix J).toBilin' R
  dimension : Fintype.card R = p^g^2
  C : (Fin (2*g^2) → Bool) → Finset (Fin (2*g^2))
  contains : ∀ b, Collision.trueSites b ⊆ C b
  core_regular : ∀ b, CoreCompletion.radical (ChartCore.matrix J).toBilin'
    (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin (2*g^2))) (C b)) = ⊥
  cost : ∀ b, (C b).card < (Collision.trueSites b).card+2*g
  lists : ∀ a ∈ SchurRectangle.regular p (2*g^2),
    let X := SchurRectangle.scheme (ZMod p) a
    J ∉ ListRecovery.badOn X.row X.col X.disjoint X.correction X.threshold
      ⌈(p:ℝ)^((7:ℝ)/8)⌉₊ ⌈300*(p:ℝ)/Real.log (p:ℝ)⌉₊
  radius : ∀ (n : ℕ) (z : ℝ), 0 ≤ z → z ≤ 1 → ∀ ρ : Matrix (Fin n → R) (Fin n → R) ℂ,
    ρ.PosSemidef → ρ.trace=1 →
      (∑ v : Fin n → Fin (2*g^2) → ZMod p, (∏ j, z^(Finset.univ.filter (fun i => v j i ≠ 0)).card) *
        Complex.normSq (ρ * Moment.blockTensor (fun j => physical.W (v j))).trace) ≤
        Real.exp (UniformRadial.slack p g * ((2*g^2)*n:ℕ)) * (1+((p:ℝ)-1)*z^2)^(g^2*n)

theorem select (p g : ℕ) [Fact p.Prime] (hg : 0 < g) (big : 2000 ≤ Real.log (p:ℝ)) :
    Nonempty (Chart p g) := by
  classical
  have hpos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h₂ : (2:ZMod p) ≠ 0 := by
    have h := Real.log_le_sub_one_of_pos hpos
    have hp : 2 < p := by exact_mod_cast (show (2:ℝ)<p by linarith)
    intro he
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using he))
  obtain ⟨J,R,W,ker,hd,h0,hm,ha,ht,cores,lists,rad⟩ := CommonForm.fixed_chart p g hg big
  let B := (ChartCore.matrix J).toBilin'
  have hn : B.Nondegenerate := (ChartCore.matrix_isAlt J h₂).isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun x hx => LinearMap.ker_eq_bot'.mp ker x (LinearMap.ext hx))
  let X : Representation B R := ⟨W,h0,by simpa only [B,PhysicalWeyl.alternating_eq] using hm,ha,ht⟩
  choose A hs hreg hsize using fun b => cores (Collision.trueSites b)
  exact ⟨⟨J,R,h₂,hn,X,by simpa using hd,A,hs,hreg,hsize,lists,rad⟩⟩

namespace Chart

variable (A : Chart p g)

theorem cardinality : Fintype.card V = Fintype.card A.R * Fintype.card A.R := by
  simp [A.dimension,←pow_add,two_mul]

def system (n : ℕ) := SprinklingChart.block (ChartCore.matrix A.J).toBilin' (ChartCore.matrix_isAlt A.J A.two_ne_zero)
  A.regular_form A.two_ne_zero A.physical A.cardinality n

def physicalInput (n : ℕ) (hN : 0 < n*chartDim) (ρ : DensityMatrix (Fin n → A.R)) (hρ : ρ.matrix.PosDef) : Block p :=
  input (A.system n) hN ρ hρ (complete A.C) (LocalChart.contains A.contains)

theorem physical_radial (n : ℕ) (hN : 0 < n*chartDim) (ρ : DensityMatrix (Fin n → A.R)) (hρ : ρ.matrix.PosDef) :
    (A.physicalInput n hN ρ hρ).radial ((p:ℝ)-1) (UniformRadial.slack p g) :=
  fixed_chart_radial _ _ _ _ _ _ _ _ _ _ _ _ (fun z hz hz1 => A.radius n z hz hz1 ρ.matrix ρ.positive ρ.normalized)

theorem physical_completion (hg : 0 < g) (n : ℕ) (hN : 0 < n*chartDim) (ρ : DensityMatrix (Fin n → A.R))
    (hρ : ρ.matrix.PosDef) (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    (A.physicalInput n hN ρ hρ).completionRate l ≤ 1/(g:ℝ) :=
  rate hg _ hN ρ hρ A.C A.contains (fun b => (A.cost b).le) l hl hl1
end Chart


/-- Mean physical entropy deficit of the actual one fixed channel under
n+1 uses and a possibly entangled input. -/
def Chart.meanDeficit (A : Chart p g) (n : ℕ) (ρ : DensityMatrix (Fin (n+1) → A.R)) (l : ℝ) :=
  ∑ b : Fin ((n+1)*chartDim) → Bool, Tilt.maskMass l b *
    (Real.log (Fintype.card (Fin (n+1) → A.R)) -
      (Collision.coreState (A.system (n+1)).U ρ (Collision.trueSites b)).vonNeumann)

/-- Uniform over every positive copy count and every input to those copies. -/
def Chart.shortfall (A : Chart p g) (l B ε : ℝ) :=
  ∀ (n : ℕ) (ρ : DensityMatrix (Fin (n+1) → A.R)), A.meanDeficit n ρ l ≤ (((n+1)*chartDim:ℕ):ℝ)*(B-ε)

structure Trial (A : Chart p g) where
  copies : ℕ
  state : DensityMatrix (Fin (copies+1) → A.R)
  full_rank : state.matrix.PosDef

def Trial.block {A : Chart p g} (t : Trial A) (hg : 0<g) :=
  A.physicalInput (t.copies+1) (by positivity) t.state t.full_rank

/-- If a bound fails at a finite chart, a positive-definite state at some
positive blocklength already violates it. This uses entropy continuity only
at that finite blocklength. -/
theorem Chart.witness {A : Chart p g} (l B ε : ℝ) (failure : ¬A.shortfall l B ε) :
    ∃ t : Trial A, (((t.copies+1)*chartDim:ℕ):ℝ)*(B-ε) < A.meanDeficit t.copies t.state l := by
  by_contra! none
  apply failure
  intro n ρ
  let D := Fin (n+1) → A.R
  let M := Fin ((n+1)*chartDim) → Bool
  let T := fun b : M => MaskAction.conditionalChannel
    (fun i => decide (i ∈ Collision.trueSites b)) (A.system (n+1)).U
  apply Collision.entropy_bound_of_full_rank T (Tilt.maskMass l) (Real.log (Fintype.card D)) _
  intro σ hσ
  exact none ⟨n,σ,hσ⟩

/-- Failure of a uniform asymptotic gap produces a cofinal sequence of
actual near-contact inputs at one fixed prime. The number of copies is
chosen by the failure and can grow arbitrarily fast. -/
theorem cofinal_witness (A : ∀ j : ℕ, Chart p (j+1)) (l B : ℝ)
    (failure : ¬∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop, (A j).shortfall l B ε) :
    ∃ (j : ℕ → ℕ) (t : ∀ i, Trial (A (j i))),
      (∀ i, i ≤ j i) ∧ Tendsto j atTop atTop ∧ ∀ i,
        (((t i).copies+1)*(2*(j i+1)^2):ℕ)*(B-1/((i:ℝ)+1)) <
          (A (j i)).meanDeficit (t i).copies (t i).state l := by
  have choose_at (i : ℕ) : ∃ j : ℕ, i ≤ j ∧ ¬(A j).shortfall l B (1/((i:ℝ)+1)) := by
    by_contra! off
    exact failure ⟨_,by positivity,eventually_atTop.2 ⟨i,off⟩⟩
  choose j ge hj using choose_at
  choose t ht using fun i => Chart.witness l B _ (hj i)
  refine ⟨j,t,ge,(tendsto_atTop.2 (fun n => ?_)),ht⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  exact hi.trans (ge i)

/-- Along any cofinal sequence of these actual charts, all the local-test
hypotheses except contact follow from the selected chart itself. -/
theorem physical_tests (A : ∀ j : ℕ, Chart p (j+1)) (j : ℕ → ℕ) (ge : ∀ i, i ≤ j i)
    (t : ∀ i, Trial (A (j i))) (K u l : ℝ) (hu : 0<u) (hu1 : u<1)
    (hK : K = 1+((p:ℝ)-1)*u) (hl : l=u*K/(1+((p:ℝ)-1)*u^2)) (hl0 : 0<l) (hl1 : l<1)
    (contact : ∀ i, (((t i).copies+1)*(2*(j i+1)^2):ℕ)*
      (l*Real.log K-Real.log (1+((p:ℝ)-1)*u^2)/2-1/((i:ℝ)+1)) ≤
      (A (j i)).meanDeficit (t i).copies (t i).state l) :
    let X := fun i => (t i).block (Nat.succ_pos _)
    ∃ (ω : ℕ → ℝ) (P : ∀ i, (X i).Query → (X i).mat),
      Antitone ω ∧ Tendsto ω atTop (nhds 0) ∧ (∀ i, 0 < ω i) ∧
      (∀ i a, 0 ≤ P i a ∧ P i a ≤ 1 ∧ ((X i).extendedChannel a).map (P i a) = P i a ∧
        ((X i).channel a.1).map (P i a) ≤ (K⁻¹*Real.exp (ω i)) • (1 : (X i).mat)) ∧
      Tendsto (fun i => (X i).mean l (fun a => 1-(((X i).extra a).matrix*P i a).trace.re)) atTop (nhds 0) := by
  let X := fun i => (t i).block (Nat.succ_pos _)
  have hbig : Tendsto (fun i => j i+1) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [eventually_ge_atTop c] with i hi
    exact hi.trans ((ge i).trans (Nat.le_succ _))
  have delta : Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have inv : Tendsto (fun i => ((X i).m:ℝ)⁻¹) atTop (nhds 0) := by
    apply LocalTests.inv_size_zero
    intro i
    change i+1 ≤ ((t i).copies+1)*(2*(j i+1)^2)
    have g : i+1 ≤ j i+1 := Nat.succ_le_succ (ge i)
    calc
      _ ≤ j i+1 := g
      _ ≤ (j i+1)^2 := le_self_pow₀ (by omega) (by decide)
      _ ≤ _ := by nlinarith only [Nat.zero_le ((t i).copies*(j i+1)^2),Nat.zero_le ((j i+1)^2)]
  have rlim : Tendsto (fun i => 1/((j i+1:ℕ):ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hbig
  have c : Tendsto (fun i => (X i).completionRate l) atTop (nhds 0) :=
    squeeze_zero (fun i => (X i).completion_nonneg l hl0.le hl1.le)
      (fun i => (A (j i)).physical_completion (Nat.succ_pos _) _ _ _ _ l hl0.le hl1.le) rlim
  have rad (i : ℕ) : (X i).radial ((p:ℝ)-1) (UniformRadial.slack p (j i+1)) :=
    (A (j i)).physical_radial _ _ _ _
  have hk : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)
  obtain ⟨ω,P,ant,limw,pos,eff,reject⟩ := LocalTests.local_tests X K ((p:ℝ)-1) u l _ _
    hk hu hu1 hK hl hl0 hl1 delta ((UniformRadial.slack_tendsto p).comp hbig) inv c rad contact
  exact ⟨ω,P,ant,limw,pos,fun i a => ⟨(eff i a).1,(eff i a).2.1,
    (X i).fixed_of_commutes a (P i a) (eff i a).2.2.2,(eff i a).2.2.1⟩,reject⟩

end Nonadditivity.LocalChart
