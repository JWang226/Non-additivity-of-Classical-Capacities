import CapacityGap.SubsetCapacity
import CapacityGap.ChartPresentation

/-! Uniform per-use Holevo estimates for the physical list channel. -/
noncomputable section
namespace Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo LocalChart
open scoped Matrix ComplexOrder Classical
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Tensor powers of the uniform flag–sample channel can flatten flags and
samples independently. The equality is for the actual Holevo quantity. -/
theorem pair_power {F Y C Z : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
    [Fintype Y] [Nonempty Y] [Fintype C] [DecidableEq C] [Nonempty C] [Fintype Z] [Nonempty Z]
    [Nonempty d] (A : F → Y → unitary (Matrix d d ℂ)) (n : ℕ)
    (f : (Fin (n+1) → F) ≃ C) (y : (Fin (n+1) → Y) ≃ Z)
    (B : C → Z → unitary (Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ))
    (tensor : ∀ t r (a b : Fin (n+1) → d), (B (f t) (y r) : Matrix _ _ ℂ) a b = ∏ j,(A (t j) (r j) : Matrix d d ℂ) (a j) (b j)) :
    (positiveTensorPower (pairChannel A) n).holevo = (pairChannel B).holevo := by
  let K := F × Y
  let I := Fin (n+1)
  let D := I → d
  let U := fun k : K => A k.1 k.2
  let V := fun k : I → K => B (f (fun j => (k j).1)) (y (fun j => (k j).2))
  let E := (Equiv.arrowProdEquivProdArrow I (fun _ => F) (fun _ => Y)).trans (f.prodCongr y)
  have nonneg (k : K) : 0 ≤ prob K k := by dsimp [prob]; positivity
  let T := Flagged.independentChannel (prob K) nonneg (prob_sum _) Prod.fst id V
  have first : (positiveTensorPower (pairChannel A) n).holevo = T.holevo :=
    TensorFlags.power_holevo (prob K) nonneg (prob_sum _) U Prod.fst n V
      (fun k a b => tensor _ _ a b)
  rw [first]
  let eo := f.prodCongr (Equiv.refl D)
  rw [←KrausChannel.holevo_reindex T (Equiv.refl D) eo]
  apply KrausChannel.holevo_eq_of_map_eq
  intro X
  apply (KrausChannel.map_eq_of_kraus_equiv _ _ E ?_ X).symm
  intro k
  ext a b : 1
  rcases a with ⟨c,i⟩
  change (pairChannel B).kraus k (c,i) b = T.kraus (E.symm k) (f.symm c,i) b
  rw [pairChannel,TensorFlags.flagged_kraus]
  dsimp only [T,Flagged.independentChannel]
  rw [TensorFlags.flagged_kraus]
  have equalF : (Prod.fst ∘ (E.symm k)) = f.symm k.1 := rfl
  have equalU : V (id ∘ (E.symm k)) = B k.1 k.2 := by
    change B (f (f.symm k.1)) (y (y.symm k.2))=_
    rw [f.apply_symm_apply,y.apply_symm_apply]
  have pf : prob (C × Z) k = ∏ j, prob K (E.symm k j) := by
    simp only [prob,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,←Fintype.card_congr f,
      ←Fintype.card_congr y,Fintype.card_fun,Nat.cast_mul,Nat.cast_pow,inv_pow]
    simp only [I,K,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_pow]
  rw [equalF,equalU,pf]
  simp only [f.symm.injective.eq_iff]


variable {p g m h : ℕ} [Fact p.Prime]

/-- A permutation of the Hilbert basis preserves the physical Weyl system. -/
def relabelSystem {e : Type*} [Fintype e] [DecidableEq e] (f : d ≃ e) (S : PhysicalSprinkling.System p m d) :
    PhysicalSprinkling.System p m e := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ f
  have adj (M : Matrix d d ℂ) : (E M)ᴴ=E Mᴴ := rfl
  refine ⟨fun y => ChartPresentation.relabel f (S.U y),fun v => E (S.W v),
    S.card.trans (congrArg (·^2) (Fintype.card_congr f)),?_,?_,?_⟩
  · intro v w
    rw [adj,←map_mul,Matrix.trace_map,S.orth,Fintype.card_congr f]
  · intro y v
    change (E (S.U y))ᴴ*E (S.W v)*E (S.U y)=_
    rw [adj,←map_mul,←map_mul,S.conj,map_smul]
  · intro y z
    obtain ⟨a,ha,eq⟩ := S.mul y z
    exact ⟨a,ha,(map_mul E _ _).symm.trans ((congrArg E eq).trans (map_smul E _ _))⟩

/-- The physical radial coefficients are invariant under the Hilbert-basis
permutation, with an explicit pullback of each arbitrary input density. -/
theorem reindex_trace {e : Type*} [Fintype e] [DecidableEq e] (f : d ≃ e) (ρ : DensityMatrix e)
    (W : Matrix d d ℂ) : (ρ.matrix*Matrix.reindex f f W).trace =
      ((ρ.reindex f.symm).matrix*W).trace := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ f
  have round : E (ρ.reindex f.symm).matrix = ρ.matrix := by
    ext i j : 1; simp [E,DensityMatrix.reindex,Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply]
  change (ρ.matrix*E W).trace=_
  rw [←round,←map_mul,Matrix.trace_map]

/-- An all-coordinate partner system on the tensor register is the actual
tensor power of the one-use list channel when its displacement entries
are those of the chosen one-use matrices. -/
theorem partner_power [Nonempty d] (hh : 0<h) (hhp : h≤p) (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (n : ℕ)
    (S : PhysicalSprinkling.System p ((n+1)*m) (Fin (n+1) → d))
    (tensor : ∀ v (a b : Fin (n+1) → d), (S.U v : Matrix _ _ ℂ) a b = ∏ j,
      (U (BlockCoordinates.blocks (n+1) m v j) : Matrix d d ℂ) (a j) (b j)) :
    (positiveTensorPower (partner hh hhp U) n).holevo = (partner hh hhp S.U).holevo := by
  letI := nonempty_flags hhp
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  let f := (ChartPresentation.reshape (Flag p h) (n+1) m).symm
  let y := (ChartPresentation.reshape (Fin h) (n+1) m).symm
  apply pair_power _ n f y
  intro t r a b
  have block : BlockCoordinates.blocks (p:=p) (n+1) m (word (f t) (y r)) = fun j => word (t j) (r j) := by
    funext j i
    let site := finProdFinEquiv (j, i)
    have at_site {D : Type} (v : Fin (n+1) → Fin m → D) :
        (ChartPresentation.reshape D (n+1) m).symm v site = v j i :=
      congrFun (congrFun ((ChartPresentation.reshape D (n+1) m).apply_symm_apply v) j) i
    change (pick (f t site) (y r site)).val = (pick (t j i) (r j i)).val
    rw [at_site t, at_site r]
  change (starRingEnd ℂ) ((S.U (word (f t) (y r)) : Matrix _ _ ℂ) a b) =
    ∏ j, (starRingEnd ℂ) ((U (word (t j) (r j)) : Matrix d d ℂ) (a j) (b j))
  rw [tensor,block,map_prod]

/-- The chart's unregularized radial inequality for an arbitrary joint input,
which may have nontrivial kernel. -/
theorem chart_radial (A : Chart p g) (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (ρ : DensityMatrix (Fin n → A.R)) :
    (∑ v, z^(Finset.univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*(A.system n).W v).trace) ≤
      Real.exp (((n*(2*g^2):ℕ):ℝ)*(UniformRadial.slack p g+Real.log (1+((p:ℝ)-1)*z^2)/2)) := by
  let m := 2*g^2
  let E := BlockCoordinates.blocks (p:=p) n m
  let f := fun v : Fin n → Fin m → ZMod p => (∏ j, z^(Finset.univ.filter (fun i => v j i≠0)).card) *
    Complex.normSq (ρ.matrix*Moment.blockTensor (fun j => A.physical.W (v j))).trace
  have reindex : (∑ v,f (E v))=∑ v,f v := E.toEquiv.sum_comp f
  have eq : (∑ v, z^(Finset.univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*(A.system n).W v).trace) =
      ∑ v, f v := by
    rw [←reindex]
    apply Finset.sum_congr rfl
    intro v _
    rw [LocalChart.radial_weight (n:=n) (m:=m)]
    rfl
  rw [eq]
  apply (A.radius n z hz hz1 ρ.matrix ρ.positive ρ.normalized).trans_eq
  let H := 1+((p:ℝ)-1)*z^2
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hH : 0 < H := by dsimp [H]; positivity
  change Real.exp _*H^(g^2*n) = Real.exp (_*(UniformRadial.slack p g+Real.log H/2))
  conv_lhs => rw [← Real.exp_log hH,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  push_cast
  ring

/-- Uniform, per-coordinate Holevo converse for the second channel on the
same presented finite Weyl family, for every positive tensor power. -/
theorem chart_all_powers (A : Chart p g) (hh : 0<h) (hhp : h≤p) (n : ℕ)
    (u : ℝ) (hu : u=((p:ℝ)-h)/((h:ℝ)*((p:ℝ)-1))) (hu0 : 0≤u) (hu1 : u≤1) :
    (positiveTensorPower (partner hh hhp (ChartPresentation.unitaries A)) n).holevo ≤
      (((n+1)*(2*g^2):ℕ):ℝ)*(Real.log (1+((p:ℝ)-1)*u^2)/2+UniformRadial.slack p g) := by
  let m := 2*g^2
  let e := ChartPresentation.blockBasis A (n+1)
  let S := relabelSystem e (A.system (n+1))
  have ten (v : Fin ((n+1)*m) → ZMod p) (a b : Fin (n+1) → Fin (p^(m/2))) :
      (S.U v : Matrix _ _ ℂ) a b = ∏ j,(ChartPresentation.unitaries A
        (BlockCoordinates.blocks (n+1) m v j) : Matrix _ _ ℂ) (a j) (b j) := by
    have H := ChartPresentation.tensor_entries A (n+1) (BlockCoordinates.blocks (n+1) m v) a b
    unfold ChartPresentation.blockUnitaries at H
    rw [LinearEquiv.symm_apply_apply] at H
    exact H
  rw [partner_power hh hhp (ChartPresentation.unitaries A) n S ten]
  apply partner_holevo (Fact.out : p.Prime).one_lt hh hhp S
  intro ρ
  have eq (v : Fin ((n+1)*m) → ZMod p) : (ρ.matrix*S.W v).trace =
      ((ρ.reindex e.symm).matrix*(A.system (n+1)).W v).trace := reindex_trace e ρ _
  dsimp only
  rw [←hu]
  simp_rw [eq]
  rw [add_comm _ (UniformRadial.slack p g)]
  exact chart_radial A (n+1) u hu0 hu1 (ρ.reindex e.symm)

end Nonadditivity.SubsetCapacity
