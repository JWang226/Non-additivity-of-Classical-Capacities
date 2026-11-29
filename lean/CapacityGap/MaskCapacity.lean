import CapacityGap.TensorFlags
import CapacityGap.FlagEntropy
import CapacityGap.ChartPresentation

/-! All positive tensor powers of the chosen first Kraus channel. The
coordinate mask, its flag, and the sampled symbol are regrouped together. -/
noncomputable section
namespace Nonadditivity.MaskCapacity
open Channels Entropy LocalChart RegularizedHolevo ChartPresentation
open scoped Matrix

theorem power {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (r : ℝ) (hr : 0≤r) (hr1 : r≤1) (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (n : ℕ)
    (A : (Fin ((n+1)*m) → ZMod p) → unitary (Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ))
    (tensor : ∀ (x : Fin ((n+1)*m) → ZMod p) (a b : Fin (n+1) → d),
      (A x : Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ) a b =
        ∏ j,(U (reshape (ZMod p) (n+1) m x j) : Matrix d d ℂ) (a j) (b j)) :
    (positiveTensorPower (Flagged.maskChannel r hr hr1 U) n).holevo =
      (Flagged.maskChannel r hr hr1 A).holevo := by
  let K := Bool × ZMod p
  let sample (k : K) := (if k.1 then r else 1-r)/(p:ℝ)
  let v (k : K) : ZMod p := if k.1 then 0 else k.2
  let w (x : Fin m → K) := ∏ i,sample (x i)
  let flag (x : Fin m → K) (i : Fin m) := (x i).1
  let X (x : Fin m → K) := U (v ∘ x)
  have hw (x) : 0≤w x := Finset.prod_nonneg fun i _ => by unfold sample; apply div_nonneg _ (Nat.cast_nonneg _); split <;> linarith
  have ws : ∑ k,w k=1 := by
    have one : ∑ a : K,sample a=1 := by
      have hp : (p:ℝ)≠0 := by exact_mod_cast NeZero.ne p
      simp [K,sample,Fintype.sum_prod_type,ZMod.card,hp,div_eq_mul_inv,mul_left_comm]
      field_simp
      ring
    change (∑ k : Fin m → K, ∏ i,sample (k i))=1
    rw [←Fintype.prod_sum]; simp [one]
  let vflat (x : Fin (n+1) → Fin m → K) := v ∘ (reshape K (n+1) m).symm x
  let AF (x : Fin (n+1) → Fin m → K) := A (vflat x)
  have ten (x : Fin (n+1) → Fin m → K) (a b : Fin (n+1) → d) :
      (AF x : Matrix _ _ ℂ) a b=∏ j,(X (x j) : Matrix d d ℂ) (a j) (b j) := by
    change (A (vflat x) : Matrix _ _ ℂ) a b = _
    rw [tensor]
    apply Finset.prod_congr rfl
    intro j _
    have eq : reshape (ZMod p) (n+1) m (vflat x) j = v ∘ x j := by
      funext i
      exact congrArg v (congrFun (congrFun ((reshape K (n+1) m).apply_symm_apply x) j) i)
    rw [eq]
  change (positiveTensorPower (Flagged.channel w hw ws X flag) n).holevo=_
  rw [TensorFlags.power_holevo w hw ws X flag n AF ten]
  let S := Flagged.independentChannel w hw ws flag id AF
  let F := ((reshape Bool (n+1) m).symm.prodCongr (Equiv.refl (Fin (n+1) → d)))
  let T := S.reindex (Equiv.refl _) F
  rw [←KrausChannel.holevo_reindex S (Equiv.refl _) F]
  apply KrausChannel.holevo_eq_of_map_eq T _
  intro Z
  apply (KrausChannel.map_eq_of_kraus_equiv T _ (reshape K (n+1) m).symm _ Z).symm
  intro k
  ext ⟨b,a⟩ y : 1
  let k' := reshape K (n+1) m k
  change (Flagged.channel _ _ _ _ _).kraus k (b,a) y=
    (Flagged.channel _ _ _ _ _).kraus k' (reshape Bool (n+1) m b,a) y
  rw [TensorFlags.flagged_kraus,TensorFlags.flagged_kraus]
  have mass : (∏ i,sample (k i)) = ∏ j,w (k' j) := by
    rw [←finProdFinEquiv.prod_comp (fun i => sample (k i)),Fintype.prod_prod_type]; rfl
  have flags : (fun i => (k i).1)=b ↔ (flag ∘ k')=reshape Bool (n+1) m b := by
    exact (reshape Bool (n+1) m).injective.eq_iff.symm
  change (if (fun i => (k i).1)=b then ((Real.sqrt (∏ i,sample (k i)):ℝ):ℂ)*
    (A (v ∘ k) : Matrix _ _ ℂ) a y else 0) =
    (if flag ∘ k'=reshape Bool (n+1) m b then ((Real.sqrt (∏ j,w (k' j)):ℝ):ℂ)*
    (AF k' : Matrix _ _ ℂ) a y else 0)
  have ve : vflat k' = v ∘ k := by simp [vflat,k']
  simp only [flags,mass,AF,ve]

theorem all_rates {p g : ℕ} [Fact p.Prime] (A : Chart p g) (l B ε : ℝ)
    (hl : 0≤l) (hl1 : l≤1) (h : A.shortfall l B ε) (n : ℕ) :
    (positiveTensorPower (Flagged.maskChannel l hl hl1 (unitaries A)) n).holevo ≤
      (((n+1)*(2*g^2):ℕ):ℝ)*(B-ε) := by
  let n' := n+1
  let m := 2*g^2
  let E := reshape (ZMod p) n' m
  let U' := fun x : Fin (n'*m) → ZMod p => blockUnitaries A n' (E x)
  rw [power l hl hl1 (unitaries A) n U' (fun x => tensor_entries A n' _)]
  apply FlagEntropy.mask_holevo
  intro ρ
  have hraw := all_powers A l B ε h n ρ
  let eval (b : Fin n' → Fin m → Bool) :=
    (∏ j,∏ i,if b j i then l else 1-l) *
    (Real.log (Fintype.card (Fin n' → Fin (p^(m/2))))-
      ((KrausChannel.uniformUnitary (fun y : Fin n' → Fin m → ZMod p => blockUnitaries A n'
        (fun j i => if b j i then 0 else y j i))).output ρ).vonNeumann)
  change (∑ b,eval b)≤_ at hraw
  rw [←(reshape Bool n' m).sum_comp eval] at hraw
  refine le_trans (le_of_eq ?_) hraw
  apply Finset.sum_congr rfl
  intro b _
  let V := fun y : Fin n' → Fin m → ZMod p => blockUnitaries A n'
    (fun j i => if reshape Bool n' m b j i then 0 else y j i)
  let X := MaskAction.conditionalChannel b U'
  let Y := KrausChannel.uniformUnitary V
  let D := Fin n' → Fin (p^(m/2))
  have same (k : Fin n' → Fin m → ZMod p) :
      (V k : Matrix D D ℂ) = Matrix.reindex (Equiv.refl D) (Equiv.refl D)
        (U' (MaskAction.erase b (E.symm k)) : Matrix D D ℂ) := by
    rw [Matrix.reindex_refl_refl]
    apply congrArg (fun z => (blockUnitaries A n' z : Matrix D D ℂ))
    funext j i
    have at_site : E.symm k (finProdFinEquiv (j,i)) = k j i :=
      congrFun (congrFun (E.apply_symm_apply k) j) i
    change (if b _ then 0 else k j i) = (if b _ then 0 else E.symm k (finProdFinEquiv (j,i)))
    rw [at_site]
  have eq : Y.output ρ = X.output ρ := by
    simpa only [DensityMatrix.reindex_refl] using
      uniform_relabel (Equiv.refl _) E (fun z => U' (MaskAction.erase b z)) V same ρ
  change Tilt.maskMass l b*(_-(X.output ρ).vonNeumann)=_ * (_-(Y.output ρ).vonNeumann)
  rw [weight,eq]

end Nonadditivity.MaskCapacity
