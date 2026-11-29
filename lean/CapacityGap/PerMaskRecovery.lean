import CapacityGap.PhysicalQueries
import CapacityGap.QueryMasks
import CapacityGap.RecoveryCost

/-! The word entropy argument at one pair of actual masks of a tensor power. -/
noncomputable section
namespace Nonadditivity.PerMaskRecovery
open QIT Channels Entropy CoreTensor PhysicalRecord RandomForm BlockCoordinates BlockGeometry BlockSchur
open FourierRecord SchurProjection Finset
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {n m p : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (J : UpperPairs (Fin m) → ZMod p) (alt : (oneForm J).IsAlt) (nd : (oneForm J).Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation (oneForm J) d) (card : Fintype.card (Fin m→ZMod p)=Fintype.card d*Fintype.card d)

def trial (mask : Fin (n*m) → Bool) (ρ : DensityMatrix (Fin n → d)) : DensityMatrix (Fin n → d) :=
  PhysicalRecord.masked (manyForm J) (BlockCoordinates.alt n _ alt) (BlockCoordinates.nondegenerate n _ alt nd)
    (representation n _ X) mask ρ

def maskMap (mask : Fin (n*m) → Bool) :=
  MaskAction.conditionalChannel mask (DualMask.displacement (manyForm J) (BlockCoordinates.alt n _ alt)
    (BlockCoordinates.nondegenerate n _ alt nd) (representation n _ X))

def loc {q : Fin n → ℕ} (row : ∀ j, Fin (q j) ↪ Fin m) (j : Fin n) (i : Fin (q j)) : Fin (n*m) :=
  finProdFinEquiv (j,row j i)

def parity {a c q : ℕ} (row : Fin q ↪ Fin m) (col : Fin a ↪ Fin m) (core : Fin c ↪ Fin m)
    (i : Fin q) : (Fin a → ZMod p) →ₗ[ZMod p] ZMod p :=
  (LinearMap.proj i).comp (SchurRectangle.schur row col core J).toLin'

include h₂ card in
/-- One bound for a whole finite tensor-power input. The reported error of
each row has the precise physical affinity identity, and even exceptional
blocks contribute to the unnormalized error sum with no extra factor. -/
theorem per_mask (ρ : DensityMatrix (Fin n → d)) (base mask : Fin (n*m) → Bool)
    (c b q : Fin n → ℕ) (core : ∀ j,Fin (c j) ↪ Fin m) (col : ∀ j,Fin (b j) ↪ Fin m)
    (row : ∀ j,Fin (q j) ↪ Fin m)
    (dis : ∀ j s a,core j s≠col j a) (freshCore : ∀ j i z,row j i≠core j z) (freshCol : ∀ j i z,row j i≠col j z)
    (regularCore : ∀ j,CoreCompletion.radical (oneForm J) (coreSpan (core j))=⊥)
    (hbase : DualMask.retained (p:=p) base=coreSpace core)
    (hmask : DualMask.retained mask=CoreMaskTwirl.total (manyForm J) (coreSpace core) (support J core col))
    (P : ∀ j,Fin (q j) → CMatrix (Fin n→d)) (k : ℝ) (hk : 0<k) (hP : ∀ j i,0≤P j i ∧ P j i≤1)
    (packing : ∀ j i,(maskMap J alt nd X base).map (P j i) ≤ k • 1)
    (fixed : ∀ j i,(maskMap J alt nd X (Function.update base (loc row j i) true)).map (P j i)=P j i)
    (reg : Finset (Fin n)) (L B H ω ao : ℝ) (hL : L=Real.log (p:ℝ)) (hL0 : 0<L)
    (hB : 0<B) (hH : 1≤H) (hω : 0≤ω) (hao : 0≤ao) (smallH : Real.log H≤L/2)
    (Hk : (p:ℝ)*k=H*Real.exp ω)
    (hq : ∀ j∈reg,0<q j) (size : ∀ j∈reg,(b j:ℝ)≤ao*m)
    (coef : ∀ j∈reg,(b j:ℝ)*(3*L/q j)≤49)
    (recover : ∀ j∈reg, ∀ Z : Fin (q j)→Finset (ZMod p), (∀ i,((Z i).card:ℝ)≤Real.exp (7*L/8)) →
      ((univ.filter (fun x : Fin (b j)→ZMod p => (9:ℝ)/100*q j ≤
        (univ.filter (fun i => parity J (row j) (col j) (core j) i x∈Z i)).card)).card:ℝ)≤B) :
    ∃ err : ∀ j, Fin (q j)→ℝ, (∀ j i,0≤err j i ∧ err j i≤1) ∧
      (∀ j i,
        let a := trial J alt nd X (Function.update mask (loc row j i) true) ρ
        let old := trial J alt nd X (Function.update base (loc row j i) true) ρ
        let z := trial J alt nd X mask ρ
        (a.matrix*P j i).trace=(old.matrix*P j i).trace ∧
        k*(1-err j i)=(P j i*CFC.sqrt z.matrix*P j i*CFC.sqrt z.matrix).trace.re) ∧
      ((trial J alt nd X base ρ).vonNeumann-(trial J alt nd X mask ρ).vonNeumann)/3 ≤
        (PhysicalSprinkling.sites base).card*Real.log (p:ℝ) -
          2*(Real.log (Fintype.card (Fin n→d))-(trial J alt nd X base ρ).vonNeumann) +
        ((n:ℝ)*((Real.log 2/3)*(200*B)) + (n:ℝ)*(ao*(m:ℝ))*(ω+Real.log 2) +
          49*(∑ j,∑ i,err j i) + (regᶜ.card:ℝ)*(m*L/3)) := by
  let S := coreSpace (p:=p) core
  let U := support J core col
  let F := manyForm (n:=n) J
  let ha := BlockCoordinates.alt n _ alt
  let hn := BlockCoordinates.nondegenerate n _ alt nd
  let Y := representation n _ X
  have hd := BlockCoordinates.cardinality n card
  have hc := BlockGeometry.completed (oneForm J) (fun j => coreSpan (core j)) regularCore
  obtain ⟨r,s,cr,cs,make⟩ := PhysicalQueries.common F ha hn h₂ Y hd base S hbase hc
  obtain ⟨C,hμ,hgain,hmem,chooseTests⟩ := make ρ mask U hmask
  have hi (j) := minor_isUnit J (core j) h₂ (regularCore j)
  let I := Σ j, Fin (q j)
  let v (e : I) := BlockSchur.query J core hi e.1 (row e.1 e.2)
  let id (e : I) := loc row e.1 e.2
  have fresh (e : I) := BlockSchur.fresh J core col hi e.1 (row e.1 e.2) (freshCore e.1 e.2) (freshCol e.1 e.2)
  have ln (e : I) : DualMask.retained (Function.update base (id e) true) =
      CoreMaskTwirl.total F S (Submodule.span (ZMod p) {v e}) := by
    have hb : DualMask.retained (p:=p) base=CoreMaskTwirl.total F S ⊥ := by simpa [CoreMaskTwirl.total] using hbase
    simpa only [bot_sup_eq] using QueryMasks.block_update J core hi base ⊥ hb e.1 (row e.1 e.2)
  have en (e : I) := QueryMasks.block_update J core hi mask U hmask e.1 (row e.1 e.2)
  obtain ⟨A,ha0,hpa,readout⟩ := chooseTests I id v fresh (fun e => P e.1 e.2) k hk
    (fun e => hP e.1 e.2) (fun e => packing e.1 e.2) (fun e => fixed e.1 e.2) ln en
  let μ (x : U) := mass (Flagged.bellAmplitude (C x))
  let ζ (x : U) := ket (Flagged.bellAmplitude (C x))
  have hμ0 (x : U) : 0≤μ x := mass_nonneg _
  let T (j : Fin n) := Fin (b j) → ZMod p
  let words := BlockSchur.words J core col dis hi
  let f (j : Fin n) (w : U) : T j := words.symm w j
  let g (j : Fin n) (i : Fin (q j)) := parity J (row j) (col j) (core j) i
  let E (j : Fin n) (i : Fin (q j)) := A ⟨j,i⟩
  let e (j : Fin n) (i : Fin (q j)) (w : U) := 1-((ζ w).matrix*E j i (g j i (f j w))).trace.re
  let err (j : Fin n) (i : Fin (q j)) := ∑ w,μ w*e j i w
  have sign (j : Fin n) (i : Fin (q j)) (w : U) : F.restrict (F.orthogonal S) (v ⟨j,i⟩) w.val = g j i (f j w) := by
    have t := BlockSchur.test J core col dis hi j (row j) i (words.symm w)
    rw [show BlockSchur.words J core col dis hi (words.symm w)=w from words.apply_symm_apply w] at t
    exact t
  have pos (j : Fin n) (i : Fin (q j)) (w : U) : 0≤e j i w := by
    apply sub_nonneg.mpr
    have h := Affinity.trace_mono _ (ζ w).positive (ha0 ⟨j,i⟩ (g j i (f j w))).2
    simpa only [Matrix.mul_one,(ζ w).normalized,Complex.one_re] using h
  have ele (j : Fin n) (i : Fin (q j)) (w : U) : e j i w≤1 := by
    have h := Affinity.trace_mono _ (ζ w).positive (ha0 ⟨j,i⟩ (g j i (f j w))).1
    simp only [Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re] at h
    exact sub_le_self _ h
  refine ⟨err,fun j i => ⟨sum_nonneg fun w _ => mul_nonneg (hμ0 w) (pos j i w),?_⟩,?_,?_⟩
  · exact (sum_le_sum fun w _ => mul_le_of_le_one_right (hμ0 w) (ele j i w)).trans hμ.le
  · intro j i
    have hh := readout ⟨j,i⟩
    refine ⟨hh.1,?_⟩
    have raw : 1-err j i=∑ w,μ w*((ζ w).matrix*E j i (g j i (f j w))).trace.re := by
      dsimp only [err,e]
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,show (∑ w,μ w)=1 from hμ]
      ring
    rw [raw]
    have ra := hh.2
    simp only [sign j i] at ra
    exact ra
  · have inj (x y : U) (hh : ∀ j,f j x=f j y) : x=y := words.symm.injective (funext hh)
    have Hpack (j : Fin n) (i : Fin (q j)) : (∑ y,E j i y) ≤ (H*Real.exp ω) • 1 := Hk ▸ hpa ⟨j,i⟩
    have recov := GlobalRecovery.joint_word T f inj q g E μ hμ0 hμ ζ L B H ω (by simpa using hL) hL0
      hB hH hω smallH reg hq (fun j _ i y => (ha0 ⟨j,i⟩ y).1) (fun j _ i y => (ha0 ⟨j,i⟩ y).2)
      (fun j _ i => Hpack j i) recover
    have alphabet (j : Fin n) : Real.log (Fintype.card (T j))≤(m:ℝ)*L := by
      have hj : b j≤m := by simpa using Fintype.card_le_of_injective (col j) (col j).injective
      simp only [T,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Real.log_pow,←hL]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hL0.le
    have bound := RecoveryCost.bound (m:=m) μ hμ0 hμ q b e pos reg ((Real.log 2/3)*(200*B)) ao L ω
      (by positivity) hao hω size coef (fun j => Real.log (Fintype.card (T j))) alphabet
    dsimp only at recov bound
    simp only [T,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at recov
    exact (div_le_div_of_nonneg_right hgain (by norm_num : (0:ℝ)≤3)).trans
      ((sub_le_iff_le_add.mp recov).trans (add_le_add hmem bound))

end Nonadditivity.PerMaskRecovery
