import CapacityGap.FourierRecord
import CapacityGap.ResidualTwirl

/-! The physical Fourier ensemble for a retained Weyl subspace. -/
noncomputable section
namespace Nonadditivity.ChartRecord
open QIT Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} {R M : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype M] [DecidableEq M] [Nonempty M]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)

/-- The original residual conjugations acting trivially on memory. -/
def displacement (y : V) : unitary (CMatrix (M×R)) := by
  let h := Unitary.mem_iff.mp (WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero y)
  refine ⟨(1 : CMatrix M) ⊗ₖ X.W y,Unitary.mem_iff.mpr ?_⟩
  change _ᴴ * _ = 1 ∧ _ * _ᴴ = 1
  change (X.W y)ᴴ * X.W y = 1 ∧ X.W y * (X.W y)ᴴ = 1 at h
  simp [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,h.1,h.2]

def full := KrausChannel.uniformUnitary (displacement (M:=M) B X ha)

def retained (U : Submodule (ZMod p) V) :=
  KrausChannel.uniformUnitary (fun y : B.orthogonal U => displacement (M:=M) B X ha y.val)

omit [FiniteDimensional (ZMod p) V] [Nonempty M] [Nonempty R] in
theorem retained_map (U : Submodule (ZMod p) V) (a : CMatrix (M×R)) :
    (retained B X ha U).map a = ResidualTwirl.twirl B X U a := by
  simp [retained,ResidualTwirl.twirl,displacement,KrausChannel.uniformUnitary,
    KrausChannel.randomUnitary_map,Finset.smul_sum]

omit [FiniteDimensional (ZMod p) V] [Nonempty M] [Nonempty R] in
theorem full_atom (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (w : V) (C : CMatrix M) :
    (full B X ha).map (C ⊗ₖ X.W w) = if w=0 then C ⊗ₖ X.W w else 0 := by
  have H := ChartFourier.characters B hn w 0
  simp only [map_zero,AddChar.map_zero_eq_one,star_one,mul_one] at H
  simp only [full,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,displacement,
    ChartFourier.component_character B X ha h₂,smul_smul,←Finset.sum_smul,←Finset.mul_sum,H]
  split <;> simp [Fintype.card_ne_zero]

omit [Nonempty M] [Nonempty R] in
theorem map_sum {I J : Type*} [Fintype I] [Fintype J] (T : KrausChannel (M×R) (M×R) J)
      (Z : I → CMatrix (M×R)) : T.map (∑ i,Z i)=∑ i,T.map (Z i) := by
  simp only [KrausChannel.map,Matrix.mul_sum,Matrix.sum_mul]
  rw [Finset.sum_comm]

omit [Nonempty M] in
/-- Further full twirling sends every enlarged mask to the same core output. -/
theorem full_retained (U : Submodule (ZMod p) V) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    (full B X ha).output ((retained B X ha U).output a) = (full B X ha).output a := by
  apply DensityMatrix.ext
  change (full B X ha).map ((retained B X ha U).map a.matrix)=(full B X ha).map a.matrix
  obtain ⟨C,hC⟩ := ResidualTwirl.expand_full B X ha hd a.matrix
  rw [hC,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [retained_map,ResidualTwirl.twirl_component B X U ha hn h₂]
  split_ifs with hw
  · rfl
  · have hne : w ≠ 0 := fun h => hw (h ▸ U.zero_mem)
    rw [KrausChannel.map_zero,full_atom B X ha hn h₂,if_neg hne]

omit [Nonempty M] [FiniteDimensional (ZMod p) V] in
/-- A full residual twirl is the original memory marginal tensored with
the maximally mixed residual density, for every input. -/
theorem full_map (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (A : CMatrix (M×R)) :
    (full B X ha).map A = QIT.partialTraceB A ⊗ₖ (maximallyMixed R).matrix := by
  obtain ⟨C,hC⟩ := ResidualTwirl.expand_full B X ha hd A
  have hptr (D : V → CMatrix (M×R)) : QIT.partialTraceB (∑ i,D i)=∑ i,QIT.partialTraceB (D i) := by
    ext j k : 1
    simp only [QIT.partialTraceB,Matrix.sum_apply]
    rw [Finset.sum_comm]
  have hk (w : V) : QIT.partialTraceB (C w ⊗ₖ X.W w) = (X.W w).trace • C w := QIT.partialTraceB_kronecker _ _
  rw [hC,map_sum,hptr]
  simp only [full_atom B X ha hn h₂,hk,X.trace,ite_smul,zero_smul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,X.zero,maximallyMixed,Matrix.kronecker_smul,Matrix.smul_kronecker,
    smul_smul,one_div]
  simp [Fintype.card_ne_zero]

omit [Nonempty M] [FiniteDimensional (ZMod p) V] in
theorem full_tensor (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    (full B X ha).output a = (memory a).tensor (maximallyMixed R) :=
  DensityMatrix.ext (full_map B X ha hn h₂ hd a.matrix)

omit [Nonempty M] in
theorem memory_entropy (U : Submodule (ZMod p) V) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    (memory ((retained B X ha U).output a)).vonNeumann =
      ((full B X ha).output a).vonNeumann - Real.log (Fintype.card R) := by
  rw [←full_retained B X ha U hn h₂ hd a,full_tensor B X ha hn h₂ hd,DensityMatrix.tensor_entropy,
    maximallyMixed_entropy]
  abel

omit [Nonempty M] [FiniteDimensional (ZMod p) V] [Nonempty R] in
/-- Any test supported on a retained subspace has exactly its original
expectation after a larger retained-mask twirl. -/
theorem retained_expectation (U S : Submodule (ZMod p) V) (hU : U ≤ S) (h₂ : (2:ZMod p)≠0)
    (a P : CMatrix (M×R)) (hP : P ∈ ChartFourier.algebra B X U) :
    (((retained B X ha S).map a)*P).trace = (a*P).trace := by
  obtain ⟨C,hC⟩ := ChartFourier.expansion_of_mem B X U hP
  let Y (y : B.orthogonal S) : unitary (CMatrix (M×R)) := displacement B X ha y.val
  have invariant (y : B.orthogonal S) :
      ((Y y : CMatrix (M×R))*P*(Y y : CMatrix (M×R))ᴴ)=P := by
    rw [hC,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    change ((1:CMatrix M) ⊗ₖ X.W y.val)*(C z ⊗ₖ X.W z.val)*((1:CMatrix M) ⊗ₖ X.W y.val)ᴴ=_
    rw [ChartFourier.component_character B X ha h₂]
    have hz := ha.isRefl _ _ (y.property z.val (hU z.property))
    simp [hz]
  have term (y : B.orthogonal S) :
      (((Y y : CMatrix (M×R))*a*(Y y : CMatrix (M×R))ᴴ)*P).trace=(a*P).trace := by
    have hu : (Y y : CMatrix (M×R))ᴴ*(Y y : CMatrix (M×R))=1 := Unitary.coe_star_mul_self _
    have fixed : (Y y : CMatrix (M×R))ᴴ*P*(Y y : CMatrix (M×R))=P := by
      conv_lhs => arg 1; arg 2; rw [←invariant y]
      simp only [Matrix.mul_assoc,hu,Matrix.mul_one]
      rw [←Matrix.mul_assoc,hu,Matrix.one_mul]
    calc
      _ = ((Y y : CMatrix (M×R))*(a*(Y y : CMatrix (M×R))ᴴ*P)).trace := by simp only [Matrix.mul_assoc]
      _ = ((a*(Y y : CMatrix (M×R))ᴴ*P)*(Y y : CMatrix (M×R))).trace := Matrix.trace_mul_comm _ _
      _ = (a*((Y y : CMatrix (M×R))ᴴ*P*(Y y : CMatrix (M×R)))).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [fixed]
  change (((KrausChannel.uniformUnitary Y).map a)*P).trace=_
  simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,term]
  have hcard : (Fintype.card (B.orthogonal S):ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div,Complex.ofReal_inv,
    Complex.ofReal_natCast,←mul_assoc,mul_inv_cancel₀ hcard,one_mul]

/-- Both entropy inequalities use the same normalized word ensemble on the
actual two-copy memory and the same physical input for both masks. -/
theorem entropy_bounds (U : Submodule (ZMod p) V) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (a : DensityMatrix (M×R)) :
    let b := (retained B X ha U).output a
    ∃ C : U → CMatrix M,
      (∑ u,C u ⊗ₖ X.W u.val) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b ∧
      ∃ hv : ∑ u, mass (Flagged.bellAmplitude (C u))=1,
      (full B X ha |>.output a).vonNeumann-b.vonNeumann ≤ shannon (fun u => mass (Flagged.bellAmplitude (C u))) ∧
      (vectorEnsemble (fun u => Flagged.bellAmplitude (C u)) hv).holevoInformation*Real.log 2 ≤
        2*(memory b).vonNeumann := by
  let b := (retained B X ha U).output a
  have hb : b.matrix = ResidualTwirl.twirl B X U a.matrix := retained_map B X ha U _
  obtain ⟨C,hC⟩ := ResidualTwirl.sqrt_twirl B X U ha hn h₂ hd a.positive
  let c : ℂ := Real.sqrt (Fintype.card R)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have heq : (∑ u,C u ⊗ₖ X.W u.val)=c • Affinity.root b := by
    rw [Affinity.root_eq_cfc,hb,hC,←Finset.smul_sum]
    change _=c • c⁻¹ • _
    rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  have hD (u v : U) : ((X.W u.val)ᴴ * X.W v.val).trace = if u=v then (Fintype.card R:ℂ) else 0 := by
    simpa [Subtype.val_inj,eq_comm] using WeylBasis.orthogonal B X.W ha X.mul X.adjoint X.trace u.val v.val
  obtain ⟨hv,hmem⟩ := memory_information_from_expansion C (fun u : U => X.W u.val) b hD heq
  refine ⟨C,heq,hv,?_,hmem⟩
  rw [←full_retained B X ha U hn h₂ hd a]
  apply physical_word_gain C (fun u : U => X.W u.val) b (displacement B X ha)
    (fun y u => ZMod.stdAddChar (B y u.val)) hD heq
  · exact fun y u => ChartFourier.component_character B X ha h₂ y u.val (C u)
  · apply normalized_characters
    intro u v
    simpa only [Subtype.val_inj] using ChartFourier.characters B hn u.val v.val

end Nonadditivity.ChartRecord
