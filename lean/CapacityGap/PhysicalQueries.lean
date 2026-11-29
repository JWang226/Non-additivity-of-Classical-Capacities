import CapacityGap.ChartQuery
import CapacityGap.PhysicalRecord
import CapacityGap.RecordInformation
import CapacityGap.BlockCompletion

/-! A common Fourier-record ensemble and all of its coordinate tests on the
original physical mask states of one channel, in one completed core chart. -/
noncomputable section
namespace Nonadditivity.PhysicalQueries
open QIT Entropy Channels CoreTensor FourierRecord PhysicalRecord
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder
universe w
variable {p m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

omit [Nonempty d] in
private theorem transported_sqrt {e : Type*} [Fintype e] [DecidableEq e]
    (g : CMatrix d ≃⋆ₐ[ℂ] CMatrix e) (a : DensityMatrix d) :
    g (CFC.sqrt a.matrix)=CFC.sqrt (ChartTransport.state g a).matrix := by
  rw [←Affinity.root_eq_cfc a]
  have h := CFC.sqrt_mul_self (g (Affinity.root a)) (ChartTransport.positive g (Affinity.root_psd a)).nonneg
  rw [←map_mul,Affinity.root_sq] at h
  exact h.symm

omit [Nonempty d] in
private theorem transported_scalar {e : Type*} [Fintype e] [DecidableEq e]
    (g : CMatrix d ≃⋆ₐ[ℂ] CMatrix e) (k : ℝ) :
    g (k • (1:CMatrix d))=k • (1:CMatrix e) := by
  change g ((k:ℂ) • (1:CMatrix d))=(k:ℂ) • (1:CMatrix e)
  rw [map_smul,map_one]

variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)

include h₂ hd in
/-- The chart is fixed at the completed core, before the density, enlargement
and query family. A single coefficient family both witnesses the entropy
bounds and supplies the word states measured at every query. -/
theorem common (core : Mask) (S : Submodule (ZMod p) (Fin m → ZMod p)) (hS : DualMask.retained core=S)
    (hcore : CoreCompletion.radical B S=⊥) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S)),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      ∀ (a : DensityMatrix d) (mask : Mask) (U : Submodule (ZMod p) (B.orthogonal S)),
      DualMask.retained mask=CoreMaskTwirl.total B S U →
      ∃ (C : U → CMatrix r) (hC : ∑ w,mass (Flagged.bellAmplitude (C w))=1),
        (masked B ha hn X core a).vonNeumann-(masked B ha hn X mask a).vonNeumann ≤
          shannon (fun w => mass (Flagged.bellAmplitude (C w))) ∧
        (DensityMatrix.mixture (fun w => mass (Flagged.bellAmplitude (C w)))
          (fun _ => mass_nonneg _) hC (fun w => ket (Flagged.bellAmplitude (C w)))).vonNeumann -
          (∑ w,mass (Flagged.bellAmplitude (C w))*(ket (Flagged.bellAmplitude (C w))).vonNeumann) ≤
          (PhysicalSprinkling.sites core).card*Real.log (p:ℝ) -
            2*(Real.log (Fintype.card d)-(masked B ha hn X core a).vonNeumann) ∧
        ∀ (Q : Type w) (loc : Q → Fin m) (v : Q → B.orthogonal S), (∀ i,v i∉U) →
        ∀ (P : Q → CMatrix d) (k : ℝ), 0<k →
        (∀ i,0≤P i ∧ P i≤1) →
        (∀ i, (MaskAction.conditionalChannel core (DualMask.displacement B ha hn X)).map (P i) ≤ k • 1) →
        (∀ i, (MaskAction.conditionalChannel (Function.update core (loc i) true)
          (DualMask.displacement B ha hn X)).map (P i)=P i) →
        (∀ i,DualMask.retained (Function.update core (loc i) true)=
          CoreMaskTwirl.total B S (Submodule.span (ZMod p) {v i})) →
        (∀ i,DualMask.retained (Function.update mask (loc i) true)=
          CoreMaskTwirl.total B S (U ⊔ Submodule.span (ZMod p) {v i})) →
        ∃ A : Q → ZMod p → CMatrix (r×r),
          (∀ i y,0≤A i y ∧ A i y≤1) ∧ (∀ i,(∑ y,A i y)≤((p:ℝ)*k) • 1) ∧
          ∀ i,
          let α := masked B ha hn X (Function.update mask (loc i) true) a
          let old := masked B ha hn X (Function.update core (loc i) true) a
          let b := masked B ha hn X mask a
          (α.matrix*P i).trace=(old.matrix*P i).trace ∧
          k*(∑ w,mass (Flagged.bellAmplitude (C w))*((ket (Flagged.bellAmplitude (C w))).matrix*
            A i ((B.restrict (B.orthogonal S)) (v i) w.val)).trace.re) =
            (P i*CFC.sqrt b.matrix*P i*CFC.sqrt b.matrix).trace.re := by
  obtain ⟨r,s,Y,g,cr,cs,ht,hbounds⟩ := PhysicalRecord.bounds B ha hn h₂ X hd core S hS hcore
  let F := B.restrict (B.orthogonal S)
  have ha' : F.IsAlt := fun z => ha z.val
  have hn' := (CoreTensor.residual_nondegenerate B ha hn S hcore).2.2
  let T (mask : Mask) := MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)
  have hmap (mask : Mask) (U : Submodule (ZMod p) (B.orthogonal S))
      (h : DualMask.retained mask=CoreMaskTwirl.total B S U) (b : CMatrix d) :
      g ((T mask).map b)=(ChartRecord.retained F Y ha' U).map (g b) :=
    (ht mask U h b).trans (ChartRecord.retained_map F Y ha' U _).symm
  have hstate (mask : Mask) (U : Submodule (ZMod p) (B.orthogonal S))
      (h : DualMask.retained mask=CoreMaskTwirl.total B S U) (a : DensityMatrix d) :
      ChartTransport.state g (masked B ha hn X mask a)=(ChartRecord.retained F Y ha' U).output (ChartTransport.state g a) :=
    DensityMatrix.ext (hmap mask U h _)
  have hfull (P : CMatrix d) : g ((T core).map P)=(ChartRecord.full F Y ha').map (g P) :=
    (hmap core ⊥ (by simpa [CoreMaskTwirl.total] using hS) P).trans (PhysicalRecord.retained_bot_map F Y ha' hn' h₂ cs _)
  refine ⟨r,s,cr,cs,?_⟩
  intro a mask U hu
  obtain ⟨C,eC,hC,hgain,hmem⟩ := hbounds a mask U hu
  have cnt : Fintype.card (DualMask.retained (p:=p) core)=Fintype.card r*Fintype.card r := by rw [hS]; exact cr
  rw [information_nats,BlockCompletion.memory g core cnt] at hmem
  refine ⟨C,hC,hgain,hmem,?_⟩
  intro Q loc v fresh P k hk hP hpack hfix hline hext
  have each (i : Q) := ChartQuery.supported_tests F Y ha' hn' h₂ cs (ChartTransport.state g a)
    (v i) (fun h => fresh i (h ▸ U.zero_mem)) (g (P i))
    (by simpa only [map_zero] using ChartTransport.order g (hP i).1)
    (by simpa only [map_one] using ChartTransport.order g (hP i).2) k hk
    (by rw [←hmap _ _ (hline i),show (T (Function.update core (loc i) true)).map (P i)=P i from hfix i])
    (by rw [←hfull (P i),←transported_scalar g k]; exact ChartTransport.order g (hpack i))
  choose A hA hK hit using each
  refine ⟨A,hA,hK,?_⟩
  intro i
  have hi := hit i U (fresh i)
  dsimp only at hi
  rw [←hstate _ _ (hline i),←hstate _ _ (hext i),←hstate _ _ hu] at hi
  have acc := hi.2 C eC
  have pull (z : DensityMatrix d) : ((ChartTransport.state g z).matrix*g (P i)).trace=(z.matrix*P i).trace := by
    change (g z.matrix*g (P i)).trace=_
    rw [←map_mul,ChartTransport.trace]
  refine ⟨(pull _).symm.trans (hi.1.trans (pull _)),?_⟩
  rw [←transported_sqrt g (masked B ha hn X mask a)] at acc
  simpa only [←map_mul,ChartTransport.trace] using acc

end Nonadditivity.PhysicalQueries
