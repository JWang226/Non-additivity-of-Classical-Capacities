import CapacityGap.ChartRecord
import CapacityGap.CoreMaskTwirl
import CapacityGap.ChartTransport

/-! For the original physical mask channels, the same ensemble obeys both entropy bounds. -/
noncomputable section
namespace Nonadditivity.PhysicalRecord
open Finset Channels Entropy CoreTensor FourierRecord
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]

theorem retained_bot_map (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (a : Matrix (M×R) (M×R) ℂ) :
    (ChartRecord.retained B X ha ⊥).map a = (ChartRecord.full B X ha).map a := by
  obtain ⟨C,hC⟩ := ResidualTwirl.expand_full B X ha hd a
  rw [hC,ChartRecord.map_sum,ChartRecord.map_sum]
  apply sum_congr rfl
  intro w _
  rw [ChartRecord.retained_map,ResidualTwirl.twirl_component B X ⊥ ha hn h₂,ChartRecord.full_atom B X ha hn h₂]
  simp only [Submodule.mem_bot]

theorem retained_bot (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (a : DensityMatrix (M×R)) :
    (ChartRecord.retained B X ha ⊥).output a = (ChartRecord.full B X ha).output a :=
  DensityMatrix.ext (retained_bot_map B X ha hn h₂ hd a.matrix)

variable {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (h₂ : (2:ZMod p)≠0) (X : Representation B d) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)

def masked (mask : Fin m → Bool) (a : DensityMatrix d) :=
  (MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)).output a

include h₂ hd in
/-- Fixing a completed core fixes its chart for all enlargements, all physical
inputs and all measures on those inputs. Both inequalities below concern one word ensemble. -/
theorem bounds (core : Fin m → Bool) (S : Submodule (ZMod p) (Fin m → ZMod p)) (hS : DualMask.retained core=S)
    (hcore : CoreCompletion.radical B S=⊥) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S))
      (C : Representation (B.restrict (B.orthogonal S)) s)
      (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      (∀ (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask=CoreMaskTwirl.total B S U → ∀ b : Matrix d d ℂ,
          g ((MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)).map b) =
            ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b)) ∧
      ∀ (a : DensityMatrix d) (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask = CoreMaskTwirl.total B S U →
        ∃ D : U → Matrix r r ℂ,
          (∑ u, D u ⊗ₖ C.W u.val) = ((Real.sqrt (Fintype.card s):ℝ):ℂ) •
            Affinity.root (ChartTransport.state g (masked B ha hn X mask a)) ∧
          ∃ hD : ∑ u, mass (Flagged.bellAmplitude (D u))=1,
            (masked B ha hn X core a).vonNeumann-(masked B ha hn X mask a).vonNeumann ≤
              shannon (fun u => mass (Flagged.bellAmplitude (D u))) ∧
            (vectorEnsemble (fun u => Flagged.bellAmplitude (D u)) hD).holevoInformation*Real.log 2 ≤
              2*((masked B ha hn X core a).vonNeumann-Real.log (Fintype.card s)) := by
  obtain ⟨r,s,hc,A,C,g,cr,cs,hg,ht⟩ := CoreMaskTwirl.physical_chart B ha hn h₂ S hcore X hd
  let D := B.restrict (B.orthogonal S)
  have hD : D.IsAlt := fun x => ha x.val
  have hN := (residual_nondegenerate B ha hn S hcore).2.2
  have ht' (a : DensityMatrix d) (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S))
      (h : DualMask.retained mask=CoreMaskTwirl.total B S U) :
      ChartTransport.state g (masked B ha hn X mask a) = (ChartRecord.retained D C hD U).output (ChartTransport.state g a) := by
    apply DensityMatrix.ext
    exact (ht mask U h a.matrix).trans (ChartRecord.retained_map D C hD U _).symm
  refine ⟨r,s,C,g,cr,cs,ht,?_⟩
  intro a mask U h
  have full : ChartTransport.state g (masked B ha hn X core a) = (ChartRecord.full D C hD).output (ChartTransport.state g a) := by
    rw [←retained_bot D C hD hN h₂ cs]
    exact ht' a core ⊥ (by simpa [CoreMaskTwirl.total] using hS)
  obtain ⟨F,hF,b,hw,hm⟩ := ChartRecord.entropy_bounds D C hD U hN h₂ cs (ChartTransport.state g a)
  refine ⟨F,(ht' a mask U h).symm ▸ hF,b,?_,?_⟩
  · rwa [←ht' a mask U h,←full,ChartTransport.entropy,ChartTransport.entropy] at hw
  · rwa [ChartRecord.memory_entropy D C hD U hN h₂ cs,←full,ChartTransport.entropy] at hm

end Nonadditivity.PhysicalRecord
