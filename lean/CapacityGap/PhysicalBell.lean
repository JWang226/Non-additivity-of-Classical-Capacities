import CapacityGap.BellFlagSample
import CapacityGap.BellDecode
import CapacityGap.BellChartLaws
import Nonadditivity.HolevoTensorSuperadditivity

/-! A uniform ensemble of actual displaced Bell states attains the joint rate for the selected channel pair. -/
noncomputable section
namespace Nonadditivity.PhysicalBell
open Finset Channels Entropy SubsetCapacity BellColumns BellFlagSample LocalChart
open scoped Classical Matrix Kronecker ComplexOrder
variable {p m h : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "L" => Fin m → Flag p h

/-- The displaced Bell ensemble and its fixed decoder attain the classical readout rate. -/
theorem lower (U : G → unitary (Matrix d d ℂ)) (W : G → Matrix d d ℂ) (hW : ∀ y,W y=(U y : Matrix d d ℂ))
    (phase : G → G → ℂ) (mul : ∀ y z,W y*W z=phase y z • W (y+z))
    (unit : ∀ y z,Complex.normSq (phase y z)=1) (adj : ∀ y,(W y)ᴴ=W (-y))
    (orth : ∀ a b,((W a)ᴴ*W b).trace=if a=b then (Fintype.card d:ℂ) else 0)
    (e : (d×d)≃G) (hh : 0<h) (hhp : h≤p) (l : ℝ) (hl : 0≤l) (hl' : l≤1) :
    (m:ℝ)*l*Real.log ((p:ℝ)/h) ≤ ((Flagged.maskChannel l hl hl' U).tensor (partner hh hhp U)).holevo := by
  letI := nonempty_flags hhp
  let S := regrouped l hl hl' hh hhp U
  let f := (Equiv.refl (M×L)).prodCongr e
  let T := S.reindex (Equiv.refl _) f
  have eq : T.holevo=((Flagged.maskChannel l hl hl' U).tensor (partner hh hhp U)).holevo :=
    (KrausChannel.holevo_reindex S _ _).trans (KrausChannel.holevo_reindex _ _ _)
  rw [←eq]
  let negatedList (s : L) (i : Fin m) := (s i).val.map (Equiv.neg (ZMod p)).toEmbedding
  apply BellReadout.manuscript_readout_bound T (input W orth) (BellDecode.basis W orth e)
    l (prob L) (prob_sum _) negatedList hh (fun s i => by simp [negatedList, flag_card])
  intro a
  have reindex : (T.output (input W orth a)).matrix = Matrix.reindex f f ((S.output (input W orth a)).matrix) :=
    KrausChannel.reindex_map S (Equiv.refl _) f _
  rw [reindex]
  ext ⟨⟨b,s⟩,x⟩ ⟨⟨b',s'⟩,y⟩ : 1
  rw [BellDecode.entry]
  change ((regrouped l hl hl' hh hhp U).map (projector W a)) ((b,s),e.symm x) ((b',s'),e.symm y)=_
  rw [BellFlagSample.entry]
  split_ifs
  · let P (w : G) := projector W w (e.symm x) (e.symm y)
    have shift (z : G) (r : Fin m → Fin h) :
        let V := BellTensor.tensorUnitary (U (MaskAction.erase b z)) (BellOutput.conjugateUnitary (U (word s r)))
        (V:Matrix (d×d) (d×d) ℂ)*projector W a*(V:Matrix (d×d) (d×d) ℂ)ᴴ=projector W (a+MaskAction.erase b z-word s r) := by
      have law := BellReadout.displaced_bell_projector W phase mul adj unit a (MaskAction.erase b z) (word s r)
        (Real.sqrt (1/(Fintype.card d:ℝ)):ℂ)
      dsimp only at law
      simpa only [projector,amplitude,BellTensor.tensorUnitary,BellOutput.conjugateUnitary,hW] using law
    simp_rw [shift]
    have draw := BellDraw.expectation hh b (fun i => (s i).val) (fun i => pick (s i)) a P
    change ((BellReadout.maskMass l b*prob L s:ℝ):ℂ)*(∑ z : G,∑ r : Fin m → Fin h,
        (((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹:ℝ) * P (a+MaskAction.erase b z-BellDraw.draw (fun i => pick (s i)) r))=_
    rw [draw,Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [Complex.ofReal_mul]
    ring
  · rfl

/-- The exact pair used for the individual converses has this one-shot Holevo lower bound in nats. -/
theorem chart {p g h : ℕ} [Fact p.Prime] (A : LocalChart.Chart p g) (hh : 0<h) (hhp : h≤p)
    (l : ℝ) (hl : 0≤l) (hl' : l≤1) :
    ((2*g^2:ℕ):ℝ)*l*Real.log ((p:ℝ)/h) ≤
      ((Flagged.maskChannel l hl hl' (ChartPresentation.unitaries A)).tensor (partner hh hhp (ChartPresentation.unitaries A))).holevo := by
  obtain ⟨phase,mul,unit,adj,orth⟩ := BellChartLaws.laws A
  exact lower _ _ (fun _ => rfl) phase mul unit adj orth (BellChartLaws.index A) hh hhp l hl hl'

end Nonadditivity.PhysicalBell
