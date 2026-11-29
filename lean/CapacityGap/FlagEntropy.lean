import CapacityGap.MaskAction
import CapacityGap.QITState
import QIT.Information.Entropy.EntropyTensorPower
import Nonadditivity.QuantumHolevo

/-! Entropy and Holevo bounds for the actual reported mask, including the
classical flag entropy, which cancels between signals and their average. -/
noncomputable section
namespace Nonadditivity.FlagEntropy
open Entropy Channels StateEnsembles
open scoped Matrix NNReal
variable {d F : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F]

theorem entropy_of_flags (w : F → ℝ) (hw : ∀ f, 0 ≤ w f) (hs : ∑ f, w f = 1)
    (s : F → DensityMatrix d) (τ : DensityMatrix (F × d))
    (diag : ∀ f i j, τ.matrix (f,i) (f,j) = (w f : ℂ) * (s f).matrix i j)
    (off : ∀ f g, f ≠ g → ∀ i j, τ.matrix (f,i) (g,j) = 0) :
    τ.vonNeumann = shannon w + ∑ f, w f * (s f).vonNeumann := by
  let pr (f : F) : ℝ≥0 := ⟨w f, hw f⟩
  have hpr : ∑ f, pr f = 1 := by
    apply Subtype.ext
    change ((∑ f, pr f : ℝ≥0) : ℝ) = 1
    rw [NNReal.coe_sum]
    exact hs
  let E : QIT.Ensemble F d := ⟨pr, hpr, fun f => toState (s f)⟩
  have eq : toState τ = E.cqState := by
    apply QIT.State.ext
    ext ⟨f,i⟩ ⟨g,j⟩ : 1
    change τ.matrix (f,i) (g,j) = QIT.Classical.block E.cqState.matrix f g i j
    by_cases h : f = g
    · subst g; rw [QIT.Classical.cqState_block_self, diag]; rfl
    · rw [QIT.Classical.cqState_block_ne E h, off f g h]; rfl
  rw [← toState_entropy, eq, QIT.cqState_vonNeumann, add_mul]
  change (-(∑ i, QIT.xlog2 (w i))) * Real.log 2 +
      (∑ i, w i * (toState (s i)).vonNeumann) * Real.log 2 = _
  rw [shannon_bits_to_nats, Finset.sum_mul]
  simp only [mul_assoc, toState_entropy]

theorem range_holevo {a c k : Type*} [Fintype a] [Nonempty a] [DecidableEq a]
    [Fintype c] [DecidableEq c] [Fintype k] (T : KrausChannel a c k) (l u : ℝ)
    (bound : ∀ ρ, l ≤ (T.output ρ).vonNeumann ∧ (T.output ρ).vonNeumann ≤ u) : T.holevo ≤ u-l := by
  obtain ⟨s, hs⟩ := T.outputs_nonempty
  have nonempty : (Set.range fun e : Ensemble T.outputs => e.information).Nonempty :=
    ⟨_, singleton s hs, rfl⟩
  apply csSup_le nonempty
  rintro _ ⟨e, rfl⟩
  have pre (i : Fin e.size) : ∃ a, T.output a = e.state i := e.state_mem i
  choose input hi using pre
  let τ := DensityMatrix.mixture e.weight e.weight_nonneg e.weight_sum input
  have eq : (T.output τ).matrix = e.average.matrix := by
    change T.linearMap (∑ i, (e.weight i : ℂ) • (input i).matrix) = ∑ i, (e.weight i : ℂ) • (e.state i).matrix
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg ((e.weight i : ℂ) • ·) (congrArg DensityMatrix.matrix (hi i))
  have upper := (bound τ).2
  rw [DensityMatrix.ext eq] at upper
  have lower : l ≤ ∑ i, e.weight i * (e.state i).vonNeumann := calc
    l = ∑ i, e.weight i * l := by rw [← Finset.sum_mul, e.weight_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hi i) ▸ (bound (input i)).1) (e.weight_nonneg i)
  exact sub_le_sub upper lower

variable {p m : ℕ} [NeZero p]
theorem mask_holevo [Nonempty d] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (R : ℝ)
    (h : ∀ ρ : DensityMatrix d, (∑ b, Tilt.maskMass r b * (Real.log (Fintype.card d) -
      ((MaskAction.conditionalChannel b U).output ρ).vonNeumann)) ≤ R) :
    (Flagged.maskChannel r hr0 hr1 U).holevo ≤ R := by
  let w := Tilt.maskMass (m := m) r
  have hw (b) : 0 ≤ w b := Finset.prod_nonneg fun i _ => by split <;> linarith
  have sum : ∑ b, w b = 1 := by simpa [w,Tilt.maskMass] using Tilt.supportSurvival r (∅ : Finset (Fin m))
  have entropy (ρ : DensityMatrix d) := entropy_of_flags w hw sum
    (fun b => (MaskAction.conditionalChannel b U).output ρ) ((Flagged.maskChannel r hr0 hr1 U).output ρ)
    (fun b => MaskAction.maskChannel_block r hr0 hr1 U b ρ.matrix) (by
      intro f g hfg i j
      simp only [KrausChannel.output_matrix, Flagged.maskChannel, Flagged.independentChannel,
        Flagged.channel_entry, if_neg hfg])
  let u := shannon w + Real.log (Fintype.card d)
  have k (A : ℝ) : ∑ b, w b * A = A := by rw [← Finset.sum_mul, sum, one_mul]
  have hh := range_holevo (Flagged.maskChannel r hr0 hr1 U) (u-R) u (fun ρ => by
    rw [entropy ρ]
    have lo := h ρ
    change (∑ b, w b * _) ≤ R at lo
    simp only [mul_sub, Finset.sum_sub_distrib, k] at lo
    have up := Finset.sum_le_sum (s := Finset.univ) (fun b _ => mul_le_mul_of_nonneg_left
      (((MaskAction.conditionalChannel b U).output ρ).vonNeumann_le_log_dim) (hw b))
    rw [k] at up
    dsimp [u]; constructor <;> linarith only [lo,up])
  linarith only [hh]

end Nonadditivity.FlagEntropy
