import CapacityGap.SMUniformRowsQuantum
import QIT.Classical.Bridge
import QIT.Information.Entropy.ConditionalEntropyConcavity

/-! Strong subadditivity for the classical answers of independent rows and
their common quantum memory. Entropies below are in nats. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Entropy Channels PosteriorEntropy Finset
open FlagEntropy (toState toState_entropy)
open scoped Classical Matrix NNReal

variable {X Y d : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype d] [DecidableEq d] [Nonempty d]

private abbrev average {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) : DensityMatrix D :=
  posterior (fun _ => 1) (fun _ => zero_le_one) ρ s

private theorem count_mass (s : Finset X) : TreeBudget.mass (fun _ => (1 : ℝ)) s = s.card := by
  simp [TreeBudget.mass]

private theorem positive_mass (s : Finset X) (hs : s.Nonempty) :
    0 < TreeBudget.mass (fun _ => (1:ℝ)) s := by rw [count_mass]; exact_mod_cast hs.card_pos

omit [Fintype Y] [Nonempty Y] in
private theorem scale_prob (s : Finset X) (hs : s.Nonempty) (f : X → Y) (y : Y) :
    (s.card:ℝ)*prob (fun _ => 1) s f y = (cell s f y).card := by
  simpa only [count_mass] using weighted_probability _ s f (positive_mass s hs) y

/-- The classical basis label is adjoined to each word's original matrix. -/
private def tagged (f : X → Y) (ρ : X → DensityMatrix d) (x : X) : DensityMatrix (Y × d) :=
  let τ := (QIT.Classical.basisState (f x)).prod (toState (ρ x))
  ⟨τ.matrix,τ.pos,τ.trace_eq_one⟩

omit [Nonempty Y] [Nonempty d] in
private theorem tag_entry (f : X → Y) (ρ : X → DensityMatrix d) (x : X) (a b : Y) (i j : d) :
    (tagged f ρ x).matrix (a,i) (b,j) =
      if f x = a ∧ f x = b then (ρ x).matrix i j else 0 := by
  simp [tagged, QIT.Classical.basisState_prod_matrix_apply,Matrix.single_apply,ite_mul,toState]

private theorem avg_entry {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) (i j : D) :
    (s.card:ℂ)*(average ρ s).matrix i j = ∑ x ∈ s, (ρ x).matrix i j := by
  have h := congrArg (fun A : Matrix D D ℂ => A i j)
    (weighted_posterior (fun _ => 1) (fun _ => zero_le_one) ρ s)
  simpa only [count_mass, Complex.ofReal_natCast, Complex.ofReal_one, one_smul,
    Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul] using h

private def ensemble {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) (hs : s.Nonempty) (f : X → Y) : QIT.Ensemble Y D where
  probs y := ⟨_, prob_pos _ (fun _ => zero_le_one) s f y⟩
  weights_sum := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    exact prob_sum _ _ _ (positive_mass s hs)
  states y := toState (average ρ (cell s f y))

omit [Nonempty Y] in
private theorem avg_ensemble {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    (ρ : X → DensityMatrix D) (s : Finset X) (hs : s.Nonempty) (f : X → Y) :
    (ensemble ρ s hs f).averageState = toState (average ρ s) := by
  apply QIT.State.ext
  rw [QIT.Ensemble.averageState_matrix]
  change _ = (posterior (fun _ => 1) (fun _ => zero_le_one) ρ s).matrix
  rw [← average_children _ _ ρ s f (positive_mass s hs)]
  ext i j : 1
  simp [ensemble, toState, DensityMatrix.mixture_matrix,Matrix.sum_apply, Matrix.smul_apply,
    NNReal.smul_def, Complex.real_smul]
  rfl

private theorem cq_ensemble (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) (hs : s.Nonempty) :
    toState (average (tagged f ρ) s) = (ensemble ρ s hs f).cqState := by
  apply QIT.State.ext
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  change (average (tagged f ρ) s).matrix (a,i) (b,j) =
    QIT.Classical.block (ensemble ρ s hs f).cqState.matrix a b i j
  have hsc : (s.card:ℂ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  apply mul_left_cancel₀ hsc
  rw [avg_entry]
  by_cases hab : a=b
  · subst b
    rw [QIT.Classical.cqState_block_self]
    change _ = (s.card:ℂ)*((prob (fun _ => 1) s f a :ℂ)*(average ρ (cell s f a)).matrix i j)
    have scale := congrArg Complex.ofReal (scale_prob s hs f a)
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at scale
    rw [← mul_assoc,scale,avg_entry]
    simp [tag_entry,cell,Finset.sum_filter]
  · rw [QIT.Classical.cqState_block_ne _ hab]
    change _ = (s.card:ℂ)*0
    rw [mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    rw [tag_entry, if_neg (fun h => hab (h.1.symm.trans h.2))]

/-- Fiber size times H(Y|Z) in nats, where the cq state is formed on the
original word-conditioned quantum register. Empty fibers contribute zero. -/
def rowConditional (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) : ℝ :=
  s.card * ((toState (average (tagged f ρ) s)).conditionalEntropy * Real.log 2)

omit [Nonempty Y] in
private theorem avg_weighted_entropy (f : X → Y) (ρ : X → DensityMatrix d)
    (s : Finset X) (hs : s.Nonempty) :
    (s.card:ℝ)*(∑ y, prob (fun _ => 1) s f y * (average ρ (cell s f y)).vonNeumann) =
      ∑ y, (cell s f y).card*(average ρ (cell s f y)).vonNeumann := by
  simp only [Finset.mul_sum,←mul_assoc,scale_prob s hs]

/-- The classical entropy of one answer less the corresponding gain of
Holevo information is its conditional entropy given Z. -/
theorem rowConditional_eq (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :
    rowConditional f ρ s = s.card * shannon (prob (fun _ => 1) s f) -
      (fiberInformation ρ s - ∑ y, fiberInformation ρ (cell s f y)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [rowConditional,fiberInformation,cell]
  rw [rowConditional,cq_ensemble f ρ s hs,QIT.State.conditionalEntropy_eq,
    QIT.Ensemble.cqState_marginalB_eq_averageState,avg_ensemble,QIT.cqState_vonNeumann]
  change (s.card:ℝ)*(((-(∑ y, QIT.xlog2 (prob (fun _ => 1) s f y))) +
      (∑ y, prob (fun _ => 1) s f y*(toState (average ρ (cell s f y))).vonNeumann) -
      (toState (average ρ s)).vonNeumann)*Real.log 2) = _
  rw [sub_mul,add_mul,FlagEntropy.shannon_bits_to_nats,Finset.sum_mul,toState_entropy]
  simp only [mul_assoc,toState_entropy, fiberInformation,Finset.sum_sub_distrib,cell_sum]
  linarith only [avg_weighted_entropy f ρ s hs]

/-- Quantum strong subadditivity: revealing a previous classical answer can
only decrease the mean conditional entropy of the next answer. -/
theorem conditional_split (f g : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :
    (∑ u, rowConditional f ρ (cell s g u)) ≤ rowConditional f ρ s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [rowConditional,cell]
  have conc := QIT.State.conditionalEntropy_concave (ensemble (tagged f ρ) s hs g)
  rw [avg_ensemble] at conc
  let c (z : Finset X) := (toState (average (tagged f ρ) z)).conditionalEntropy
  change (∑ y, prob (fun _ => 1) s g y*c (cell s g y)) ≤ c s at conc
  have scale := mul_le_mul_of_nonneg_left conc (Nat.cast_nonneg (α:=ℝ) s.card)
  simp only [Finset.mul_sum,←mul_assoc,scale_prob s hs] at scale
  have z := mul_le_mul_of_nonneg_right scale (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  simpa only [Finset.sum_mul,mul_assoc,rowConditional,c] using z

end Nonadditivity.SMUniformRows
