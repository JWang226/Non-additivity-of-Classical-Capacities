import CapacityGap.MaskChains
import CapacityGap.ExteriorTwirl
import CapacityGap.MaskIntersection
import Nonadditivity.EntropyMixtures

/-! One retained coordinate changes the physical deficit by between zero
and log p nats, since forgetting it averages just p conjugate states. -/
noncomputable section
namespace Nonadditivity.MaskLipschitz
open Channels Entropy
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

omit [Nonempty d] in
theorem uniform_cost {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (U : G → unitary (Matrix d d ℂ)) (ρ : DensityMatrix d) :
    let b := (KrausChannel.uniformUnitary U).output ρ
    ρ.vonNeumann ≤ b.vonNeumann ∧ b.vonNeumann ≤ ρ.vonNeumann + Real.log (Fintype.card G) := by
  let w (_ : G) : ℝ := 1/(Fintype.card G:ℝ)
  have pos (x) : 0 ≤ w x := by dsimp [w]; positivity
  have hs : ∑ x, w x=1 := by simp [w,Fintype.card_ne_zero]
  let a (i : G) := ρ.unitaryConjugate (U i)
  have eq : (KrausChannel.uniformUnitary U).output ρ = DensityMatrix.mixture w pos hs a := by
    apply DensityMatrix.ext
    change (KrausChannel.randomUnitary _ _ _ U).map ρ.matrix=_
    rw [KrausChannel.randomUnitary_map]
    simp only [DensityMatrix.mixture_matrix,a,DensityMatrix.unitaryConjugate,Matrix.star_eq_conjTranspose,w]
  have same : ∑ x, w x*(a x).vonNeumann = ρ.vonNeumann := by
    simp only [a,DensityMatrix.unitaryConjugate_entropy,← Finset.sum_mul,hs,one_mul]
  have lo := EntropyMixtures.densityMatrix_mixture_entropy_concave w pos hs a
  have hi := EntropyMixtures.densityMatrix_mixture_entropy_upper w pos hs a
  dsimp only
  rw [eq, same] at *
  exact ⟨lo,by linarith only [hi,shannon_le_log_card w pos hs]⟩

theorem adjacent {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v) (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    let s := fun (v : Bool) => ((MaskAction.conditionalChannel (Function.update b i v) U).output ρ).vonNeumann
    0 ≤ s false - s true ∧ s false - s true ≤ Real.log p := by
  let a (j : Fin m) := decide (j ≠ i)
  let s (v : Bool) := (MaskAction.conditionalChannel (Function.update b i v) U).output ρ
  let u (t : ZMod p) := U (Pi.single i t)
  let split := (Equiv.funSplitAt i (ZMod p)).trans (Equiv.prodComm _ _)
  have pi (y : Fin m → ZMod p) : MaskAction.erase a y = Pi.single i (split y).2 := by
    funext j
    by_cases h : j=i
    · subst j; simp [MaskAction.erase,a,split,Equiv.funSplitAt,Equiv.piSplitAt]
    · simp [MaskAction.erase,a,h]
  have same : (fun y => U (MaskAction.erase a y)) = fun y => u (split y).2 :=
    funext fun y => congrArg U (pi y)
  have comp : (fun j => a j && Function.update b i true j) = Function.update b i false := by
    funext j; by_cases hj : j=i
    · subst j; simp [a]
    · simp [a,hj,Function.update_of_ne]
  have eq := MaskIntersection.compose U W hcard horth hconj a (Function.update b i true) ρ
  rw [comp] at eq
  have matrixEq := congrArg DensityMatrix.matrix eq
  change (KrausChannel.uniformUnitary _).map (s true).matrix = (s false).matrix at matrixEq
  rw [same,ExteriorTwirl.uniform_pullback] at matrixEq
  have eq' : (KrausChannel.uniformUnitary u).output (s true) = s false := DensityMatrix.ext matrixEq
  have bound := uniform_cost u (s true)
  dsimp only at bound
  rw [eq',ZMod.card] at bound
  change 0 ≤ (s false).vonNeumann - (s true).vonNeumann ∧ _
  constructor <;> linarith only [bound.1,bound.2]

theorem nested {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v) (ρ : DensityMatrix d)
    (s t : Finset (Fin m)) (hst : s ⊆ t) :
    let S := fun a : Finset (Fin m) => ((MaskAction.conditionalChannel (fun i => decide (i∈a)) U).output ρ).vonNeumann
    0 ≤ S s-S t ∧ S s-S t ≤ ((t.card-s.card : ℕ):ℝ)*Real.log p := by
  let S := fun a : Finset (Fin m) => ((MaskAction.conditionalChannel (fun i => decide (i∈a)) U).output ρ).vonNeumann
  have step (a : Finset (Fin m)) (i : Fin m) (hi : i∉a) :
      0 ≤ -S (insert i a)-(-S a) ∧ -S (insert i a)-(-S a) ≤ Real.log p := by
    let b (j : Fin m) := decide (j∈a)
    have on : Function.update b i true = fun j => decide (j∈insert i a) := by
      funext j; by_cases eq : j=i
      · subst j; simp
      · simp [b,eq,Function.update_of_ne]
    have off : Function.update b i false = b := by
      have h : b i=false := by simp [b,hi]
      rw [← h,Function.update_eq_self]
    have h := adjacent U W hcard horth hconj b i ρ
    dsimp only at h
    rw [on,off] at h
    change 0 ≤ S a-S (insert i a) ∧ _ ≤ _ at h
    constructor <;> linarith only [h.1,h.2]
  have h := MaskChains.nested_cost (fun a => -S a) (Real.log p) step s t hst
  change 0 ≤ S s-S t ∧ S s-S t ≤ _
  constructor <;> linarith only [h.1,h.2]

end Nonadditivity.MaskLipschitz
