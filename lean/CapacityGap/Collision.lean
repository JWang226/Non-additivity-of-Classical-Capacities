import CapacityGap.MaskAction
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Nonadditivity.AdjointPurity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The common classical law for conditional collision scores

For positive `X`, the pointwise weights are Hilbert–Schmidt overlaps with
unitary translates of `X`. The same weights work for every coordinate
subgroup, including subgroups related by successive mask enlargements. -/

noncomputable section
namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

def translate {G : Type*} (U : G → unitary (Matrix d d ℂ)) (y : G) (X : Matrix d d ℂ) :=
  (U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ

private theorem translate_trace {G : Type*} (U : G → unitary (Matrix d d ℂ))
    (y : G) (X : Matrix d d ℂ) : (translate U y X).trace = X.trace := by
  unfold translate
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul]

private theorem translate_mul {G : Type*} (U : G → unitary (Matrix d d ℂ))
    (y : G) (X Y : Matrix d d ℂ) : translate U y (X*Y) = translate U y X * translate U y Y := by
  let M : Matrix d d ℂ := U y
  have h : Mᴴ * M = 1 := Unitary.coe_star_mul_self (U y)
  change M * (X*Y) * Mᴴ = (M * X * Mᴴ) * (M * Y * Mᴴ)
  calc
    _ = M * X * (Mᴴ * M) * Y * Mᴴ := by rw [h, Matrix.mul_one, Matrix.mul_assoc M X Y]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Scalar phases cancel in conjugation by a projective representation. -/
theorem translate_add {G : Type*} [Add G] (U : G → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (y z : G) (X : Matrix d d ℂ) : translate U y (translate U z X) = translate U (y+z) X := by
  obtain ⟨c,hc,hm⟩ := hmul y z
  have eq : translate U y (translate U z X) =
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ)) * X *
      ((U y : Matrix d d ℂ)*(U z : Matrix d d ℂ))ᴴ := by
    simp only [translate, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [eq,hm]
  simp [translate, Matrix.conjTranspose_smul, smul_smul, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj, hc]

/-- In a finite projective group twirl, its squared Hilbert–Schmidt trace is
the average overlap of the original matrix with its translates. -/
theorem twirl_square {G : Type*} [AddCommGroup G] [Fintype G]
    (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (X : Matrix d d ℂ) :
    let Y := (KrausChannel.uniformUnitary U).map X
    (Y*Y).trace = ((Fintype.card G : ℂ)⁻¹) * ∑ y, (X * translate U y X).trace := by
  classical
  let D : ℂ := Fintype.card G
  have hD : D ≠ 0 := by dsimp [D]; exact_mod_cast Fintype.card_ne_zero (α := G)
  have pair (y z : G) : (translate U y X * translate U z X).trace =
      (X * translate U (z-y) X).trace := by
    rw [← translate_trace U y (X * translate U (z-y) X), translate_mul, hact, add_sub_cancel]
  have row (y : G) : ∑ z, (X * translate U (y-z) X).trace =
      ∑ z, (X * translate U z X).trace :=
    (Equiv.subLeft y).sum_comp (fun z => (X * translate U z X).trace)
  have map_eq : (KrausChannel.uniformUnitary U).map X = D⁻¹ • ∑ y, translate U y X := by
    simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, translate, D, Finset.smul_sum]
  dsimp only
  rw [map_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, pair, row, Finset.sum_const, nsmul_eq_mul]
  change D⁻¹ * (D * (D⁻¹ * _)) = D⁻¹ * _
  field_simp

variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

/-- Counting the equal-size fibers of coordinate erasure. -/
theorem erase_sum (A : Finset (Fin m)) (f : V → ℝ) :
    (∑ y, f (MaskAction.erase (fun i => decide (i ∈ A)) y)) =
      (p:ℝ)^A.card * ∑ y, if ∀ i ∈ A, y i = 0 then f y else 0 := by
  classical
  let E := Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => ZMod p)
  let B := {i : Fin m // i ∉ A}
  let r := fun (a : A → ZMod p) (b : B → ZMod p) => E.symm (a,b)
  have er (a : A → ZMod p) (b : B → ZMod p) :
      MaskAction.erase (fun i => decide (i ∈ A)) (r a b) = r 0 b := by
    ext i
    by_cases hi : i ∈ A <;> simp [MaskAction.erase, E, r, Equiv.piEquivPiSubtypeProd, hi]
  have zero (a : A → ZMod p) (b : B → ZMod p) :
      (∀ i ∈ A, r a b i = 0) ↔ a = 0 := by
    constructor
    · intro h
      ext ⟨i,hi⟩
      simpa [r,E,Equiv.piEquivPiSubtypeProd,hi] using h i hi
    · rintro rfl i hi
      simp [r,E,Equiv.piEquivPiSubtypeProd,hi]
  rw [← E.symm.sum_comp (fun y => f (MaskAction.erase (fun i => decide (i ∈ A)) y)),
      ← E.symm.sum_comp (fun y => if ∀ i ∈ A, y i = 0 then f y else 0),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ a : A → ZMod p, ∑ b : B → ZMod p,
      f (MaskAction.erase (fun i => decide (i ∈ A)) (r a b))) =
    (p:ℝ)^A.card * ∑ a : A → ZMod p, ∑ b : B → ZMod p,
      if ∀ i ∈ A, r a b i = 0 then f (r a b) else 0
  simp_rw [er, zero, Finset.sum_ite_irrel]
  simp

private theorem twirl_square_re {G : Type*} [Fintype G] [AddCommGroup G] (u : G → unitary (Matrix d d ℂ))
      (X : Matrix d d ℂ)
      (ha : ∀ y z X, translate u y (translate u z X) = translate u (y+z) X) :
      let b := (KrausChannel.uniformUnitary u).map X
      (b*b).trace.re = ∑ y, (Fintype.card G : ℝ)⁻¹ * (X * translate u y X).trace.re := by
    have hc := congrArg Complex.re (twirl_square u ha X)
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.re_sum, ← Finset.mul_sum] using hc

/-- Finite nonnegative measure giving all masked square traces of one positive input. -/
theorem unnormalizedCollisionLaw (U : V → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (X : Matrix d d ℂ) (hX : X.PosSemidef) :
    ∃ μ : V → ℝ, (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y) = (let b := (KrausChannel.uniformUnitary U).map X; (b*b).trace.re) ∧
      ∀ A : Finset (Fin m),
        let b := (MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U).map X
        (b*b).trace.re = (p:ℝ)^A.card * ∑ y, if ∀ i ∈ A, y i = 0 then μ y else 0 := by
  classical
  let μ (y : V) : ℝ := (Fintype.card V : ℝ)⁻¹ * (X * translate U y X).trace.re
  have hμ (y : V) : 0 ≤ μ y := by
    dsimp only [μ]
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hUy : (translate U y X).PosSemidef :=
      hX.mul_mul_conjTranspose_same (U y : Matrix d d ℂ)
    have ht := AdjointPurity.trace_mul_nonneg (A := X) (B := translate U y X) hX hUy
    exact (Complex.nonneg_iff.mp ht).1
  have H := twirl_square_re U X (translate_add U hmul)
  refine ⟨μ,hμ,H.symm,?_⟩
  intro A
  let b := fun i => decide (i ∈ A)
  let U' := fun y => U (MaskAction.erase b y)
  have hadd (y z : V) : MaskAction.erase b (y+z) = MaskAction.erase b y + MaskAction.erase b z := by
    ext i
    cases hb : b i <;> simp [MaskAction.erase,hb]
  have ha (y z : V) (M : Matrix d d ℂ) : translate U' y (translate U' z M) = translate U' (y+z) M := by
    exact (translate_add U hmul _ _ _).trans (congrArg (fun x => translate U x M) (hadd y z).symm)
  exact (twirl_square_re U' X ha).trans (erase_sum A μ)

/-- One distribution on exterior displacement words realizes all of the
conditional collision scores of a normalized positive spectral bin. -/
theorem commonCollisionLaw (U : V → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (X : Matrix d d ℂ) (hX : X.PosSemidef)
    (hbase : let b := (KrausChannel.uniformUnitary U).map X; (b*b).trace.re = 1) :
    ∃ μ : V → ℝ, (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y) = 1 ∧
      ∀ A : Finset (Fin m),
        let b := (MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U).map X
        (b*b).trace.re = (p:ℝ)^A.card * ∑ y, if ∀ i ∈ A, y i = 0 then μ y else 0 := by
  obtain ⟨μ,hμ,hbase',hA⟩ := unnormalizedCollisionLaw U hmul X hX
  exact ⟨μ,hμ,hbase'.trans hbase,hA⟩

end Nonadditivity.Collision

namespace Nonadditivity.Collision

/-- The quadratic log bound used for a Bernoulli perturbation, also at its negative endpoint. -/
theorem log_quadratic {x : ℝ} (hx : -(1:ℝ)/2 ≤ x) : x-x^2 ≤ Real.log (1+x) := by
  let f (x : ℝ) := Real.log (1+x) - x + x^2
  have hf (y : ℝ) (hy : -1 < y) :
      HasDerivAt f (y*(1+2*y)/(1+y)) y := by
    have h := ((((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y)).log
      (by change (1:ℝ) + y ≠ 0; linarith)).sub (hasDerivAt_id y)).add ((hasDerivAt_id y).pow 2)
    convert h using 1
    dsimp
    field_simp [show 1+y ≠ 0 by linarith]
    ring
  have nonnegative : f 0 ≤ f x := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f h
        (fun z hz => (hf z (by linarith [hz.1])).continuousAt.continuousWithinAt)
        (fun z hz => (hf z (by linarith [hz.1])).differentiableAt.differentiableWithinAt)
      rw [(hf y (by linarith [hy.1])).deriv] at he
      have hder : y*(1+2*y)/(1+y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hy.2.le (by linarith [hy.1])) (by linarith [hy.1])
      rw [he] at hder
      simpa using (div_le_iff₀ (by linarith : 0 < 0-x)).1 hder
    · exact le_rfl
    · obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f h
        (fun z hz => (hf z (by linarith [hz.1])).continuousAt.continuousWithinAt)
        (fun z hz => (hf z (by linarith [hz.1])).differentiableAt.differentiableWithinAt)
      rw [(hf y (by linarith [hy.1])).deriv] at he
      have hder : 0 ≤ y*(1+2*y)/(1+y) := by have := hy.1; positivity
      rw [he] at hder
      simpa using (le_div_iff₀ (by linarith : 0 < x-0)).1 hder
  simpa [f] using (show x-x^2 ≤ Real.log (1+x) by
    have zero : f 0 = 0 := by simp [f]
    rw [zero] at nonnegative
    dsimp [f] at nonnegative
    linarith)

variable {m : ℕ} {Y : Type*} [Fintype Y]

/-- Exchanging the mask and word averages gives a product conditional on the
word. The word coordinates may be arbitrarily correlated. -/
theorem sprinkle_product (s h : ℝ) (μ : Y → ℝ) (zeroAt : Y → Fin m → Bool) :
    (∑ b : Fin m → Bool, Tilt.maskMass s b *
      ∑ y, μ y * ∏ i, (if b i then (if zeroAt y i then h else 0) else 1)) =
    ∑ y, μ y * ∏ i, (1+s*((if zeroAt y i then h else 0)-1)) := by
  classical
  simp_rw [Finset.mul_sum, mul_left_comm (Tilt.maskMass s _) (μ _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum]
  congr 1
  unfold Tilt.maskMass
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin m) (b : Bool) => (if b then s else 1-s) * (if b then (if zeroAt y i then h else 0) else 1))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases hzi : zeroAt y i <;> simp <;> ring

/-- Quantitative lower bound on the tilted conditional collision moment
from all singleton scores of the same probability distribution. -/
theorem sprinkle_lower (s h : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hh : 0 ≤ h)
    (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y) (hmass : ∑ y, μ y = 1) (zeroAt : Y → Fin m → Bool) :
    s*(1-(h-2)*s) *
        (∑ i, ((∑ y, μ y * (if zeroAt y i then h else 0)) - 1))
      - (h-1)*s^2*(m:ℝ) ≤
    Real.log (∑ b : Fin m → Bool, Tilt.maskMass s b *
      ∑ y, μ y * ∏ i, (if b i then (if zeroAt y i then h else 0) else 1)) := by
  classical
  let X (y : Y) (i : Fin m) : ℝ := (if zeroAt y i then h else 0)-1
  let a := s*(1-(h-2)*s)
  let c := (h-1)*s^2
  have hsx (y : Y) (i : Fin m) : -(1:ℝ)/2 ≤ s*X y i := by
    dsimp [X]
    split <;> nlinarith [mul_nonneg hs hh]
  have pos (y : Y) (i : Fin m) : 0 < 1+s*X y i := by linarith only [hsx y i]
  have localBound (y : Y) (i : Fin m) : a*X y i - c ≤ Real.log (1+s*X y i) := by
    refine le_trans (le_of_eq ?_) (log_quadratic (hsx y i))
    dsimp [X, a, c]
    split <;> ring
  have prodBound (y : Y) : (∑ i, (a*X y i - c)) ≤ Real.log (∏ i, (1+s*X y i)) := by
    rw [Real.log_prod (fun i _ => (pos y i).ne')]
    exact Finset.sum_le_sum (fun i _ => localBound y i)
  have jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := Finset.univ) (w := μ) (p := fun y => ∏ i, (1+s*X y i))
      (fun y _ => hμ y) hmass (fun y _ => Finset.prod_pos (fun i _ => pos y i))
  simp only [smul_eq_mul] at jensen
  rw [sprinkle_product]
  refine le_trans ?_ jensen
  have inner (i : Fin m) : ∑ y, μ y * X y i = (∑ y, μ y * (if zeroAt y i then h else 0)) -1 := by
    simp [X, mul_sub, Finset.sum_sub_distrib, hmass]
  have heq : (∑ y, μ y * (∑ i, (a*X y i - c))) =
      a*(∑ i, ((∑ y, μ y * (if zeroAt y i then h else 0))-1)) - c*(m:ℝ) := by
    simp_rw [Finset.mul_sum, mul_sub, mul_left_comm (μ _) a, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, inner, ← Finset.sum_mul, hmass, one_mul]
    simp [Finset.sum_sub_distrib, mul_comm c, mul_sub]
  rw [← heq]
  exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (prodBound y) (hμ y))

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder

section MatrixSprinkling
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
open Channels

/-- The collision score of a single whitened matrix in the conditional channel. -/
def maskScore (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ)
    (A : Finset (Fin m)) : ℝ :=
  let Y := (MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U).map X
  (Y*Y).trace.re

/-- The first-order lower estimate in the spectral-bin argument. All singleton
increments and the perturbed purity are calculated from one matrix X and one
fixed finite family U. -/
theorem conditional_sprinkling (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (X : Matrix d d ℂ) (hX : X.PosSemidef)
    (hbase : let b := (KrausChannel.uniformUnitary U).map X; (b*b).trace.re = 1)
    {s K : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hK : 0 < K) :
    let h := (p:ℝ)/K
    let F := maskScore U X
    s*(1-(h-2)*s)*(∑ i, (F {i}/K - 1)) - (h-1)*s^2*(m:ℝ) ≤
      Real.log (∑ b : Fin m → Bool,
        let A := Finset.univ.filter (fun i => b i = true)
        Tilt.maskMass s b * (K⁻¹ ^ A.card * F A)) := by
  classical
  let h : ℝ := (p:ℝ)/K
  let F := maskScore U X
  let S (b : Fin m → Bool) := Finset.univ.filter (fun i => b i = true)
  obtain ⟨μ,hμ,hm,hlaw⟩ := commonCollisionLaw U hmul X hX hbase
  have law (A : Finset (Fin m)) : F A = (p:ℝ)^A.card * ∑ y, if ∀ i ∈ A, y i = 0 then μ y else 0 :=
    hlaw A
  let zeroAt (y : Fin m → ZMod p) (i : Fin m) := decide (y i = 0)
  have singleton (i : Fin m) : (∑ y, μ y * (if zeroAt y i then h else 0)) = F {i}/K := by
    rw [law]
    simp [zeroAt, h, div_eq_mul_inv, Finset.mul_sum, mul_ite, mul_comm, mul_left_comm]
  have maskProduct (y : Fin m → ZMod p) (b : Fin m → Bool) :
      (∏ i, (if b i then (if zeroAt y i then h else 0) else 1)) =
        (if ∀ i ∈ S b, y i = 0 then h^(S b).card else 0) := by
    by_cases ok : ∀ i ∈ S b, y i = 0
    · rw [if_pos ok]
      have factor (i : Fin m) : (if b i then (if zeroAt y i then h else 0) else 1) =
          (if i ∈ S b then h else 1) := by
        cases hb : b i
        · simp [S, hb]
        · have hi : i ∈ S b := by simp [S,hb]
          simp [hi,zeroAt,ok i hi]
      simp_rw [factor]
      simp
    · rw [if_neg ok]
      push Not at ok
      obtain ⟨i,hi,hv⟩ := ok
      have hb : b i = true := (Finset.mem_filter.mp hi).2
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zeroAt,hv,hb])
  have at_mask (b : Fin m → Bool) :
      (∑ y, μ y * ∏ i, (if b i then (if zeroAt y i then h else 0) else 1)) = K⁻¹^(S b).card * F (S b) := by
    simp_rw [maskProduct]
    rw [law]
    have fac : K⁻¹ ^ (S b).card * (p:ℝ)^(S b).card = h^(S b).card := by
      rw [← mul_pow, ← div_eq_inv_mul]
    rw [← mul_assoc, fac, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split <;> simp [mul_comm]
  have hspr := sprinkle_lower s h hs hs' (div_nonneg (Nat.cast_nonneg _) hK.le) μ hμ hm zeroAt
  simp_rw [singleton, at_mask] at hspr
  exact hspr
end MatrixSprinkling

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem row_square_le {d : Type*} [Fintype d] [DecidableEq d] (Z : Matrix d d ℂ) (i : d) :
    ∑ j, Complex.normSq (Z i j) ≤ ‖Z‖ ^ 2 := by
  letI : CStarAlgebra (Matrix d d ℂ) := { }
  let M := Z * Zᴴ
  have pos : M.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Z
  have leq : M ≤ algebraMap ℝ (Matrix d d ℂ) ‖M‖ := pos.isHermitian.isSelfAdjoint.le_algebraMap_norm_self
  have diag := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp leq).diag_nonneg (i := i))).1
  have ds : (M i i).re = ∑ j, Complex.normSq (Z i j) := by
    simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj, Complex.re_sum]
  have h : ∑ j, Complex.normSq (Z i j) ≤ ‖M‖ := by
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Complex.sub_re, ds] using diag
  apply h.trans
  have hnorm := norm_mul_le Z (star Z)
  change ‖Z * star Z‖ ≤ ‖Z‖^2
  simpa only [norm_star, pow_two] using hnorm

private theorem eigen_weight_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt x * Real.sqrt y * (1 + |Real.log x - Real.log y|) ≤ 3*(x+y) := by
  have one (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      Real.sqrt x * Real.sqrt y * (1+(Real.log x - Real.log y)) ≤ 3*x := by
    have hlog := Real.log_le_sub_one_of_pos
      (div_pos (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy))
    rw [Real.log_div (Real.sqrt_pos.2 hx).ne' (Real.sqrt_pos.2 hy).ne', Real.log_sqrt hx.le,
      Real.log_sqrt hy.le] at hlog
    have aux := mul_le_mul_of_nonneg_left hlog (mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))
    have cancel : Real.sqrt x * Real.sqrt y * (Real.sqrt x / Real.sqrt y) = x := by
      field_simp [(Real.sqrt_pos.2 hy).ne']
      nlinarith only [Real.sq_sqrt hx.le]
    simp only [mul_sub,cancel,mul_one] at aux
    nlinarith only [aux, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y), hx.le]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx h))]
    nlinarith only [one y x hy hx, hx.le]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h))]
    linarith only [one x y hx hy, hy.le]

/-- Dimension-free error when spectral pinching discards entries across
logarithmic bins. The separation probability of each pair is supplied. -/
private theorem bin_loss_nonnegative {d : Type*} [Fintype d] [DecidableEq d]
    (b : d → ℝ) (hpos : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = 1)
    (Z : Matrix d d ℂ) (hZ : Z.IsHermitian) {p q : ℝ} (hZp : ‖Z‖ ≤ p) (hq : 0 < q)
    (cut : d → d → ℝ)
    (hcut : ∀ i j, cut i j ≤ (1+|Real.log (b i)-Real.log (b j)|)/q) :
    (∑ i, ∑ j, cut i j * (Real.sqrt (b i) * Real.sqrt (b j) * Complex.normSq (Z i j))) ≤
      6*p^2/q := by
  have hpow : ‖Z‖^2 ≤ p^2 := pow_le_pow_left₀ (norm_nonneg _) hZp _
  have hr (i : d) : ∑ j, Complex.normSq (Z i j) ≤ p^2 := (row_square_le Z i).trans hpow
  have hc (j : d) : ∑ i, Complex.normSq (Z i j) ≤ p^2 := by
    have hs (i : d) : Complex.normSq (Z i j) = Complex.normSq (Z j i) := by
      have hh := congrArg (fun M : Matrix d d ℂ => M i j) hZ.eq
      change star (Z j i) = Z i j at hh
      rw [← hh]
      exact Complex.normSq_conj _
    simpa only [hs] using hr j
  have col : ∑ i, ∑ j, b j * Complex.normSq (Z i j) ≤ p^2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, b j * p^2 := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hc j) (hpos j))
      _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]
  have row : ∑ i, ∑ j, b i * Complex.normSq (Z i j) ≤ p^2 := by
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, b j * p^2 := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hr j) (hpos j))
      _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]
  apply (le_div_iff₀ hq).2
  simp_rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i, ∑ j, 3*(b i * Complex.normSq (Z i j) + b j * Complex.normSq (Z i j)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hq).1 (hcut i j))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (b i)) (Real.sqrt_nonneg (b j))) (Complex.normSq_nonneg (Z i j)))
      have hW : Real.sqrt (b i)*Real.sqrt (b j)*(1+|Real.log (b i) - Real.log (b j)|) ≤ 3*(b i+b j) := by
        rcases (hpos i).eq_or_lt with hi | hi
        · simpa only [← hi,Real.sqrt_zero,zero_mul,zero_add] using mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (hpos j)
        rcases (hpos j).eq_or_lt with hj | hj
        · simpa only [← hj,Real.sqrt_zero,mul_zero,zero_mul,add_zero] using mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (hpos i)
        exact eigen_weight_bound hi hj
      have h2 := mul_le_mul_of_nonneg_right hW (Complex.normSq_nonneg (Z i j))
      linarith only [h1,h2]
    _ ≤ _ := by
      simp_rw [← Finset.mul_sum,Finset.sum_add_distrib]
      linarith only [row,col]


/-- Dimension-free error when spectral pinching discards entries across
logarithmic bins. The separation probability of each pair is supplied. -/
theorem bin_loss {d : Type*} [Fintype d] [DecidableEq d]
    (b : d → ℝ) (hpos : ∀ i, 0 < b i) (hsum : ∑ i, b i = 1)
    (Z : Matrix d d ℂ) (hZ : Z.IsHermitian) {p q : ℝ} (hZp : ‖Z‖ ≤ p) (hq : 0 < q)
    (cut : d → d → ℝ)
    (hcut : ∀ i j, cut i j ≤ (1+|Real.log (b i)-Real.log (b j)|)/q) :
    (∑ i, ∑ j, cut i j * (Real.sqrt (b i) * Real.sqrt (b j) * Complex.normSq (Z i j))) ≤
      6*p^2/q := by
  exact bin_loss_nonnegative b (fun i => (hpos i).le) hsum Z hZ hZp hq cut hcut

/-- Randomly shifting a partition of the integer line into bins of width q:
the sum of the shifted bin indices telescopes. -/
private theorem sum_shifted_quotient (q : ℕ) (hq : 0 < q) (j : ℕ) :
    (∑ t ∈ Finset.range q, (j+t)/q) = j := by
  induction j with
  | zero =>
    exact Finset.sum_eq_zero (fun t ht => by simp [Nat.div_eq_of_lt (Finset.mem_range.mp ht)])
  | succ j ih =>
    have he := (Finset.sum_range_succ' (fun t => (j+t)/q) q).symm.trans
      (Finset.sum_range_succ (fun t => (j+t)/q) q)
    simp only [add_zero, Nat.add_div_right j hq, ih] at he
    simp_rw [Nat.succ_add j, ← Nat.add_succ j]
    simp only [Nat.succ_eq_add_one]
    omega

/-- The average fraction of cuts between fine bins j and k is no greater
than their distance divided by the coarse bin width. -/
theorem count_cuts {j k q : ℕ} (hq : 0 < q) (hjk : j ≤ k) :
    (∑ t ∈ Finset.range q, if (j+t)/q = (k+t)/q then 0 else 1) ≤ k-j := by
  have h := Finset.sum_le_sum (s := Finset.range q) (fun t _ =>
    show (if (j+t)/q = (k+t)/q then 0 else 1) + (j+t)/q ≤ (k+t)/q by
      have hh : (j+t)/q ≤ (k+t)/q := Nat.div_le_div_right (by omega)
      split <;> omega)
  rw [Finset.sum_add_distrib, sum_shifted_quotient q hq j, sum_shifted_quotient q hq k] at h
  omega

/-- Dimension-free bound on the off-bin Hilbert–Schmidt square, averaged over
the q choices of bin offset. The indices are the actual unit log bins of b. -/
theorem averaged_off_bin_nonnegative {d : Type*} [Fintype d] [DecidableEq d]
    (b : d → ℝ) (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = 1)
    (Z : Matrix d d ℂ) (hZ : Z.IsHermitian) {p : ℝ} (hZp : ‖Z‖ ≤ p)
    (q : ℕ) (hq : 0 < q) :
    let bin := fun i => ⌊-Real.log (b i)⌋₊
    (∑ i, ∑ j,
      ((∑ t ∈ Finset.range q, if (bin i+t)/q = (bin j+t)/q then (0:ℝ) else 1)/(q:ℝ)) *
          (Real.sqrt (b i)*Real.sqrt (b j)*Complex.normSq (Z i j))) ≤ 6*p^2/q := by
  let bin := fun i => ⌊-Real.log (b i)⌋₊
  let cut (i j : d) : ℝ := (∑ t ∈ Finset.range q, if (bin i+t)/q = (bin j+t)/q then 0 else 1)/(q:ℝ)
  change _ ≤ _
  apply bin_loss_nonnegative b hb hsum Z hZ hZp (by exact_mod_cast hq) cut
  have b1 (i : d) : b i ≤ 1 := hsum ▸ Finset.single_le_sum (f := b) (fun j _ => (hb j)) (Finset.mem_univ i)
  have absbound (i j : d) (hij : bin i ≤ bin j) : cut i j ≤ (1+|Real.log (b i)-Real.log (b j)|)/(q:ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hn := count_cuts (q := q) hq hij
    have hz : (0:ℝ) ≤ -Real.log (b j) := neg_nonneg.mpr (Real.log_nonpos (hb j) (b1 j))
    have hfloat : ((∑ t ∈ Finset.range q, if (bin i+t)/q = (bin j+t)/q then (0:ℝ) else 1)) ≤
        (bin j : ℝ) - (bin i : ℝ) := by
      rw [← Nat.cast_sub hij]
      exact_mod_cast hn
    have hlow := Nat.lt_floor_add_one (-Real.log (b i))
    have hhigh := Nat.floor_le hz
    change (bin j:ℝ) ≤ -Real.log (b j) at hhigh
    change -Real.log (b i) < (bin i:ℝ) + 1 at hlow
    exact hfloat.trans (by linarith only [hhigh,hlow,le_abs_self (Real.log (b i)-Real.log (b j))])
  intro i j
  rcases le_total (bin i) (bin j) with h | h
  · exact absbound i j h
  · simpa only [cut, eq_comm, abs_sub_comm (Real.log (b j)) (Real.log (b i))] using absbound j i h


/-- Dimension-free bound on the off-bin Hilbert–Schmidt square, averaged over
the q choices of bin offset. The indices are the actual unit log bins of b. -/
theorem averaged_off_bin {d : Type*} [Fintype d] [DecidableEq d]
    (b : d → ℝ) (hb : ∀ i, 0 < b i) (hsum : ∑ i, b i = 1)
    (Z : Matrix d d ℂ) (hZ : Z.IsHermitian) {p : ℝ} (hZp : ‖Z‖ ≤ p)
    (q : ℕ) (hq : 0 < q) :
    let bin := fun i => ⌊-Real.log (b i)⌋₊
    (∑ i, ∑ j,
      ((∑ t ∈ Finset.range q, if (bin i+t)/q = (bin j+t)/q then (0:ℝ) else 1)/(q:ℝ)) *
          (Real.sqrt (b i)*Real.sqrt (b j)*Complex.normSq (Z i j))) ≤ 6*p^2/q := by
  exact averaged_off_bin_nonnegative b (fun i => (hb i).le) hsum Z hZ hZp q hq

end Nonadditivity.Collision

namespace Nonadditivity.Collision

/-- Two eigenvalues in a common bin of width q differ by at most a factor exp q. -/
theorem same_bin_bound {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b)
    {q t : ℕ} (hq : 0 < q)
    (hab : (⌊-Real.log a⌋₊ + t)/q = (⌊-Real.log b⌋₊ + t)/q) :
    a ≤ Real.exp q * b := by
  let A := ⌊-Real.log a⌋₊
  let B := ⌊-Real.log b⌋₊
  have hA : (A:ℝ) ≤ -Real.log a := Nat.floor_le (neg_nonneg.mpr (Real.log_nonpos ha.le ha1))
  have hB : -Real.log b < (B:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : B+1 ≤ A+q := by
    change (A+t)/q = (B+t)/q at hab
    have h1 := Nat.mod_add_div (A+t) q
    have h2 := Nat.mod_add_div (B+t) q
    rw [← hab] at h2
    have h3 := Nat.mod_lt (B+t) hq
    omega
  have hr : (B:ℝ)+1 ≤ (A:ℝ)+q := by exact_mod_cast hn
  rw [← Real.exp_log ha, ← Real.exp_log hb, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

variable {d : Type*} [Fintype d]

def binMean (b : d → ℝ) (key : d → ℕ) (i : d) : ℝ :=
  let B := Finset.univ.filter (fun j => key j = key i)
  (∑ j ∈ B, b j)/B.card

/-- Inside a bin, its mean and each eigenvalue differ by the same ratio bound. -/
theorem bin_mean_bounds (b : d → ℝ) (key : d → ℕ) {c : ℝ}
    (h : ∀ i j, key i = key j → b i ≤ c * b j) (i : d) :
    binMean b key i ≤ c * b i ∧ b i ≤ c * binMean b key i := by
  classical
  let B := Finset.univ.filter (fun j => key j = key i)
  have hi : i ∈ B := by simp [B]
  have hB : 0 < (B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
  change (∑ j ∈ B, b j)/B.card ≤ _ ∧ _ ≤ c * ((∑ j ∈ B,b j)/B.card)
  constructor
  · apply (div_le_iff₀ hB).2
    simpa [mul_comm (B.card:ℝ)] using (Finset.sum_le_sum (s := B) (g := fun _ => c*b i)
      (fun j hj => h j i (Finset.mem_filter.mp hj).2))
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hB).2
    simpa [Finset.mul_sum, mul_comm (B.card:ℝ)] using (Finset.sum_le_sum (s := B)
      (f := fun _ => b i) (g := fun j => c*b j) (fun j hj => h i j (Finset.mem_filter.mp hj).2.symm))

/-- Replacing the diagonal density within each bin by its mean costs at most q
in entropy for normalized b. The q-wide log intervals supply the ratio hypothesis. -/
theorem bin_entropy_cost (b : d → ℝ) (key : d → ℕ) (hb : ∀ i, 0 < b i)
    (hsum : ∑ i, b i = 1) (D : ℝ) (hD : 0 < D) (q : ℝ)
    (h : ∀ i j, key i = key j → b i ≤ Real.exp q * b j) :
    (∑ i, b i * Real.log (D * b i)) ≤ (∑ i, b i * Real.log (D * binMean b key i)) + q := by
  have each (i : d) : Real.log (D*b i) ≤ Real.log (D*binMean b key i)+q := by
    have hbnd := (bin_mean_bounds b key h i).2
    have hmean : 0 < binMean b key i := pos_of_mul_pos_right ((hb i).trans_le hbnd) (Real.exp_pos q).le
    have hle := Real.log_le_log (mul_pos hD (hb i)) (mul_le_mul_of_nonneg_left hbnd hD.le)
    rwa [mul_left_comm D,Real.log_mul (Real.exp_pos q).ne' (mul_pos hD hmean).ne',Real.log_exp,add_comm q] at hle
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (each i) (hb i).le)
  simpa only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul] using hall

/-- Restricting the Hilbert–Schmidt square to the bins and rescaling by their
means costs at most exp q; this is the purity comparison preceding (11). -/
theorem bin_purity_cost (b : d → ℝ) (key : d → ℕ) (hb : ∀ i, 0 < b i)
    (Z : Matrix d d ℂ) (q : ℝ) (h : ∀ i j, key i = key j → b i ≤ Real.exp q * b j) :
    (∑ i, ∑ j, if key i = key j then
       (binMean b key i / (Real.sqrt (b i)*Real.sqrt (b j))) * Complex.normSq (Z i j) else 0) ≤
        Real.exp q * ∑ i, ∑ j, Complex.normSq (Z i j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  split
  next he =>
    apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
    apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.2 (hb i)) (Real.sqrt_pos.2 (hb j)))).2
    have I := (bin_mean_bounds b key h i).1
    have J := (bin_mean_bounds b key h j).1
    have hm : binMean b key i = binMean b key j := by simp [binMean,he]
    rcases le_total (b i) (b j) with hij | hji
    · apply I.trans (mul_le_mul_of_nonneg_left _ (Real.exp_pos q).le)
      calc
        b i = Real.sqrt (b i) * Real.sqrt (b i) := (Real.mul_self_sqrt (hb i).le).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hij) (Real.sqrt_nonneg (b i))
    · rw [hm]
      apply J.trans (mul_le_mul_of_nonneg_left _ (Real.exp_pos q).le)
      calc
        b j = Real.sqrt (b j) * Real.sqrt (b j) := (Real.mul_self_sqrt (hb j).le).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hji) (Real.sqrt_nonneg (b j))
  next => exact mul_nonneg (Real.exp_pos q).le (Complex.normSq_nonneg _)

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder
variable {d G : Type*} [Fintype d] [DecidableEq d] [Fintype G] [AddCommGroup G]

/-- Every member of a projective group fixes its twirl by conjugation. -/
theorem conjugate_average (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (X : Matrix d d ℂ) (y : G) :
    translate U y ((KrausChannel.uniformUnitary U).map X) =
      (KrausChannel.uniformUnitary U).map X := by
  classical
  let t : ℂ := ((Fintype.card G : ℝ)⁻¹:ℝ)
  have av : (KrausChannel.uniformUnitary U).map X = t • ∑ z, translate U z X := by
    simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, t, translate, Finset.smul_sum]
  rw [av]
  have eq : translate U y (t • ∑ z, translate U z X) = t • ∑ z, translate U y (translate U z X) := by
    simp only [translate,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  rw [eq]
  simp_rw [hact]
  exact congrArg (t • ·) (Equiv.sum_comp (Equiv.addLeft y) (fun z => translate U z X))

private theorem commuting_filter (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (X : Matrix d d ℂ) (b : d → ℝ)
    (hb : (KrausChannel.uniformUnitary U).map X = Matrix.diagonal (fun i => (b i : ℂ)))
    (f : ℝ → ℝ) (y : G) :
    (U y : Matrix d d ℂ) * Matrix.diagonal (fun i => (f (b i):ℂ)) =
        Matrix.diagonal (fun i => (f (b i):ℂ)) * (U y : Matrix d d ℂ) := by
  have fix := conjugate_average U hact X y
  rw [hb] at fix
  have comm := congrArg (fun M => M * (U y : Matrix d d ℂ)) fix
  have cancel : (U y : Matrix d d ℂ)ᴴ * (U y : Matrix d d ℂ) = 1 := Unitary.coe_star_mul_self _
  simp only [translate,Matrix.mul_assoc,cancel,Matrix.mul_one] at comm
  ext i j
  have ent := congrArg (fun M : Matrix d d ℂ => M i j) comm
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at ent ⊢
  by_cases hij : b i = b j
  · rw [hij,mul_comm]
  · have hneq : (b i : ℂ) ≠ b j := by exact_mod_cast hij
    have hz : (U y : Matrix d d ℂ) i j = 0 := by
      apply (mul_eq_zero.mp (show ((b i : ℂ)-b j) * (U y : Matrix d d ℂ) i j = 0 by
        rw [sub_mul,←ent,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr hneq)
    simp [hz]

/-- The twirl over any subgroup or list of translates is a bimodule map for
filters of the full-twirl output, in an eigenbasis of that output. -/
theorem bin_filter_map {I : Type*} [Fintype I] [Nonempty I]
    (U : G → unitary (Matrix d d ℂ))
    (hact : ∀ y z X, translate U y (translate U z X) = translate U (y+z) X)
    (ρ : Matrix d d ℂ) (b : d → ℝ)
    (hb : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (f : ℝ → ℝ) (a : I → G) (X : Matrix d d ℂ) :
    let B := Matrix.diagonal (fun i => (f (b i):ℂ))
    let T := KrausChannel.uniformUnitary (fun i => U (a i))
    T.map (B*X*B) = B*T.map X*B := by
  classical
  let B := Matrix.diagonal (fun i => (f (b i):ℂ))
  have hB : Bᴴ = B := by simp [B]
  have each (t : I) :
      translate U (a t) (B*X*B) = B*translate U (a t) X*B := by
    let V : Matrix d d ℂ := U (a t)
    have comm : V*B = B*V := commuting_filter U hact ρ b hb f (a t)
    have adj : B*Vᴴ = Vᴴ*B := by simpa [hB] using congrArg Matrix.conjTranspose comm
    change V*(B*X*B)*Vᴴ = B*(V*X*Vᴴ)*B
    calc
      _ = V*B*X*(B*Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [comm,adj]; simp only [Matrix.mul_assoc]
  dsimp only
  simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]
  exact Finset.sum_congr rfl (fun t _ => congrArg (_ • ·) (each t))

variable {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p
/-- A spectral bin of a positive input automatically satisfies the unit
normalization required by the common collision law. The weight uses the
positive eigenvalues of the full twirl in its diagonal basis. -/
theorem whitened_bin_normalized (U : V → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (b : d → ℝ) (hpos : ∀ i, 0 ≤ b i)
    (hb : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (B : Set ℝ) [DecidablePred (· ∈ B)] (hB : ∀ i, b i ∈ B → 0 < b i)
    (w : ℝ) (hw : w = ∑ i, if b i ∈ B then b i else 0) (hwpos : 0 < w) :
    let f := fun a => if a ∈ B then (Real.sqrt (Real.sqrt (w*a)))⁻¹ else 0
    let R := Matrix.diagonal (fun i => (f (b i) : ℂ))
    let X := R * ρ * R
    let Y := (KrausChannel.uniformUnitary U).map X
    (Y*Y).trace.re = 1 := by
  classical
  let f := fun a => if a ∈ B then (Real.sqrt (Real.sqrt (w*a)))⁻¹ else 0
  let R := Matrix.diagonal (fun i => (f (b i) : ℂ))
  have hT := bin_filter_map U (translate_add U hm) ρ b hb f id ρ
  change (KrausChannel.uniformUnitary U).map (R*ρ*R) = R * (KrausChannel.uniformUnitary U).map ρ * R at hT
  dsimp only
  change (((KrausChannel.uniformUnitary U).map (R*ρ*R)) * ((KrausChannel.uniformUnitary U).map (R*ρ*R))).trace.re = 1
  rw [hT,hb]
  simp only [R,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re]
  have each (i : d) : (f (b i) * b i * f (b i)) * (f (b i) * b i * f (b i)) =
      (if b i ∈ B then b i else 0)/w := by
    by_cases h : b i ∈ B
    · have hroot := Real.sqrt_pos.2 (Real.sqrt_pos.2 (mul_pos hwpos (hB i h)))
      have hs := Real.sq_sqrt (Real.sqrt_nonneg (w*b i))
      have ht := Real.sq_sqrt (mul_nonneg hwpos.le (hpos i))
      have hfour : (Real.sqrt (Real.sqrt (w*b i)))^4 = w*b i := by
        calc
          _ = ((Real.sqrt (Real.sqrt (w*b i)))^2)^2 := by ring
          _ = _ := by rw [hs, ht]
      simp only [f, if_pos h]
      field_simp [hroot.ne',hwpos.ne']
      nlinarith only [show b i * (Real.sqrt (Real.sqrt (w*b i)))^4 = b i * (w*b i) from congrArg (b i * ·) hfour]
    · simp [f,h]
  simp_rw [each]
  rw [← Finset.sum_div, ← hw,div_self hwpos.ne']

/-- The actual filtered input on a positive spectral bin of mass w. -/
def binInput (ρ : Matrix d d ℂ) (b : d → ℝ) (B : Set ℝ) [DecidablePred (· ∈ B)] (w : ℝ) :
    Matrix d d ℂ :=
  let f := fun a => if a ∈ B then (Real.sqrt (Real.sqrt (w*a)))⁻¹ else 0
  let R := Matrix.diagonal (fun i => (f (b i):ℂ))
  R*ρ*R

/-- The first-order bound for an actual normalized spectral bin, at every mask size.
The probability law and its square-trace normalization have been discharged. -/
theorem whitened_bin_sprinkling (U : V → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hpos : ∀ i, 0 ≤ b i)
    (hb : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (B : Set ℝ) [DecidablePred (· ∈ B)] (hB : ∀ i, b i ∈ B → 0 < b i)
    (w : ℝ) (hw : w = ∑ i, if b i ∈ B then b i else 0) (hwpos : 0 < w)
    {s K : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hK : 0 < K) :
    let h := (p:ℝ)/K
    let F := maskScore U (binInput ρ b B w)
    s*(1-(h-2)*s)*(∑ i, (F {i}/K - 1)) - (h-1)*s^2*(m:ℝ) ≤
      Real.log (∑ mask : Fin m → Bool,
        let A := Finset.univ.filter (fun i => mask i = true)
        Tilt.maskMass s mask * (K⁻¹ ^ A.card * F A)) := by
  apply conditional_sprinkling U hm (binInput ρ b B w) _ _ hs hs' hK
  · let f := fun a => if a ∈ B then (Real.sqrt (Real.sqrt (w*a)))⁻¹ else 0
    let R := Matrix.diagonal (fun i => (f (b i):ℂ))
    have hR : Rᴴ = R := by simp [R]
    exact (show (R*ρ*R).PosSemidef by simpa only [hR] using hρ.mul_mul_conjTranspose_same R)
  · exact whitened_bin_normalized U hm ρ b hpos hb B hB w hw hwpos

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Matrix domination gives an operator norm bound after inverse-square-root
whitening, including zero eigenvalues of the reference matrix. -/
theorem relative_operator_norm {d : Type*} [Fintype d] [DecidableEq d] (b : d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (γ : Matrix d d ℂ) (hγ : γ.PosSemidef) {p : ℝ} (hp : 0 ≤ p)
    (hdom : γ ≤ Matrix.diagonal (fun i => ((p*b i:ℝ) : ℂ))) :
    let R := Matrix.diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ))
    let Z := R*γ*R
    Z.IsHermitian ∧ ‖Z‖ ≤ p := by
  letI : CStarAlgebra (Matrix d d ℂ) := { }
  let R := Matrix.diagonal (fun i => (((Real.sqrt (b i))⁻¹:ℝ):ℂ))
  have hR : Rᴴ = R := by simp [R]
  have hZ : (R*γ*R).PosSemidef := by simpa only [hR] using hγ.mul_mul_conjTranspose_same R
  refine ⟨hZ.isHermitian,(CStarAlgebra.norm_le_iff_le_algebraMap _ hp hZ.nonneg).2 ?_⟩
  let B := Matrix.diagonal (fun i => (((p*b i):ℝ):ℂ))
  have hle : R*γ*R ≤ R*B*R := by
    apply Matrix.le_iff.mpr
    simpa only [B,hR,Matrix.mul_sub,Matrix.sub_mul] using (Matrix.le_iff.mp hdom).mul_mul_conjTranspose_same R
  apply hle.trans
  have unit : algebraMap ℝ (Matrix d d ℂ) p = Matrix.diagonal (fun _ => (p : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one,Matrix.diagonal,hij]
  apply Matrix.le_iff.mpr
  rw [unit]
  simp only [R,B,Matrix.diagonal_mul_diagonal,Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  simp only [Pi.zero_apply,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.zero_le_real]
  rcases (hb i).eq_or_lt with hi | hi
  · simpa [← hi] using hp
  · have he := Real.sq_sqrt (hb i)
    apply sub_nonneg.mpr
    apply le_of_eq
    field_simp [(Real.sqrt_pos.2 hi).ne']
    nlinarith only [congrArg (p * ·) he]


/-- Spectral pinching for a dominated conditional state. The right-hand side is
uniform in the density, its dimension, and the multiplicities of zero eigenvalues. -/
theorem spectral_pinching {d : Type*} [Fintype d] [DecidableEq d]
    (b : d → ℝ) (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = 1)
    (γ : Matrix d d ℂ) (hγ : γ.PosSemidef) {p : ℝ} (hp : 0 ≤ p)
    (hdom : γ ≤ Matrix.diagonal (fun i => ((p*b i:ℝ) : ℂ)))
    (q : ℕ) (hq : 0 < q) :
    let bin := fun i => ⌊-Real.log (b i)⌋₊
    (∑ i, ∑ j,
      ((∑ t ∈ Finset.range q, if (bin i+t)/q = (bin j+t)/q then (0:ℝ) else 1)/(q:ℝ)) *
        (Complex.normSq (γ i j) / (Real.sqrt (b i)*Real.sqrt (b j)))) ≤ 6*p^2/q := by
  let R := Matrix.diagonal (fun i => (((Real.sqrt (b i))⁻¹:ℝ):ℂ))
  let Z := R*γ*R
  have hZ := relative_operator_norm b hb γ hγ hp hdom
  have entry (i j : d) : Real.sqrt (b i)*Real.sqrt (b j)*Complex.normSq (Z i j) =
      Complex.normSq (γ i j)/(Real.sqrt (b i)*Real.sqrt (b j)) := by
    simp only [Z,R,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.normSq_mul,Complex.normSq_ofReal]
    rcases (hb i).eq_or_lt with hi | hi
    · simp [← hi]
    rcases (hb j).eq_or_lt with hj | hj
    · simp [← hj]
    field_simp [(Real.sqrt_pos.2 hi).ne',(Real.sqrt_pos.2 hj).ne']
  have he := averaged_off_bin_nonnegative b hb hsum Z hZ.1 hZ.2 q hq
  simpa only [entry] using he
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The square trace of a Hermitian matrix after a diagonal real filter, entrywise. -/
theorem filter_square (M : Matrix d d ℂ) (hM : M.IsHermitian) (f : d → ℝ) :
    let R := Matrix.diagonal (fun i => (f i : ℂ))
    let X := R*M*R
    (X*X).trace.re = ∑ i, ∑ j, ((f i)^2*(f j)^2)*Complex.normSq (M i j) := by
  let R := Matrix.diagonal (fun i => (f i : ℂ))
  let X := R*M*R
  have hR : Rᴴ = R := by simp [R]
  have hX : Xᴴ = X := by simp [X,hR,hM.eq,Matrix.mul_assoc]
  change (X*X).trace.re = _
  have hh : (X*X).trace.re = (X*Xᴴ).trace.re := congrArg (fun A : Matrix d d ℂ => (X*A).trace.re) hX.symm
  rw [hh]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ((X i j) * (starRingEnd ℂ) (X i j)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re]
  simp only [X,R,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

/-- The factor w cancels the two quarter-power bin normalizations exactly.
This computes each spectral bin's singleton or mask score in the common eigenbasis. -/
theorem weighted_filter_square (M : Matrix d d ℂ) (hM : M.IsHermitian)
    (b : d → ℝ) (P : d → Prop) [DecidablePred P] (hb : ∀ i, P i → 0 < b i)
    {w : ℝ} (hw : 0 < w) :
    let f := fun i => if P i then (Real.sqrt (Real.sqrt (w*b i)))⁻¹ else 0
    let R := Matrix.diagonal (fun i => (f i : ℂ))
    let X := R*M*R
    w*(X*X).trace.re = ∑ i, ∑ j,
      if P i ∧ P j then Complex.normSq (M i j)/(Real.sqrt (b i)*Real.sqrt (b j)) else 0 := by
  let f := fun i => if P i then (Real.sqrt (Real.sqrt (w*b i)))⁻¹ else 0
  let R := Matrix.diagonal (fun i => (f i : ℂ))
  change w*((R*M*R)*(R*M*R)).trace.re = _
  rw [filter_square M hM f,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : P i <;> by_cases hj : P j
  · have clean {a : ℝ} (ha : 0 < a) : (Real.sqrt (Real.sqrt (w*a)))⁻¹ ^2 =
        (Real.sqrt w * Real.sqrt a)⁻¹ := by
      rw [inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sqrt_mul hw.le]
    simp only [f,if_pos hi,if_pos hj,hi,hj,and_self,if_true,clean (hb i hi),clean (hb j hj)]
    field_simp [(Real.sqrt_pos.2 hw).ne',(Real.sqrt_pos.2 (hb i hi)).ne',(Real.sqrt_pos.2 (hb j hj)).ne']
    nlinarith only [show Complex.normSq (M i j)*(Real.sqrt w)^2 = Complex.normSq (M i j)*w from
      congrArg (Complex.normSq (M i j) * ·) (Real.sq_sqrt hw.le)]
  all_goals simp [f,hi,hj]


/-- The total b-mass of the bin containing i. -/
def binWeight {d : Type*} [Fintype d] (b : d → ℝ) (key : d → ℕ) (i : d) : ℝ :=
  ∑ j, if key j = key i then b j else 0

/-- Summing bin collision scores with the density's eigenvalue weights recovers
the retained entries, each counted once with the mean of its bin. -/
theorem bin_sum_identity {d : Type*} [Fintype d]
    (b : d → ℝ) (hb : ∀ i, 0 < b i) (key : d → ℕ) (a : d → ℝ)
    (ha : ∀ i j, key i = key j → a i = a j) (G : d → ℝ) (F : d → d → ℝ)
    (hG : ∀ i, binWeight b key i * G i = ∑ j, ∑ k,
        if key j = key i ∧ key k = key i then F j k else 0) :
    (∑ i, b i*(a i*G i)) =
    ∑ j, ∑ k, if key j = key k then a j * F j k else 0 := by
  classical
  let w := binWeight b key
  have hw (i : d) : 0 < w i := by
    have h1 := Finset.single_le_sum (s := Finset.univ) (f := fun j => if key j = key i then b j else 0)
      (fun j _ => ite_nonneg (hb j).le le_rfl) (Finset.mem_univ i)
    simpa [w,binWeight] using (lt_of_lt_of_le (by simpa using hb i) h1)
  have unit (j : d) : (∑ i, if key i = key j then b i/w j else 0) = 1 := by
    have hfac (i : d) : (if key i = key j then b i/w j else 0) =
        (if key i = key j then b i else 0)/w j := by split <;> simp
    simp_rw [hfac]
    rw [← Finset.sum_div]
    exact div_self (hw j).ne'
  let term (i j k : d) := if key i = key j ∧ key k = key j then b i/w j * (a j*F j k) else 0
  have at_i (i : d) : b i*(a i*G i) = ∑ j, ∑ k, term i j k := by
    have hi := (eq_div_iff (hw i).ne').2 ((mul_comm _ _).trans (hG i))
    rw [hi]
    simp only [div_eq_mul_inv, Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : key i = key j
    · have h1 : w i = w j := by simp [w,binWeight,h]
      have h2 : a i = a j := ha i j h
      by_cases h' : key k = key j <;> simp [term,h,h',h1,h2,div_eq_mul_inv]
      ring
    · simp [term,h,Ne.symm h]
  change (∑ i, b i*(a i*G i)) = _
  simp_rw [at_i]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : key j = key k
  · have he (i : d) : term i j k = (if key i = key j then b i/w j else 0)*(a j*F j k) := by
      by_cases hi : key i = key j <;> simp [term,hi,h.symm]
    simp_rw [he]
    rw [← Finset.sum_mul,unit,one_mul,if_pos h]
  · simp [term,Ne.symm h,h]

/-- The bin-weighted term in the first-order estimate is bounded by the genuine
unbinned square trace at the same mask. No law of the sprinkled subset is needed. -/
theorem matrix_bin_aggregation {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (hM : M.IsHermitian) (b : d → ℝ) (hb : ∀ i, 0 < b i) (key : d → ℕ)
    (q : ℝ) (h : ∀ i j, key i = key j → b i ≤ Real.exp q * b j) :
    let R (i : d) := Matrix.diagonal (fun j => ((if key j = key i then
      (Real.sqrt (Real.sqrt (binWeight b key i * b j)))⁻¹ else 0 : ℝ) : ℂ))
    let X (i : d) := R i * M * R i
    (∑ i, b i * (binMean b key i * ((X i)*(X i)).trace.re)) ≤ Real.exp q * (M*M).trace.re := by
  classical
  let w := binWeight b key
  let R (i : d) := Matrix.diagonal (fun j => ((if key j = key i then
      (Real.sqrt (Real.sqrt (w i * b j)))⁻¹ else 0 : ℝ) : ℂ))
  let X (i : d) := R i*M*R i
  let G (i : d) := ((X i)*(X i)).trace.re
  let F (j k : d) := Complex.normSq (M j k) / (Real.sqrt (b j)*Real.sqrt (b k))
  have hw (i : d) : 0 < w i := by
    apply lt_of_lt_of_le (hb i)
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => if key j = key i then b j else 0)
      (fun j _ => ite_nonneg (hb j).le le_rfl) (Finset.mem_univ i)
    simpa [w,binWeight] using hi
  have group (i : d) : w i*G i = ∑ j, ∑ k, if key j = key i ∧ key k = key i then F j k else 0 :=
    weighted_filter_square M hM b (fun j => key j = key i) (fun j _ => hb j) (hw i)
  have hh := bin_sum_identity b hb key (binMean b key) (fun i j hij => by simp [binMean,hij]) G F group
  have he : (M*M).trace.re = ∑ i, ∑ j, Complex.normSq (M i j) := by
    simpa only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.one_mul,Matrix.mul_one,one_pow,
      one_mul] using filter_square M hM (fun _ => 1)
  have upper := bin_purity_cost b key hb M q h
  change (∑ i, b i*(binMean b key i*G i)) ≤ _
  rw [hh,he]
  simpa only [F,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using upper

/-- Combining the retained-bin square trace and the entropy cost. Scores here
are already averaged over the new mask, by linearity of the finite expectation. -/
theorem log_bin_aggregation {d : Type*} [Fintype d] (b : d → ℝ) (key : d → ℕ)
    (hb : ∀ i, 0 < b i) (hsum : ∑ i, b i = 1) (D : ℝ) (hD : 0 < D) (q : ℝ)
    (hratio : ∀ i j, key i = key j → b i ≤ Real.exp q * b j)
    (E : d → ℝ) (hE : ∀ i, 0 < E i) (F : ℝ)
    (hF : (∑ i, b i * (D*binMean b key i*E i)) ≤ Real.exp q * F) :
    (∑ i, b i * Real.log (D * b i)) - 2*q + (∑ i, b i*Real.log (E i)) ≤ Real.log F := by
  have hmean (i : d) : 0 < binMean b key i := pos_of_mul_pos_right
    ((hb i).trans_le (bin_mean_bounds b key hratio i).2) (Real.exp_pos q).le
  have val (i : d) : 0 < D*binMean b key i*E i := mul_pos (mul_pos hD (hmean i)) (hE i)
  let x (i : d) := D*binMean b key i*E i
  have sumpos : 0 < ∑ i, b i*x i := by
    have hex : ∃ i, 0 < b i := by
      by_contra! hn
      have h0 := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
      linarith only [h0,hsum]
    have ⟨i,_⟩ := hex
    exact (mul_pos (hb i) (val i)).trans_le (Finset.single_le_sum
      (fun j _ => (mul_pos (hb j) (val j)).le) (Finset.mem_univ i))
  have hposF : 0 < F := pos_of_mul_pos_right (sumpos.trans_le hF) (Real.exp_pos q).le
  have jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := b) (p := x) (fun i _ => (hb i).le) hsum (fun i _ => val i)
  simp only [smul_eq_mul] at jensen
  have hlog := (Real.log_le_log sumpos hF)
  rw [Real.log_mul (Real.exp_pos q).ne' hposF.ne',Real.log_exp] at hlog
  have dis : (∑ i, b i*Real.log (x i)) = ∑ i, b i*Real.log (D*binMean b key i) + ∑ i, b i*Real.log (E i) := by
    simp only [x,Real.log_mul (mul_pos hD (hmean _)).ne' (hE _).ne',mul_add,Finset.sum_add_distrib]
  rw [dis] at jensen
  linarith only [jensen,hlog,bin_entropy_cost b key hb hsum D hD q hratio]

open Classical in
/-- Conditional tilted log purity receives the singleton-score lower bound of
the actual bins of the full twirl. This is the finite, single-core form of
the paper's bin lower bound. D is the normalizing Hilbert-space dimension. -/
theorem spectral_bin_lower {d : Type*} [Fintype d] [DecidableEq d] {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hb : ∀ i, 0 < b i)
    (hsum : ∑ i, b i = 1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (κ : ℝ → ℕ) (q : ℝ) (hratio : ∀ i j, κ (b i) = κ (b j) → b i ≤ Real.exp q * b j)
    (D K s : ℝ) (hD : 0 < D) (hK : 0 < K) (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    let S (t : Fin m → Bool) := Finset.univ.filter (fun i => t i = true)
    let key (i : d) := κ (b i)
    let bin (i : d) : Set ℝ := {z | κ z = key i}
    let X (i : d) := binInput ρ b (bin i) (binWeight b key i)
    let a := s*(1-((p:ℝ)/K-2)*s)
    let c := ((p:ℝ)/K-1)*s^2*(m:ℝ)
    (∑ i, b i*Real.log (D*b i)) - 2*q +
       (∑ i, b i*(a*(∑ j, (maskScore U (X i) {j}/K-1))-c)) ≤
      Real.log (∑ t : Fin m → Bool, Tilt.maskMass s t * (K⁻¹ ^ (S t).card * (D*maskScore U ρ (S t)))) := by
  classical
  let S (t : Fin m → Bool) := Finset.univ.filter (fun i => t i = true)
  let key (i : d) := κ (b i)
  let P (i : d) : Set ℝ := {z | κ z = key i}
  let w := binWeight b key
  let X (i : d) := binInput ρ b (P i) (w i)
  let a := s*(1-((p:ℝ)/K-2)*s)
  let c := ((p:ℝ)/K-1)*s^2*(m:ℝ)
  let u (t : Fin m → Bool) := Tilt.maskMass s t * K⁻¹ ^ (S t).card
  let E (i : d) := ∑ t, u t*maskScore U (X i) (S t)
  have hw (i : d) : 0 < w i := by
    apply lt_of_lt_of_le (hb i)
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => if key j = key i then b j else 0)
      (fun j _ => ite_nonneg (hb j).le le_rfl) (Finset.mem_univ i)
    simpa [w,binWeight] using hi
  have hP (i j : d) : b j ∈ P i → 0 < b j := fun _ => hb j
  have hX (i : d) : (X i).PosSemidef := by
    let R := Matrix.diagonal (fun j => ((if b j ∈ P i then (Real.sqrt (Real.sqrt (w i*b j)))⁻¹ else 0 : ℝ):ℂ))
    have hR : Rᴴ = R := by simp [R]
    exact (show (R*ρ*R).PosSemidef by simpa only [hR] using hρ.mul_mul_conjTranspose_same R)
  have norm (i : d) := whitened_bin_normalized U hm ρ b (fun j => (hb j).le) href
      (P i) (hP i) (w i) rfl (hw i)
  have hu (t : Fin m → Bool) : 0 ≤ u t := by
    apply mul_nonneg _ (pow_nonneg (inv_nonneg.mpr hK.le) _)
    exact Finset.prod_nonneg (fun j _ => by
      cases t j <;> simp [hs]
      linarith)
  have hE (i : d) : 0 < E i := by
    obtain ⟨μ,hμ,hmass,hA⟩ := commonCollisionLaw U hm (X i) (hX i) (norm i)
    have hscore (t : Fin m → Bool) : 0 ≤ maskScore U (X i) (S t) := by
      change 0 ≤ ((MaskAction.conditionalChannel _ U).map _ * (MaskAction.conditionalChannel _ U).map _).trace.re
      rw [hA]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg (fun y _ => ite_nonneg (hμ y) le_rfl))
    let e : Fin m → Bool := fun _ => false
    have sc : maskScore U (X i) (S e) = 1 := by
      trans (p:ℝ)^(S e).card * ∑ y, if ∀ j ∈ S e, y j = 0 then μ y else 0
      · exact hA (S e)
      · simp [S,e,hmass]
    have ep : 0 < u e := by
      simp [u,Tilt.maskMass,e,S]
      exact pow_pos (by linarith : 0 < 1-s) _
    exact (show 0 < u e*maskScore U (X i) (S e) by rwa [sc,mul_one]).trans_le
      (Finset.single_le_sum (fun t _ => mul_nonneg (hu t) (hscore t)) (Finset.mem_univ e))
  have term (i : d) : a*(∑ j, (maskScore U (X i) {j}/K-1))-c ≤ Real.log (E i) := by
    have H := whitened_bin_sprinkling U hm ρ hρ b (fun j => (hb j).le) href (P i) (hP i)
      (w i) rfl (hw i) hs hs' hK
    simpa only [a,c,E,u,S,X,mul_assoc] using H
  have block (t : Fin m → Bool) :
      (∑ i, b i * (binMean b key i * maskScore U (X i) (S t))) ≤ Real.exp q * maskScore U ρ (S t) := by
    let T := MaskAction.conditionalChannel (fun j => decide (j ∈ S t)) U
    let M := T.map ρ
    have hM : M.IsHermitian := (T.map_posSemidef ρ hρ).isHermitian
    let R (i : d) := Matrix.diagonal (fun j => ((if key j = key i then
      (Real.sqrt (Real.sqrt (w i * b j)))⁻¹ else 0 : ℝ) : ℂ))
    have bim (i : d) : T.map (X i) = R i * M * R i :=
      bin_filter_map U (translate_add U hm) ρ b href
        (fun z => if z ∈ P i then (Real.sqrt (Real.sqrt (w i*z)))⁻¹ else 0)
        (MaskAction.erase (fun j => decide (j ∈ S t))) ρ
    change (∑ i, b i*(binMean b key i*((T.map (X i))*(T.map (X i))).trace.re)) ≤ Real.exp q*(M*M).trace.re
    simp_rw [bim]
    exact matrix_bin_aggregation M hM b hb key q hratio
  let F := ∑ t, u t*(D*maskScore U ρ (S t))
  have total : ∑ i, b i * (D*binMean b key i*E i) ≤ Real.exp q * F := by
    simp only [E,F,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro t _
    have hle := mul_le_mul_of_nonneg_left (block t) (mul_nonneg (hu t) hD.le)
    simpa only [Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm] using hle
  have hh := log_bin_aggregation b key hb hsum D hD q hratio E hE F total
  have hsum' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (term i) (hb i).le)
  have joined := le_trans (add_le_add_right hsum' ((∑ i, b i * Real.log (D*b i))-2*q)) hh
  simpa only [a,c,X,P,w,key,F,u,S,mul_assoc] using joined

/-- Enlarging a mask by r sites can raise the genuine square trace by at
most p^r, uniformly for every positive input and every blocklength. -/
theorem completion_purity_cost {d : Type*} [Fintype d] [DecidableEq d] {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) {A B : Finset (Fin m)} (hab : A ⊆ B) :
    maskScore U ρ B ≤ (p:ℝ)^(B.card-A.card) * maskScore U ρ A := by
  classical
  obtain ⟨μ,hμ,_,h⟩ := unnormalizedCollisionLaw U hm ρ hρ
  have eq (S : Finset (Fin m)) : maskScore U ρ S =
      (p:ℝ)^S.card * ∑ y, if ∀ i ∈ S, y i = 0 then μ y else 0 := h S
  rw [eq,eq,←mul_assoc,←pow_add,Nat.sub_add_cancel (Finset.card_le_card hab)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : ∀ i ∈ B, y i = 0
  · have ha : ∀ i ∈ A, y i = 0 := fun i hi => hy i (hab hi)
    rw [if_pos hy, if_pos ha]
  · simp only [if_neg hy]
    exact ite_nonneg (hμ y) le_rfl

end Nonadditivity.Collision

namespace Nonadditivity.Collision
open Channels
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Classical in
/-- Singleton pinching is the exact sum of the retained entries. The bin mass,
not its rank, is the coefficient for this first-order term. -/
theorem bin_score_average {d : Type*} [Fintype d] [DecidableEq d] {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hb : ∀ i, 0 < b i)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (κ : ℝ → ℕ) (A : Finset (Fin m)) :
    let key (i : d) := κ (b i)
    let P (i : d) : Set ℝ := {z | κ z = key i}
    let X (i : d) := binInput ρ b (P i) (binWeight b key i)
    let T := MaskAction.conditionalChannel (fun j => decide (j ∈ A)) U
    let M := T.map ρ
    (∑ i, b i*maskScore U (X i) A) =
      (∑ j, ∑ k, if key j = key k then Complex.normSq (M j k)/(Real.sqrt (b j)*Real.sqrt (b k)) else 0) := by
  classical
  let key (i : d) := κ (b i)
  let P (i : d) : Set ℝ := {z | κ z = key i}
  let w := binWeight b key
  let X (i : d) := binInput ρ b (P i) (w i)
  let T := MaskAction.conditionalChannel (fun j => decide (j ∈ A)) U
  let M := T.map ρ
  let F (j k : d) := Complex.normSq (M j k)/(Real.sqrt (b j)*Real.sqrt (b k))
  let R (i : d) := Matrix.diagonal (fun j => ((if key j = key i then
      (Real.sqrt (Real.sqrt (w i * b j)))⁻¹ else 0 : ℝ) : ℂ))
  have hM : M.IsHermitian := (T.map_posSemidef ρ hρ).isHermitian
  have hw (i : d) : 0 < w i := by
    apply lt_of_lt_of_le (hb i)
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => if key j = key i then b j else 0)
      (fun j _ => ite_nonneg (hb j).le le_rfl) (Finset.mem_univ i)
    simpa [w,binWeight] using hi
  have bim (i : d) : T.map (X i) = R i * M * R i :=
    bin_filter_map U (translate_add U hm) ρ b href
      (fun z => if z ∈ P i then (Real.sqrt (Real.sqrt (w i*z)))⁻¹ else 0)
      (MaskAction.erase (fun j => decide (j ∈ A))) ρ
  have group (i : d) : w i*maskScore U (X i) A =
      ∑ j, ∑ k, if key j = key i ∧ key k = key i then F j k else 0 := by
    change w i*((T.map (X i))*(T.map (X i))).trace.re = _
    rw [bim]
    exact weighted_filter_square M hM b (fun j => key j = key i) (fun j _ => hb j) (hw i)
  simpa only [one_mul] using
    bin_sum_identity b hb key (fun _ => 1) (fun _ _ _ => rfl) (fun i => maskScore U (X i) A) F group

/-- The genuine unpinched conditional collision trace in a diagonal basis for b. -/
def relativeSquare {d : Type*} [Fintype d] [DecidableEq d] (b : d → ℝ) (γ : Matrix d d ℂ) : ℝ :=
  let R := Matrix.diagonal (fun i => (((Real.sqrt (Real.sqrt (b i)))⁻¹ : ℝ):ℂ))
  let H := R*γ*R
  (H*H).trace.re

/-- The full whitened square in coordinates, with inverse at a zero eigenvalue
interpreted as zero. -/
theorem relativeSquare_entries {d : Type*} [Fintype d] [DecidableEq d]
    (b : d → ℝ) (γ : Matrix d d ℂ) (hγ : γ.IsHermitian) :
    relativeSquare b γ = ∑ i, ∑ j, Complex.normSq (γ i j)/(Real.sqrt (b i)*Real.sqrt (b j)) := by
  let f (i : d) := (Real.sqrt (Real.sqrt (b i)))⁻¹
  change (((Matrix.diagonal (fun i => (f i : ℂ))*γ*Matrix.diagonal (fun i => (f i : ℂ)))*
    (Matrix.diagonal (fun i => (f i : ℂ))*γ*Matrix.diagonal (fun i => (f i : ℂ))))).trace.re = _
  rw [filter_square γ hγ f]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [f,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _),div_eq_mul_inv,mul_inv_rev]
  ring

open Classical in
/-- Averaging the actual singleton scores over q common offsets loses at most
6p²/q from its sandwiched collision trace. -/
theorem averaged_bin_scores {d : Type*} [Fintype d] [DecidableEq d] {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hb : ∀ i, 0 < b i)
    (hsum : ∑ i, b i = 1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (A : Finset (Fin m)) (q : ℕ) (hq : 0 < q)
    (hdom : (MaskAction.conditionalChannel (fun j => decide (j ∈ A)) U).map ρ ≤
      Matrix.diagonal (fun i => (((p:ℝ)*b i:ℝ):ℂ))) :
    let κ (t : ℕ) (z : ℝ) := (⌊-Real.log z⌋₊+t)/q
    let key (t : ℕ) (i : d) := κ t (b i)
    let P (t : ℕ) (i : d) : Set ℝ := {z | κ t z = key t i}
    let X (t : ℕ) (i : d) := binInput ρ b (P t i) (binWeight b (key t) i)
    let T := MaskAction.conditionalChannel (fun j => decide (j ∈ A)) U
    relativeSquare b (T.map ρ) - 6*(p:ℝ)^2/q ≤
      (∑ t ∈ Finset.range q, ∑ i, b i*maskScore U (X t i) A)/(q:ℝ) := by
  classical
  let κ (t : ℕ) (z : ℝ) := (⌊-Real.log z⌋₊+t)/q
  let key (t : ℕ) (i : d) := κ t (b i)
  let P (t : ℕ) (i : d) : Set ℝ := {z | κ t z = key t i}
  let X (t : ℕ) (i : d) := binInput ρ b (P t i) (binWeight b (key t) i)
  let T := MaskAction.conditionalChannel (fun j => decide (j ∈ A)) U
  let M := T.map ρ
  let E (j k : d) := Complex.normSq (M j k)/(Real.sqrt (b j)*Real.sqrt (b k))
  let off (t : ℕ) (j k : d) : ℝ := if key t j = key t k then 0 else 1
  have hM : M.PosSemidef := T.map_posSemidef ρ hρ
  have pin := spectral_pinching b (fun i => (hb i).le) hsum M hM (Nat.cast_nonneg p) hdom q hq
  have loss : (∑ j, ∑ k, ((∑ t ∈ Finset.range q, off t j k)/(q:ℝ)) * E j k) ≤ 6*(p:ℝ)^2/q := pin
  have exact_bin (t : ℕ) : (∑ i, b i*maskScore U (X t i) A) =
      (∑ j, ∑ k, if key t j = key t k then E j k else 0) :=
    bin_score_average U hm ρ hρ b hb href (κ t) A
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have each (j k : d) : (∑ t ∈ Finset.range q, if key t j = key t k then E j k else 0)/(q:ℝ) +
        ((∑ t ∈ Finset.range q, off t j k)/(q:ℝ))*E j k = E j k := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hq', Finset.sum_mul, ← Finset.sum_add_distrib]
    have eq (t : ℕ) : (if key t j = key t k then E j k else 0) + off t j k * E j k = E j k := by
      by_cases h : key t j = key t k <;> simp [off,h]
    simp only [eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  have allE : (∑ j, ∑ k, ((∑ t ∈ Finset.range q, if key t j = key t k then E j k else 0)/(q:ℝ) +
        ((∑ t ∈ Finset.range q, off t j k)/(q:ℝ))*E j k)) = ∑ j, ∑ k, E j k :=
    Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => each j k))
  simp only [Finset.sum_add_distrib] at allE
  change relativeSquare b M - _ ≤ (∑ t ∈ _, ∑ i, b i*maskScore U (X t i) A)/(q:ℝ)
  rw [relativeSquare_entries b M hM.isHermitian]
  simp_rw [exact_bin]
  have reorder : (∑ t ∈ Finset.range q, ∑ j, ∑ k, if key t j = key t k then E j k else 0) =
      ∑ j, ∑ k, ∑ t ∈ Finset.range q, if key t j = key t k then E j k else 0 := by
    rw [Finset.sum_comm (s := Finset.range q) (t := Finset.univ)]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
  rw [reorder]
  change (∑ j, ∑ k, E j k) - _ ≤ _
  simp only [Finset.sum_div] at allE loss ⊢
  linarith only [allE,loss]

/-- Averaging the linearized estimates over common offsets. -/
private theorem offset_linear_estimate {m q : ℕ} (hq : 0 < q)
    (G : Fin m → ℝ) (pin : ℕ → Fin m → ℝ) {K a c η B R : ℝ} (hK : 0 < K) (ha : 0 ≤ a)
    (hpin : ∀ j, G j - η ≤ (∑ t ∈ Finset.range q, pin t j)/(q:ℝ))
    (hbound : ∀ t ∈ Finset.range q, B+a*(∑ j, (pin t j/K-1))-c ≤ R) :
    B+a*(∑ j, (G j/K-1)) - c - a*(m:ℝ)*η/K ≤ R := by
  let mean (j : Fin m) := (∑ t ∈ Finset.range q, pin t j)/(q:ℝ)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hsum : ∑ t ∈ Finset.range q, (B+a*(∑ j, (pin t j/K-1))-c) ≤ (q:ℝ)*R := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum hbound
  have avg : B+a*(∑ j,(mean j/K-1))-c ≤ R := by
    apply (mul_le_mul_iff_right₀ hq').1
    refine le_trans (le_of_eq ?_) hsum
    simp only [mean,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,Finset.card_range,nsmul_eq_mul,mul_one,← Finset.sum_div,← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range q)]
    field_simp [hq'.ne',hK.ne']
  have step (j : Fin m) : G j/K-1-η/K ≤ mean j/K-1 := by
    have h1 := div_le_div_of_nonneg_right (hpin j) hK.le
    rw [sub_div] at h1
    change G j/K-η/K ≤ mean j/K at h1
    linarith
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => step j)
  have hdiff : (∑ j, (G j/K-1)) - (m:ℝ)*η/K ≤ ∑ j,(mean j/K-1) := by
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_assoc,mul_one] using ht
  have H := mul_le_mul_of_nonneg_left hdiff ha
  calc
    _ = B+a*((∑ j, (G j/K-1)) - (m:ℝ)*η/K)-c := by ring
    _ ≤ _ := by linarith only [H,avg]

open Classical in
/-- The finite, unbinned core lower bound for the actual conditional Kraus
channels, with a dimension-free error term for logarithmic pinching. -/
theorem core_collision_lower {d : Type*} [Fintype d] [DecidableEq d] {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hb : ∀ i, 0 < b i)
    (hsum : ∑ i, b i = 1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (q : ℕ) (hq : 0 < q) (D K s : ℝ) (hD : 0 < D) (hK : 0 < K)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hslin : 0 ≤ 1-((p:ℝ)/K-2)*s)
    (hdom : ∀ j : Fin m, (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).map ρ ≤
      Matrix.diagonal (fun i => (((p:ℝ)*b i:ℝ):ℂ))) :
    let S (t : Fin m → Bool) := Finset.univ.filter (fun i => t i = true)
    let γ (j : Fin m) := (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).map ρ
    let a := s*(1-((p:ℝ)/K-2)*s)
    let c := ((p:ℝ)/K-1)*s^2*(m:ℝ)
    (∑ i, b i*Real.log (D*b i)) - 2*q +
      a*(∑ j, (relativeSquare b (γ j)/K-1)) - c - a*(m:ℝ)*(6*(p:ℝ)^2/q)/K ≤
      Real.log (∑ t : Fin m → Bool, Tilt.maskMass s t*(K⁻¹^(S t).card*(D*maskScore U ρ (S t)))) := by
  classical
  let κ (t : ℕ) (z : ℝ) := (⌊-Real.log z⌋₊+t)/q
  let key (t : ℕ) (i : d) := κ t (b i)
  let P (t : ℕ) (i : d) : Set ℝ := {z | κ t z = key t i}
  let X (t : ℕ) (i : d) := binInput ρ b (P t i) (binWeight b (key t) i)
  let a := s*(1-((p:ℝ)/K-2)*s)
  let c := ((p:ℝ)/K-1)*s^2*(m:ℝ)
  let score (t : ℕ) (i : d) (j : Fin m) := maskScore U (X t i) {j}
  let pin (t : ℕ) (j : Fin m) := ∑ i, b i * score t i j
  let γ (j : Fin m) := (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).map ρ
  have hratio (t : ℕ) (i j : d) (h : key t i = key t j) : b i ≤ Real.exp q * b j :=
    same_bin_bound (hb i) (hsum ▸ Finset.single_le_sum (f := b) (fun k _ => (hb k).le) (Finset.mem_univ i)) (hb j) hq h
  have he (t : ℕ) : (∑ i, b i*(a*(∑ j,(score t i j/K-1))-c)) = a*(∑ j,(pin t j/K-1))-c := by
    simp only [pin,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm (b _) a]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hsum,one_mul,mul_one,← mul_div_assoc,← Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  apply offset_linear_estimate hq (fun j => relativeSquare b (γ j)) pin hK (mul_nonneg hs hslin)
  · intro j
    exact averaged_bin_scores U hm ρ hρ b hb hsum href {j} q hq (hdom j)
  · intro t _
    have h := spectral_bin_lower U hm ρ hρ b hb hsum href (κ t) q (hratio t) D K s hD hK hs hs'
    dsimp only at h
    change _ + (∑ i, b i*(a*(∑ j,(score t i j/K-1))-c)) ≤ _ at h
    rw [he] at h
    linarith only [h]

end Nonadditivity.Collision
