import CapacityGap.NonadditiveRestrictionGeometry
import CapacityGap.ChartTransport
import Nonadditivity.EntropyProducts
import Nonadditivity.StateEnsembles

/-! Extend an arbitrary input by the maximally mixed state on the symplectic
complement of a nonsingular principal coordinate block. -/

noncomputable section
namespace Nonadditivity.NonadditiveRestriction

open Entropy CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder

variable {p m M : ℕ} [Fact p.Prime]
variable {d D : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype D] [DecidableEq D] [Nonempty D]
local notation "V" => (Fin m → ZMod p)
local notation "V'" => (Fin M → ZMod p)

/-- The padded state has the same entropy deficit, retains every old Weyl
coefficient, and has zero coefficient on labels outside the chosen axes. -/
structure Lift (e : Fin m ↪ Fin M) (W : V → Matrix d d ℂ) (W' : V' → Matrix D D ℂ) where
  state : DensityMatrix d → DensityMatrix D
  deficit (ρ : DensityMatrix d) : Real.log (Fintype.card D) - (state ρ).vonNeumann =
    Real.log (Fintype.card d) - ρ.vonNeumann
  inside (ρ : DensityMatrix d) (v : V) :
    ((state ρ).matrix * W' (pad e v)).trace = (ρ.matrix * W v).trace
  outside (ρ : DensityMatrix d) (v : V') (out : v ∉ LinearMap.range (pad e)) :
    ((state ρ).matrix * W' v).trace = 0

private def onRange (e : Fin m ↪ Fin M) (B : LinearMap.BilinForm (ZMod p) V)
    (B' : LinearMap.BilinForm (ZMod p) V') (hB : ∀ x y, B' (pad e x) (pad e y) = B x y)
    (X : Representation B d) :
    Representation (B'.restrict (LinearMap.range (pad e))) d := by
  let f := LinearEquiv.ofInjective (pad (K := ZMod p) e) (pad_injective e)
  have compare (v w : LinearMap.range (pad (K := ZMod p) e)) :
      B (f.symm v) (f.symm w) = B' v.val w.val := by
    rw [← hB]
    have image (u) : pad e (f.symm u) = u.val := congrArg Subtype.val (f.apply_symm_apply u)
    rw [image, image]
  refine ⟨fun v => X.W (f.symm v), by simp [X.zero], ?_, ?_, ?_⟩
  · intro v w
    dsimp only
    rw [X.mul, compare, map_add]
    rfl
  · intro v
    dsimp only
    rw [map_neg, X.adjoint]
  · intro v
    dsimp only
    simp only [X.trace, map_eq_zero_iff _ f.symm.injective]

/-- The restriction lemma applies to any irreducible realizations of the
small and large forms, so the representation chosen on the smaller block
is independent of the input and the mask. -/
theorem exists_lift (e : Fin m ↪ Fin M) (B : LinearMap.BilinForm (ZMod p) V)
    (B' : LinearMap.BilinForm (ZMod p) V') (hB : ∀ x y, B' (pad e x) (pad e y) = B x y)
    (hn : B.Nondegenerate) (alt' : B'.IsAlt) (hn' : B'.Nondegenerate) (two : (2 : ZMod p) ≠ 0)
    (X : Representation B d) (Y : Representation B' D)
    (hd : Fintype.card V = Fintype.card d * Fintype.card d)
    (hD : Fintype.card V' = Fintype.card D * Fintype.card D) :
    Nonempty (Lift e X.W Y.W) := by
  let S := LinearMap.range (pad (K := ZMod p) e)
  let f := LinearEquiv.ofInjective (pad (K := ZMod p) e) (pad_injective e)
  let A := onRange e B B' hB X
  have hcore : CoreCompletion.radical B' S = ⊥ := by
    apply eq_bot_iff.mpr
    rintro v ⟨⟨u,rfl⟩,orth⟩
    have eq : u = 0 := hn.1 _ fun y =>
      (hB u y).symm.trans (orth (pad e y) ⟨y,rfl⟩)
    rw [eq, map_zero]
    exact Submodule.zero_mem _
  obtain ⟨compl, _, hnC⟩ := residual_nondegenerate B' alt' hn' S hcore
  obtain ⟨s,dimC,Wc,zeroC,mulC,adjC,trC⟩ :=
    PhysicalWeyl.exists_representation (B'.restrict (B'.orthogonal S)) (fun x => alt' x.val) hnC two
  let C : Representation (B'.restrict (B'.orthogonal S)) s := ⟨Wc,zeroC,mulC,adjC,trC⟩
  let split := S.prodEquivOfIsCompl (B'.orthogonal S) compl
  have coreSize : Fintype.card S = Fintype.card d * Fintype.card d :=
    (Fintype.card_congr f.symm.toEquiv).trans hd
  have complementSize : Fintype.card (B'.orthogonal S) = Fintype.card s * Fintype.card s := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) («V» := B'.orthogonal S),
      Module.card_eq_pow_finrank (K := ZMod p) («V» := s), ← pow_add, dimC]
  have size : Fintype.card V' = Fintype.card (d × s) * Fintype.card (d × s) := by
    rw [← Fintype.card_congr split.toEquiv, Fintype.card_prod, coreSize, complementSize, Fintype.card_prod]
    ring
  let T := tensor B' alt' S compl A C
  obtain ⟨g, hg⟩ := WeylEquivalence.equivalent B' alt' Y.W T.W Y.zero T.zero Y.mul T.mul
    Y.adjoint T.adjoint Y.trace T.trace hD size
  let lift (ρ : DensityMatrix d) := ChartTransport.state g.symm (ρ.tensor (maximallyMixed s))
  have trace (ρ : DensityMatrix d) (v : V') :
      ((lift ρ).matrix * Y.W v).trace =
        (ρ.matrix * A.W (split.symm v).1).trace *
        (if (split.symm v).2 = 0 then 1 else 0) := by
    rw [← ChartTransport.trace g, map_mul, hg]
    change (g (g.symm (ρ.tensor (maximallyMixed s)).matrix) *
      (A.W (split.symm v).1 ⊗ₖ C.W (split.symm v).2)).trace = _
    rw [g.apply_symm_apply]
    change ((ρ.matrix ⊗ₖ (maximallyMixed s).matrix) *
      (A.W (split.symm v).1 ⊗ₖ C.W (split.symm v).2)).trace = _
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    congr 1
    by_cases hz : (split.symm v).2 = 0 <;>
      simp [maximallyMixed, Matrix.trace_smul, C.trace, hz, Fintype.card_ne_zero]
  refine ⟨⟨lift, ?_, ?_, ?_⟩⟩
  · intro ρ
    change Real.log (Fintype.card D) - (ChartTransport.state g.symm _).vonNeumann = _
    rw [← ChartTransport.size g, ChartTransport.entropy, DensityMatrix.tensor_entropy,
      maximallyMixed_entropy, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    abel
  · intro ρ v
    have split_pad : split.symm (pad e v) = (f v, 0) := by
      apply split.symm_apply_eq.mpr
      change pad e v = pad e v + 0
      simp
    rw [trace, split_pad, if_pos rfl, mul_one]
    change (ρ.matrix * X.W (f.symm (f v))).trace = _
    rw [f.symm_apply_apply]
  · intro ρ v out
    have nz : (split.symm v).2 ≠ 0 := by
      intro eq
      have dec : (split.symm v).1.val + (split.symm v).2.val = v := split.apply_symm_apply v
      rw [eq] at dec
      simp only [ZeroMemClass.coe_zero, add_zero] at dec
      exact out (dec ▸ (split.symm v).1.property)
    rw [trace, if_neg nz, mul_zero]

end Nonadditivity.NonadditiveRestriction
