import CapacityGap.DilationBell
import CapacityGap.PhysicalWeyl

/-! Physical input bases and the Bell rate for a nonsingular form of any
even size. The coordinate pairing fixes the displacement for each noise label. -/

noncomputable section
namespace Nonadditivity.Dilation
open CoreTensor Channels
open scoped Matrix

variable {p m : ℕ} [Fact p.Prime]
local notation "V" => Fin m → ZMod p
local notation "D" => Fin (p^(m/2))

/-- Transport the Weyl representation to the specified finite input basis. -/
theorem finite_representation (J : RandomForm.UpperPairs (Fin m) → ZMod p)
    (two : (2 : ZMod p) ≠ 0) (regular : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥) :
    Nonempty (Representation (ChartCore.matrix J).toBilin' D) := by
  classical
  obtain ⟨R, dim, W, zero, mul, adj, tr⟩ := PhysicalWeyl.exists_for_form J two regular
  let e : R ≃ D := Fintype.equivFinOfCardEq dim
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  refine ⟨⟨fun v => E (W v), ?_, ?_, ?_, ?_⟩⟩
  · change E (W 0) = 1
    rw [zero, map_one]
  · intro v w
    rw [← map_mul, mul, map_smul, PhysicalWeyl.alternating_eq]
  · intro v
    change E (W (-v)) = (E (W v))ᴴ
    rw [adj]
    rfl
  · intro v
    rw [Matrix.trace_map, tr, Fintype.card_congr e]

theorem word_card (p m : ℕ) [Fact p.Prime] (hm : Even m) :
    Fintype.card (Fin m → ZMod p) = Fintype.card (Fin (p^(m/2))) * Fintype.card (Fin (p^(m/2))) := by
  obtain ⟨k, hk⟩ := hm
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
  congr 1
  omega

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (two : (2 : ZMod p) ≠ 0) (X : Representation B d)
  (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)

omit [Nonempty d] in
/-- The dual-labeled noise displacements form an orthogonal error basis. -/
theorem displacement_orthogonal (a b : V) :
    ((DualMask.displacement B ha hn X a : Matrix d d ℂ)ᴴ * DualMask.displacement B ha hn X b).trace =
      if a=b then (Fintype.card d : ℂ) else 0 := by
  let v := DualMask.dual B hn
  change ((X.W (-v a))ᴴ * X.W (-v b)).trace = _
  rw [WeylBasis.orthogonal B X.W ha X.mul X.adjoint X.trace]
  simp only [neg_inj, v.injective.eq_iff, eq_comm]

/-- A one-use Bell ensemble for the actual displacements associated with B. -/
theorem representation_bell (hh : 0 < Nat.sqrt p) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let U := (SprinklingChart.system B ha hn two X hd).U
    (m : ℝ)*l*Real.log ((p : ℝ)/Nat.sqrt p) ≤
      ((Flagged.maskChannel l lo hi U).tensor (partner hh U)).holevo := by
  let S := SprinklingChart.system B ha hn two X hd
  let W := fun y => (S.U y : Matrix d d ℂ)
  choose phase phase_unit mul using S.mul
  have adj (a : V) : (W a)ᴴ = W (-a) := by
    change (X.W (-DualMask.dual B hn a))ᴴ = X.W (-DualMask.dual B hn (-a))
    rw [← X.adjoint, map_neg]
  let e : (d × d) ≃ V := Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm)
  exact bell_lower S.U W (fun _ => rfl) phase mul phase_unit adj
    (displacement_orthogonal B ha hn X) e hh (Nat.sqrt_le_self p) l lo hi

end Nonadditivity.Dilation
