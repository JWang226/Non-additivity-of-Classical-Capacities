import CapacityGap.NonadditiveRestrictionState
import CapacityGap.CollisionAffinity
import CapacityGap.SprinklingChart

/-! Mask and radial estimates pass to a nonsingular principal subform,
with one lifted input serving every mask and frequency. -/

noncomputable section
namespace Nonadditivity.NonadditiveRestriction

open Entropy Channels CoreTensor Finset
open scoped Classical Matrix ComplexOrder

variable {p m M : ℕ} [Fact p.Prime]
variable {d D : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype D] [DecidableEq D] [Nonempty D]

/-- Marginalizing unused independent mask bits gives the mask law on the
retained coordinates. -/
theorem mask_marginal (e : Fin m ↪ Fin M) (l : ℝ) (f : (Fin m → Bool) → ℝ) :
    (∑ b : Fin M → Bool, Tilt.maskMass l b * f (b ∘ e)) =
      ∑ b : Fin m → Bool, Tilt.maskMass l b * f b := by
  let outside : Finset (Fin M) := univ.filter fun i => i ∉ Set.range e
  have mem (i : Fin M) : i ∉ outside ↔ i ∈ Set.range e := by simp [outside]
  let E : Fin m ≃ {i : Fin M // i ∉ outside} := Equiv.ofBijective
    (fun i => ⟨e i, (mem _).mpr ⟨i,rfl⟩⟩)
    ⟨fun _ _ eq => e.injective (congrArg Subtype.val eq), fun i => by
      obtain ⟨j,hj⟩ := (mem _).mp i.property
      exact ⟨j,Subtype.ext hj⟩⟩
  exact Collision.exterior_bernoulli outside E l f

variable {e : Fin m ↪ Fin M}

omit [Nonempty d] in
/-- Erasing any large mask on the extended state gives the extension of
the small output for the restricted mask. -/
theorem Lift.masked {P : PhysicalSprinkling.System p m d} {Q : PhysicalSprinkling.System p M D}
    (L : Lift e P.W Q.W) (ρ : DensityMatrix d) (b : Fin M → Bool) :
    (MaskAction.conditionalChannel b Q.U).output (L.state ρ) =
      L.state ((MaskAction.conditionalChannel (b ∘ e) P.U).output ρ) := by
  apply DensityMatrix.ext
  apply MaskIntersection.eq_of_coefficients Q.W Q.card Q.orth
  intro v
  rw [KrausChannel.output_matrix, MaskAction.conditional_coefficient Q.U Q.W Q.conj]
  by_cases mem : v ∈ LinearMap.range (pad e)
  · obtain ⟨w,rfl⟩ := mem
    simp only [L.inside, KrausChannel.output_matrix,
      MaskAction.conditional_coefficient P.U P.W P.conj, pad_retained, Function.comp_apply]
    split_ifs <;> rfl
  · simp [L.outside _ v mem]

omit [Nonempty d] in
/-- The mean entropy deficit of the two actual mask channels agrees for
an input and its extension. -/
theorem Lift.mean_mask {P : PhysicalSprinkling.System p m d} {Q : PhysicalSprinkling.System p M D}
    (L : Lift e P.W Q.W) (ρ : DensityMatrix d) (l : ℝ) :
    (∑ b : Fin M → Bool, Tilt.maskMass l b *
      (Real.log (Fintype.card D) - ((MaskAction.conditionalChannel b Q.U).output (L.state ρ)).vonNeumann)) =
    ∑ b : Fin m → Bool, Tilt.maskMass l b *
      (Real.log (Fintype.card d) - ((MaskAction.conditionalChannel b P.U).output ρ).vonNeumann) := by
  simp_rw [L.masked ρ, L.deficit]
  exact mask_marginal e l (fun b =>
    Real.log (Fintype.card d) - ((MaskAction.conditionalChannel b P.U).output ρ).vonNeumann)

omit [Nonempty d] [Nonempty D] in
/-- Every embedded label keeps its weight and coefficient. The other
large-system coefficients contribute zero, at every weight. -/
theorem Lift.radial {W : (Fin m → ZMod p) → Matrix d d ℂ}
    {W' : (Fin M → ZMod p) → Matrix D D ℂ} (L : Lift e W W') (ρ : DensityMatrix d) (z : ℝ) :
    (∑ v, z ^ (univ.filter (fun i => v i ≠ 0)).card * Complex.normSq ((L.state ρ).matrix * W' v).trace) =
      ∑ w, z ^ (univ.filter (fun i => w i ≠ 0)).card * Complex.normSq (ρ.matrix * W w).trace := by
  let ins : (Fin m → ZMod p) ↪ (Fin M → ZMod p) := ⟨pad e, pad_injective e⟩
  let F (v : Fin M → ZMod p) :=
    z ^ (univ.filter (fun i => v i ≠ 0)).card * Complex.normSq ((L.state ρ).matrix * W' v).trace
  change (∑ v, F v) = _
  calc
    _ = ∑ v ∈ univ.map ins, F v := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro v _ missing
      have out : v ∉ LinearMap.range (pad e) := by
        rintro ⟨w,rfl⟩
        exact missing (mem_map.mpr ⟨w,mem_univ _,rfl⟩)
      simp [F, L.outside _ _ out]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro w _
      change _ ^ (univ.filter (fun i => pad e w i ≠ 0)).card *
        Complex.normSq ((L.state ρ).matrix * W' (pad e w)).trace = _
      rw [L.inside]
      exact congrArg (fun k : ℕ => z ^ k * Complex.normSq (ρ.matrix * W w).trace) (pad_weight e w)

/-- Choose an extension for every input at any blocklength using the
direct sums of the very same two one-use representations. -/
theorem block_lift (e : Fin m ↪o Fin M) (J : RandomForm.UpperPairs (Fin M) → ZMod p)
    (hn : (ChartCore.matrix (NonadditiveForm.restrict e J)).toBilin'.Nondegenerate)
    (hn' : (ChartCore.matrix J).toBilin'.Nondegenerate) (two : (2 : ZMod p) ≠ 0)
    (X : Representation (ChartCore.matrix (NonadditiveForm.restrict e J)).toBilin' d)
    (Y : Representation (ChartCore.matrix J).toBilin' D)
    (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)
    (hD : Fintype.card (Fin M → ZMod p) = Fintype.card D * Fintype.card D) (n : ℕ) :
    Nonempty (Lift (blockEmbedding e.toEmbedding n)
      (BlockCoordinates.representation n _ X).W (BlockCoordinates.representation n _ Y).W) :=
  exists_lift _ _ _ (block_form_pad e J n)
    (BlockCoordinates.nondegenerate n _ (ChartCore.matrix_isAlt _ two) hn)
    (BlockCoordinates.alt n _ (ChartCore.matrix_isAlt _ two))
    (BlockCoordinates.nondegenerate n _ (ChartCore.matrix_isAlt _ two) hn') two
    _ _ (BlockCoordinates.cardinality n hd) (BlockCoordinates.cardinality n hD)

end Nonadditivity.NonadditiveRestriction
