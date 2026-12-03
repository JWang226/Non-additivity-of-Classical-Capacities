import CapacityGap.DeterministicEntropyMoment
import CapacityGap.DeterministicChannels
import CapacityGap.DilationPowers

/-! Dilation-channel upper bound for heterogeneous Weyl blocks. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset PhysicalSprinkling BlockCoordinates
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]

omit [Fintype d] in
theorem tensor_one : Moment.blockTensor (fun _ : Fin n => (1 : Matrix d d ℂ)) = 1 := by
  classical
  ext a b
  simp only [Moment.blockTensor, Matrix.of_apply, Matrix.one_apply, prod_ite_zero]
  by_cases e : a = b
  · simp [e]
  · obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by simpa [funext_iff] using e
    simpa [e] using (show ∃ x, ¬a x = b x from ⟨j,hj⟩)

omit [DecidableEq d] [Fintype d] in
theorem tensor_adjoint (A : Fin n → Matrix d d ℂ) :
    (Moment.blockTensor A)ᴴ = Moment.blockTensor (fun i => (A i)ᴴ) := by
  ext i j
  simp [Moment.blockTensor, Matrix.conjTranspose_apply]

omit [DecidableEq d] [Fintype d] in
theorem tensor_scaled (c : Fin n → ℂ) (A : Fin n → Matrix d d ℂ) :
    Moment.blockTensor (fun i => c i • A i) = (∏ i, c i) • Moment.blockTensor A := by
  ext x y
  simp [Moment.blockTensor, Finset.prod_mul_distrib]

omit [DecidableEq d] in
theorem tensor_trace (A : Fin n → Matrix d d ℂ) :
    (Moment.blockTensor A).trace = ∏ i, (A i).trace := by
  simp only [Moment.blockTensor, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.prod_sum]

private def blockUnitary (U : Fin n → unitary (Matrix d d ℂ)) :
    unitary (Matrix (Fin n → d) (Fin n → d) ℂ) :=
  ⟨Moment.blockTensor (fun i => (U i).val), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, tensor_adjoint, BlockWeyl.tensor_mul]
    simpa only [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self] using
      (tensor_one (n := n) (d := d))⟩

theorem character_sum (v : Fin n → ZMod p) :
    ∏ i, ZMod.stdAddChar (v i) = ZMod.stdAddChar (∑ i, v i) := by
  have h (s : Finset (Fin n)) :
      ∏ i ∈ s, ZMod.stdAddChar (v i) = ZMod.stdAddChar (∑ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih, AddChar.map_add_eq_mul]
  exact h univ

/-- The product Weyl system, with independent local commutation forms and
the usual coordinate-wise dual displacement and phase action. -/
def productSystem (S : Fin n → System p m d) : System p (n*m) (Fin n → d) where
  U y := blockUnitary (fun i => (S i).U (blocks n m y i))
  W v := Moment.blockTensor (fun i => (S i).W (blocks n m v i))
  card := by
    by_cases hz : n = 0
    · simp [hz]
    · have hd := (S ⟨0, by omega⟩).card
      rw [Fintype.card_congr (blocks (p := p) n m).toEquiv]
      simp only [Fintype.card_fun, Fintype.card_fin] at hd ⊢
      rw [hd, ← pow_mul, ← pow_mul, Nat.mul_comm]
  orth v w := by
    rw [tensor_adjoint, BlockWeyl.tensor_mul, tensor_trace]
    simp_rw [fun i => (S i).orth]
    by_cases hvw : v = w
    · simp [hvw]
    · obtain ⟨j,hj⟩ : ∃ j, blocks n m v j ≠ blocks n m w j := by
        by_contra! q
        exact hvw ((blocks n m).injective (funext q))
      rw [if_neg hvw]
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  conj y v := by
    change (Moment.blockTensor _)ᴴ * Moment.blockTensor _ * Moment.blockTensor _ = _
    rw [tensor_adjoint, BlockWeyl.tensor_mul, BlockWeyl.tensor_mul]
    simp_rw [fun i => (S i).conj]
    rw [tensor_scaled, character_sum, SprinklingChart.dot_blocks]
  mul y z := by
    choose c hc heq using fun i => (S i).mul (blocks n m y i) (blocks n m z i)
    refine ⟨∏ i, c i, by simp [map_prod, hc], ?_⟩
    change Moment.blockTensor _ * Moment.blockTensor _ = _
    rw [BlockWeyl.tensor_mul]
    simp_rw [heq]
    rw [tensor_scaled]
    rfl

/-- Local good-form norm tests imply the dilation converse at any number of
blocks. Inputs in the Holevo ensemble can entangle every block. -/
theorem product_dilation_holevo [Nonempty d] (S : Fin n → System p m d)
    (hh : 0 < h) (hhp : h ≤ p) (radius : ℝ) :
    let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
    let w := fun v : Fin m → ZMod p => u ^ (univ.filter (fun i => v i ≠ 0)).card
    let B := fun j => ∑ v, (w v : ℂ) • ((S j).W v ⊗ₖ ((S j).W v)ᴴ)
    (∀ j, (B j).IsHermitian) → (∀ j, ‖B j‖ ≤ Real.exp radius) →
      (Dilation.partner hh (productSystem S).U).holevo ≤ (n : ℝ) * radius := by
  intro u w B herm good
  apply Dilation.partner_holevo hh hhp
  intro ρ
  let f (vs : Fin n → Fin m → ZMod p) :=
    (∏ j, w (vs j)) * Complex.normSq
      (ρ.matrix * Moment.blockTensor (fun j => (S j).W (vs j))).trace
  have eq : (∑ v, u ^ (univ.filter (fun i => v i ≠ 0)).card *
      Complex.normSq (ρ.matrix * (productSystem S).W v).trace) = ∑ vs, f vs := by
    simp_rw [LocalChart.radial_weight (n := n) (m := m) u]
    exact (blocks (p := p) n m).toEquiv.sum_comp f
  change _ ≤ _
  rw [eq]
  have bound := DeterministicEntropy.heterogeneous_good_moment (fun _ => w) (fun j => (S j).W)
    herm good ρ
  simpa only [Fintype.card_fin, Real.exp_nat_mul] using bound

end Nonadditivity.DeterministicCatalogue
