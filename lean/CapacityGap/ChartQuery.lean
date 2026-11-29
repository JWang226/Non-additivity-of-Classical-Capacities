import CapacityGap.AxisReadout
import CapacityGap.AxisBlocks
import CapacityGap.MeanAcceptance

/-! A single physical cyclic-coordinate test used against every enlarged mask. -/
noncomputable section
namespace Nonadditivity.ChartQuery
open QIT Channels Entropy FourierRecord CoreTensor ChartRecord
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)
    (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (hd : Fintype.card V=Fintype.card R*Fintype.card R)

include ha hn h₂ hd in
/-- Choose the normalized test effects using the original coordinate and
the original density only. Every additional retained subspace and every
square-root record for its actual enlarged state use these same effects. -/
theorem supported_tests (a : DensityMatrix (M×R)) (v : V) (hv : v ≠ 0)
    (P : CMatrix (M×R)) (h0 : 0 ≤ P) (h1 : P ≤ 1) (k : ℝ) (hk : 0 < k)
    (hfix : (retained B X ha (Submodule.span (ZMod p) {v})).map P=P)
    (hpack : (full B X ha).map P ≤ k • 1) :
    let line := Submodule.span (ZMod p) {v}
    let old := (retained B X ha line).output a
    ∃ A : ZMod p → CMatrix (M×M),
      (∀ s,0 ≤ A s ∧ A s ≤ 1) ∧ (∑ s,A s) ≤ ((p:ℝ)*k) • 1 ∧
      ∀ (U : Submodule (ZMod p) V), v∉U →
      let b := (retained B X ha U).output a
      let α := (retained B X ha (U⊔line)).output a
      ((α.matrix*P).trace=(old.matrix*P).trace) ∧
      ∀ (C : U → CMatrix M),
      (∑ u,C u ⊗ₖ X.W u.val)=((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b →
      k*(∑ w,mass (Flagged.bellAmplitude (C w))*((ket (Flagged.bellAmplitude (C w))).matrix*
        A (B v w.val)).trace.re)=(P*CFC.sqrt b.matrix*P*CFC.sqrt b.matrix).trace.re := by
  let line := Submodule.span (ZMod p) {v}
  have hmem : P ∈ ChartFourier.algebra B X line := by
    rw [←hfix,retained_map]
    exact ResidualTwirl.twirl_mem B X line ha hn h₂ hd _
  obtain ⟨E,hE,he⟩ := AxisBlocks.effect_blocks B X ha v hv P hmem h0 h1
  let H := (p:ℝ)*k
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hH : 0<H := mul_pos hp hk
  have ee := AxisBlocks.packing B X ha v hv hn h₂ hd P E k hE hpack
  have tests := ShiftTests.shift_test_packing E H hH (fun x => (he x).1) (fun x => (he x).2) ee
  refine ⟨fun s => H⁻¹ • ShiftTests.shiftTest E s,tests.1,tests.2,?_⟩
  intro U hU
  have h₁ := retained_expectation B X ha line (U⊔line) le_sup_right h₂ a.matrix P hmem
  have h₀ := retained_expectation B X ha line line le_rfl h₂ a.matrix P hmem
  refine ⟨h₁.trans h₀.symm,?_⟩
  intro C hC
  have h := AxisReadout.normalized B X ha U v h₂ hU _ C E hC
    (fun x => (Matrix.nonneg_iff_posSemidef.mp (he x).1).isHermitian) P hE H hH
  dsimp only [H] at h
  exact (mul_left_cancel₀ hp.ne') ((mul_assoc _ _ _).symm.trans h)

end Nonadditivity.ChartQuery
