import CapacityGap.LocalChart
import Nonadditivity.ChannelReindex

/-! The finite physical chart in the index types of the strict-shortfall challenge. -/
noncomputable section
namespace Nonadditivity.ChartPresentation
open Entropy Channels LocalChart
open scoped Matrix Classical

/-- Reindex both rows and columns of a unitary by the same equivalence. -/
def relabel {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    (u : d ≃ e) (A : unitary (Matrix d d ℂ)) : unitary (Matrix e e ℂ) :=
  ⟨Matrix.reindex u u (A : Matrix d d ℂ),by
    apply Unitary.mem_iff.mpr
    change ((A:Matrix d d ℂ).submatrix u.symm u.symm)ᴴ * (A:Matrix d d ℂ).submatrix u.symm u.symm = 1 ∧
      (A:Matrix d d ℂ).submatrix u.symm u.symm * ((A:Matrix d d ℂ).submatrix u.symm u.symm)ᴴ=1
    have a : (A:Matrix d d ℂ)ᴴ*A=1 := Unitary.coe_star_mul_self A
    have b : (A:Matrix d d ℂ)*(A:Matrix d d ℂ)ᴴ=1 := Unitary.coe_mul_star_self A
    simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,a,b,Matrix.submatrix_one_equiv,and_self]⟩

/-- Uniform random-unitary outputs intertwine exactly under independent
relabelings of the Hilbert basis and of the random displacement word. -/
theorem uniform_relabel {d e G H : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype G] [Nonempty G] [Fintype H] [Nonempty H] (u : d ≃ e) (f : G ≃ H)
    (A : G → unitary (Matrix d d ℂ)) (B : H → unitary (Matrix e e ℂ))
    (h : ∀ y : H, (B y : Matrix e e ℂ) = Matrix.reindex u u (A (f.symm y) : Matrix d d ℂ))
    (ρ : DensityMatrix d) :
    (KrausChannel.uniformUnitary B).output (ρ.reindex u) =
      ((KrausChannel.uniformUnitary A).output ρ).reindex u := by
  let T := KrausChannel.uniformUnitary A
  let R := T.reindex u u
  let V := KrausChannel.uniformUnitary B
  have card := Fintype.card_congr f
  have kraus (y : H) : V.kraus y = R.kraus (f.symm y) := by
    change (Real.sqrt (1/(Fintype.card H:ℝ)):ℂ) • (B y : Matrix e e ℂ) =
      ((Real.sqrt (1/(Fintype.card G:ℝ)):ℂ) • (A (f.symm y) : Matrix d d ℂ)).submatrix u.symm u.symm
    rw [card,h]
    rfl
  apply DensityMatrix.ext
  exact (KrausChannel.map_eq_of_kraus_equiv R V f kraus _).trans (T.reindex_map u u ρ.matrix)

def reshape (D : Type*) (n m : ℕ) : (Fin (n*m) → D) ≃ (Fin n → Fin m → D) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv x := funext fun i => congrArg x (finProdFinEquiv.apply_symm_apply i)
  right_inv x := by ext i j; simp only [Equiv.symm_apply_apply]

theorem weight {n m : ℕ} (l : ℝ) (b : Fin (n*m) → Bool) :
    Tilt.maskMass l b = ∏ j, ∏ i, if reshape Bool n m b j i then l else 1-l := by
  let f (i : Fin (n*m)) := if b i then l else 1-l
  change (∏ i, f i) = ∏ j, ∏ i, f (finProdFinEquiv (j,i))
  rw [←finProdFinEquiv.prod_comp f,Fintype.prod_prod_type]

variable {p g : ℕ} [Fact p.Prime] (A : Chart p g)
local notation "m" => (2*g^2)
local notation "V" => (Fin m → ZMod p)
local notation "D" => Fin (p^(m/2))

def basis : A.R ≃ D := Fintype.equivFinOfCardEq (by simpa using A.dimension)

def blockBasis (n : ℕ) : (Fin n → A.R) ≃ (Fin n → D) := Equiv.piCongrRight fun _ => basis A

def unitaries : V → unitary (Matrix D D ℂ) := fun y => relabel (basis A)
  ((SprinklingChart.system (ChartCore.matrix A.J).toBilin' (ChartCore.matrix_isAlt A.J A.two_ne_zero)
    A.regular_form A.two_ne_zero A.physical A.cardinality).U y)

def blockUnitaries (n : ℕ) (x : Fin n → V) : unitary (Matrix (Fin n → D) (Fin n → D) ℂ) :=
  relabel (blockBasis A n) ((A.system n).U ((BlockCoordinates.blocks n m).symm x))

theorem tensor_entries (n : ℕ) (y : Fin n → V) (a b : Fin n → D) :
    (blockUnitaries A n y : Matrix _ _ ℂ) a b = ∏ j, (unitaries A (y j) : Matrix D D ℂ) (a j) (b j) := by
  change ((A.system n).U ((BlockCoordinates.blocks n m).symm y) : Matrix _ _ ℂ)
    ((blockBasis A n).symm a) ((blockBasis A n).symm b) = _
  have eq := SprinklingChart.displacement_blocks (ChartCore.matrix A.J).toBilin' (ChartCore.matrix_isAlt A.J A.two_ne_zero)
    A.regular_form A.two_ne_zero A.physical A.cardinality n ((BlockCoordinates.blocks n m).symm y)
  simp only [LinearEquiv.apply_symm_apply] at eq
  exact congrArg (fun M : Matrix (Fin n → A.R) (Fin n → A.R) ℂ =>
    M ((blockBasis A n).symm a) ((blockBasis A n).symm b)) eq

theorem projective :
    (unitaries A 0 : Matrix D D ℂ) = 1 ∧
    (∀ y : V, y ≠ 0 → (unitaries A y : Matrix D D ℂ).trace=0) ∧
    ∀ y z : V, ∃ c : ℂ, Complex.normSq c=1 ∧
      (unitaries A y : Matrix D D ℂ)*(unitaries A z : Matrix D D ℂ)=c • (unitaries A (y+z) : Matrix D D ℂ) := by
  let F := (ChartCore.matrix A.J).toBilin'
  let S := SprinklingChart.system F (ChartCore.matrix_isAlt A.J A.two_ne_zero) A.regular_form A.two_ne_zero A.physical A.cardinality
  let e := basis A
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  have hU (y : V) : (unitaries A y : Matrix D D ℂ) = E (S.U y) := rfl
  have src (y : V) : (S.U y : Matrix A.R A.R ℂ) = A.physical.W (-DualMask.dual F A.regular_form y) := rfl
  constructor
  · rw [hU,src,map_zero,neg_zero,A.physical.zero,map_one]
  constructor
  · intro y hy
    have htr := Matrix.trace_map E (S.U y)
    rw [hU,htr,src,A.physical.trace,if_neg]
    simpa only [neg_eq_zero,map_eq_zero_iff _ (DualMask.dual F A.regular_form).injective] using hy
  · intro y z
    obtain ⟨c,hc,h⟩ := S.mul y z
    exact ⟨c,hc,by simp only [hU,←map_mul,h,map_smul]⟩

theorem transported_output (n : ℕ) (b : Fin (n*m) → Bool) (ρ : DensityMatrix (Fin n → A.R)) :
    (KrausChannel.uniformUnitary (fun y : Fin n → V => blockUnitaries A n
      (fun j i => if reshape Bool n m b j i then 0 else y j i))).output (ρ.reindex (blockBasis A n)) =
      (Collision.coreState (A.system n).U ρ (Collision.trueSites b)).reindex (blockBasis A n) := by
  let E := BlockCoordinates.blocks (p:=p) n m
  have bits : (fun i => decide (i ∈ Collision.trueSites b)) = b := by
    funext i; cases hi : b i <;> simp [Collision.trueSites,hi]
  unfold Collision.coreState MaskAction.conditionalChannel
  rw [bits]
  apply uniform_relabel (blockBasis A n) E.toEquiv
  intro y
  have er : E.symm (fun j i => if reshape Bool n m b j i then 0 else y j i) = MaskAction.erase b (E.symm y) := by
    apply E.injective
    rw [E.apply_symm_apply]
    ext j i
    change (if b (finProdFinEquiv (j,i)) then 0 else y j i) = (if b (finProdFinEquiv (j,i)) then 0 else E.symm y (finProdFinEquiv (j,i)))
    have hval : E.symm y (finProdFinEquiv (j,i)) = y j i := congrFun (congrFun (E.apply_symm_apply y) j) i
    rw [hval]
  exact congrArg (fun v => Matrix.reindex (blockBasis A n) (blockBasis A n)
    ((A.system n).U v : Matrix (Fin n → A.R) (Fin n → A.R) ℂ)) er

/-- One finite family on Fin(p^(m/2)) satisfies the physical shortfall for
all states and lengths, with literal tensor products in every matrix entry. -/
theorem all_powers (l B ε : ℝ) (short : A.shortfall l B ε) (n : ℕ) (ρ : DensityMatrix (Fin (n+1) → D)) :
    (∑ b : Fin (n+1) → Fin m → Bool, (∏ j, ∏ i, if b j i then l else 1-l) *
      (Real.log (Fintype.card (Fin (n+1) → D)) -
      ((KrausChannel.uniformUnitary (fun y : Fin (n+1) → V =>
        blockUnitaries A (n+1) (fun j i => if b j i then 0 else y j i))).output ρ).vonNeumann)) ≤
      (((n+1)*m:ℕ):ℝ)*(B-ε) := by
  let u := blockBasis A (n+1)
  let σ := ρ.reindex u.symm
  have recover : σ.reindex u = ρ := by
    apply DensityMatrix.ext
    ext i j : 1
    simp [σ,DensityMatrix.reindex,Matrix.reindex_apply]
  let f := fun b : Fin (n+1) → Fin m → Bool => (∏ j, ∏ i, if b j i then l else 1-l) *
    (Real.log (Fintype.card (Fin (n+1) → D)) -
      ((KrausChannel.uniformUnitary (fun y : Fin (n+1) → V =>
        blockUnitaries A (n+1) (fun j i => if b j i then 0 else y j i))).output ρ).vonNeumann)
  change (∑ b,f b) ≤ _
  rw [←(reshape Bool (n+1) m).sum_comp f]
  apply le_trans (le_of_eq ?_) (short n σ)
  change _ = ∑ b, _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [f]
  rw [←weight,←Fintype.card_congr u,←recover,transported_output,DensityMatrix.reindex_entropy]


end Nonadditivity.ChartPresentation
namespace Nonadditivity.ChartPresentation
open Entropy Channels LocalChart
open scoped Matrix Classical
variable {p g : ℕ} [Fact p.Prime] (A : Chart p g)

/-- Explicit implication to the frozen strict-shortfall challenge, including its
prime, Hilbert-space index, physical trace constraints, and all-block quantifiers. -/
theorem frozen_witness (hg : 0 < g) (big : 2000 ≤ Real.log (p:ℝ)) (ε : ℝ) (he : 0 < ε)
    (short : let h := (Nat.sqrt p:ℝ)
      let u := ((p:ℝ)-h)/(h*((p:ℝ)-1))
      let v := ((p:ℝ)-h)/((p:ℝ)+h^2-2*h)
      A.shortfall v (v*Real.log ((p:ℝ)/h)-Real.log (1+((p:ℝ)-1)*u^2)/2) ε) :
    ∃ p : ℕ, ∃ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∃ m : ℕ, 0 < m ∧ Even m ∧ 2000 ≤ Real.log (p : ℝ) ∧
      let d := Fin (p ^ (m/2))
      let V := Fin m → ZMod p
      let h := (Nat.sqrt p : ℝ)
      let u := ((p:ℝ)-h) / (h*((p:ℝ)-1))
      let v := ((p:ℝ)-h) / ((p:ℝ)+h^2-2*h)
      let B := v*Real.log ((p:ℝ)/h) - Real.log (1+((p:ℝ)-1)*u^2)/2
      ∃ U : V → unitary (Matrix d d ℂ),
        (U 0 : Matrix d d ℂ) = 1 ∧
        (∀ x : V, x ≠ 0 → (U x : Matrix d d ℂ).trace = 0) ∧
        (∀ x y : V, ∃ c : ℂ, Complex.normSq c = 1 ∧
          (U x : Matrix d d ℂ) * U y = c • (U (x+y) : Matrix d d ℂ)) ∧
        ∃ ε : ℝ, 0 < ε ∧
        ∀ n : ℕ,
          let D := Fin (n+1) → d
          let X := Fin (n+1) → V
          ∃ A : X → unitary (Matrix D D ℂ),
            (∀ x a b, (A x : Matrix D D ℂ) a b = ∏ j, (U (x j) : Matrix d d ℂ) (a j) (b j)) ∧
            ∀ ρ : DensityMatrix D,
              (∑ b : Fin (n+1) → Fin m → Bool,
                (∏ j, ∏ i, if b j i then v else 1-v) *
                (Real.log (Fintype.card D) -
                  ((KrausChannel.uniformUnitary (fun y : X =>
                    A (fun j i => if b j i then 0 else y j i))).output ρ).vonNeumann)) ≤
              ((n+1)*m : ℕ) * (B-ε) := by
  refine ⟨p,Fact.out,2*g^2,by positivity,even_two_mul _,big,unitaries A,
    (projective A).1,(projective A).2.1,(projective A).2.2,ε,he,?_⟩
  intro n
  refine ⟨blockUnitaries A (n+1),tensor_entries A (n+1),fun ρ => ?_⟩
  exact all_powers A _ _ ε short n ρ

end Nonadditivity.ChartPresentation
