import CapacityGap.Flagged
import Nonadditivity.RegularizedHolevo
import Nonadditivity.HolevoTensorSuperadditivity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! The Kraus matrices of actual positive tensor powers, expressed in
the coordinate-function ordering used by the physical mask estimates. -/
noncomputable section
namespace Nonadditivity.TensorFlags
open Channels Entropy RegularizedHolevo
open scoped Matrix Kronecker
universe u

def tuple (α : Type u) : (n : ℕ) → PositiveTensorIndex α n ≃ (Fin (n+1) → α)
  | 0 => ⟨fun x _ => x, fun v => v 0, fun _ => rfl, fun v => funext (fun i => congrArg v ((Fin.eq_zero i).symm))⟩
  | n+1 => ((tuple α n).prodCongr (Equiv.refl α)).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n+1+1) => α)))

theorem tuple_castSucc {α : Type*} (n : ℕ) (x : PositiveTensorIndex α n) (z : α) (i : Fin (n+1)) :
    tuple α (n+1) (x,z) i.castSucc = tuple α n x i := Fin.snoc_castSucc (α:=fun _ => α) z (tuple α n x) i

theorem tuple_last {α : Type*} (n : ℕ) (x : PositiveTensorIndex α n) (z : α) :
    tuple α (n+1) (x,z) (Fin.last (n+1)) = z := Fin.snoc_last (α:=fun _ => α) z (tuple α n x)

theorem tensor_kraus {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
    (T : KrausChannel a b c) (n : ℕ) (k : PositiveTensorIndex c n) (i : PositiveTensorIndex b n)
    (j : PositiveTensorIndex a n) :
    (positiveTensorPower T n).kraus k i j =
      ∏ x, T.kraus (tuple c n k x) (tuple b n i x) (tuple a n j x) := by
  induction n with
  | zero => simp [tuple]
  | succ n ih =>
    rcases k with ⟨k,t⟩
    rcases i with ⟨i,r⟩
    rcases j with ⟨j,s⟩
    change (positiveTensorPower T n).kraus k i j*T.kraus t r s = _
    rw [Fin.prod_univ_castSucc]
    simp_rw [tuple_castSucc,tuple_last,ih]

/-- Regroup the flag string and quantum coordinates of the physical output. -/
def regroup (a b : Type*) (n : ℕ) : PositiveTensorIndex (a×b) n ≃ (Fin (n+1) → a) × (Fin (n+1) → b) :=
  (tuple (a×b) n).trans (Equiv.arrowProdEquivProdArrow (Fin (n+1)) (fun _ => a) (fun _ => b))

theorem flagged_kraus {F d K : Type*} [Fintype d] [DecidableEq d] [Fintype K]
    [Fintype F] [DecidableEq F] (w : K → ℝ) (hw : ∀ k,0≤w k) (hs : ∑ k,w k=1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) (k : K) (f : F) (x y : d) :
    (Flagged.channel w hw hs U flag).kraus k (f,x) y =
      if flag k=f then (Real.sqrt (w k):ℂ)*(U k : Matrix d d ℂ) x y else 0 := by
  simp [Flagged.channel, Flagged.attach, Channels.KrausChannel.randomUnitary, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Channels.selector, Prod.mk.injEq, eq_comm, Matrix.smul_apply]
  all_goals split <;> simp_all

/-- The actual n+1 use flagged channel is a single flagged channel with
product sampling and tensor-product unitaries, up to basis and environment
permutations. All map equalities apply to arbitrary joint input matrices. -/
theorem power_map {F d K : Type*} [Fintype d] [DecidableEq d] [Fintype K]
    [Fintype F] [DecidableEq F] (w : K → ℝ) (hw : ∀ k,0≤w k) (hs : ∑ k,w k=1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) (n : ℕ)
    (A : (Fin (n+1) → K) → unitary (Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ))
    (tensor : ∀ (k : Fin (n+1) → K) (x y : Fin (n+1) → d), (A k : Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ) x y = ∏ j,(U (k j) : Matrix d d ℂ) (x j) (y j)) :
    let T := (positiveTensorPower (Flagged.channel w hw hs U flag) n).reindex (tuple d n) (regroup F d n)
    let S := Flagged.independentChannel w hw hs flag id A
    ∀ X, T.map X = S.map X := by
  intro T S X
  apply (KrausChannel.map_eq_of_kraus_equiv T S (tuple K n) _ X).symm
  intro k
  ext ⟨b,x⟩ y : 1
  let t := (tuple K n).symm k
  let i := (regroup F d n).symm (b,x)
  let a := (tuple d n).symm y
  have qt (j : Fin (n+1)) : tuple K n t j = k j := by simp [t]
  have qa (j : Fin (n+1)) : tuple d n a j = y j := by simp [a]
  have qi (j : Fin (n+1)) : tuple (F×d) n i j = (b j,x j) := by
    change tuple (F×d) n ((tuple (F×d) n).symm (fun j => (b j,x j))) j = _
    simp
  change (Flagged.channel _ _ _ _ _).kraus k (b,x) y =
    (positiveTensorPower (Flagged.channel w hw hs U flag) n).kraus t i a
  rw [flagged_kraus,tensor_kraus]
  simp_rw [qi,qt,qa,flagged_kraus]
  change (if (fun j => flag (k j))=b then ((Real.sqrt (∏ j,w (k j)):ℝ):ℂ)*
    (A (fun j => k j) : Matrix _ _ ℂ) x y else 0) = _
  rw [Real.sqrt_prod _ (fun j _ => hw (k j)),Complex.ofReal_prod,tensor]
  simp only [Fintype.prod_ite_zero,Finset.prod_mul_distrib,funext_iff]

theorem power_holevo {F d K : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype K]
    [Fintype F] [DecidableEq F] [Nonempty F] (w : K → ℝ) (hw : ∀ k,0≤w k) (hs : ∑ k,w k=1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) (n : ℕ)
    (A : (Fin (n+1) → K) → unitary (Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ))
    (tensor : ∀ (k : Fin (n+1) → K) (x y : Fin (n+1) → d), (A k : Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ) x y = ∏ j,(U (k j) : Matrix d d ℂ) (x j) (y j)) :
    (positiveTensorPower (Flagged.channel w hw hs U flag) n).holevo =
      (Flagged.independentChannel w hw hs flag id A).holevo := by
  rw [← KrausChannel.holevo_reindex _ (tuple d n) (regroup F d n)]
  exact KrausChannel.holevo_eq_of_map_eq _ _ (power_map w hw hs U flag n A tensor)

end Nonadditivity.TensorFlags
