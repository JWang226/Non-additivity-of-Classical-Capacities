import CapacityGap.BellReadout
import CapacityGap.MaskAction

/-! The physical draws themselves induce the uniform difference law in the Bell readout. -/
noncomputable section
namespace Nonadditivity.BellDraw
open Finset
open scoped Classical
variable {p h m : ℕ} [NeZero p]

private theorem site (hh : 0<h) (b : Bool) (H : Finset (ZMod p)) (e : Fin h ≃ ↥H) (v : ZMod p) :
    (∑ k : ZMod p × Fin h, if (if b then 0 else k.1)-(e k.2).val=v then (p:ℝ)⁻¹*(h:ℝ)⁻¹ else 0) =
      Bell.uniformOn (if b then H.map (Equiv.neg (ZMod p)).toEmbedding else univ) v := by
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h' : (h:ℝ)≠0 := Nat.cast_ne_zero.mpr hh.ne'
  have hc : H.card=h := by simpa using (Fintype.card_congr e).symm
  rw [Fintype.sum_prod_type]
  cases b with
  | false =>
    rw [sum_comm]
    simp [sub_eq_iff_eq_add,Bell.uniformOn,ZMod.card,h',mul_left_comm]
  | true =>
    simp only [if_true,zero_sub,neg_eq_iff_eq_neg]
    rw [e.sum_comp (fun y : ↥H => if y.val = -v then (p:ℝ)⁻¹*(h:ℝ)⁻¹ else 0)]
    have mem : v ∈ H.map (Equiv.neg _).toEmbedding ↔ -v∈H := by simp
    rw [Finset.sum_coe_sort H (fun u => if u = -v then (p:ℝ)⁻¹*(h:ℝ)⁻¹ else 0)]
    simp only [sum_ite_eq',sum_const,card_univ,ZMod.card,nsmul_eq_mul,Bell.uniformOn,card_map,hc,mem]
    by_cases z : -v∈H <;> simp [z,hp]

def draw {H : Fin m → Finset (ZMod p)} (e : ∀ i, Fin h ≃ ↥(H i)) (r : Fin m → Fin h) : Fin m → ZMod p := fun i => (e i (r i)).val

theorem law (hh : 0<h) (b : Fin m → Bool) (H : Fin m → Finset (ZMod p)) (e : ∀ i,Fin h ≃ ↥(H i))
    (v : Fin m → ZMod p) :
    (∑ y : Fin m → ZMod p, ∑ r : Fin m → Fin h,
      if MaskAction.erase b y-draw e r=v then ((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹ else 0) =
      Bell.uniformOn (BellReadout.noiseSupport (fun i => (H i).map (Equiv.neg _).toEmbedding) b) v := by
  let T (i : Fin m) (k : ZMod p×Fin h) := if (if b i then 0 else k.1)-(e i k.2).val=v i then (p:ℝ)⁻¹*(h:ℝ)⁻¹ else 0
  let E := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => ZMod p) (fun _ => Fin h)
  rw [←Fintype.sum_prod_type' (fun y r => if MaskAction.erase b y-draw e r=v then ((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹ else 0)]
  rw [←E.sum_comp]
  have point (k : Fin m → ZMod p×Fin h) :
      (if MaskAction.erase b (E k).1-draw e (E k).2=v then ((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹ else 0)=∏ i,T i (k i) := by
    simp only [T,Fintype.prod_ite_zero,funext_iff,Pi.sub_apply,MaskAction.erase,draw,E,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,inv_pow]
    rfl
  simp_rw [point]
  rw [←Fintype.prod_sum]
  have hs (i) : (∑ k,T i k)=Bell.uniformOn (if b i then (H i).map (Equiv.neg _).toEmbedding else univ) (v i) :=
    site hh (b i) (H i) (e i) (v i)
  simp_rw [hs]
  simp only [Bell.uniformOn,BellReadout.noiseSupport,Fintype.prod_ite_zero,Fintype.mem_piFinset,
    Fintype.card_piFinset,Nat.cast_prod,Finset.prod_inv_distrib]

theorem expectation (hh : 0<h) (b : Fin m → Bool) (H : Fin m → Finset (ZMod p)) (e : ∀ i,Fin h ≃ ↥(H i))
    (a : Fin m → ZMod p) (f : (Fin m → ZMod p) → ℂ) :
    (∑ y : Fin m → ZMod p, ∑ r : Fin m → Fin h, (((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹:ℝ) *
      f (a+MaskAction.erase b y-draw e r)) =
    ∑ w, (Bell.uniformOn (BellReadout.noiseSupport (fun i => (H i).map (Equiv.neg _).toEmbedding) b) (w-a):ℂ)*f w := by
  let c : ℝ := ((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹
  let z (y r) := MaskAction.erase b y-draw e r
  let F (u : Fin m → ZMod p) := f (a+u)
  have tie (y r) : a+MaskAction.erase b y-draw e r=a+z y r := by dsimp [z]; abel
  simp_rw [tie]
  change (∑ y,∑ r,(c:ℂ)*F (z y r))=_
  rw [←Equiv.sum_comp (Equiv.addLeft a) (fun w => (Bell.uniformOn (BellReadout.noiseSupport (fun i => (H i).map (Equiv.neg _).toEmbedding) b) (w-a):ℂ)*f w)]
  simp only [Equiv.coe_addLeft,add_sub_cancel_left]
  simp_rw [←law hh b H e]
  push_cast
  simp only [Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp [F,z,c,apply_ite,ite_mul]

end Nonadditivity.BellDraw
