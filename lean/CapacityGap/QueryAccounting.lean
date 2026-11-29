import CapacityGap.PhysicalSprinkling
import CapacityGap.MaskCounts

/-! Unnormalized eligible-query accounting for the later sprinkling step. -/
noncomputable section
namespace Nonadditivity.QueryAccounting
open Finset MaskDerivative PhysicalSprinkling SprinkledMask MaskCounts
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

def average (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Mask → Fin m → ℝ) :=
  mean (fun b => mean (fun c => ∑ i, if joinMask (bits (C b)) c i then 0 else f b c i) t) l

theorem thinning (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Fin m → ℝ) :
    average C l t (fun b _ i => f b i) =
      (1-t)*mean (fun b => ∑ i, if i∈C b then 0 else f b i) l := by
  have old (i : Fin m) (a : ℝ) :
      mean (fun c : Mask => if c i then 0 else a) t = (1-t)*a := by
    have single := MaskCounts.one t i
    have mass := MaskCounts.normalized (m:=m) t
    let w (b : Mask) := ∏ j,bit t (b j)
    have eq (b : Mask) : w b*(if b i then 0 else a)=(w b-w b*indicator i b)*a := by
      cases h : b i <;> simp [h,indicator]
    change (∑ b,w b*(if b i then 0 else a)) = _
    simp only [eq,← Finset.sum_mul,Finset.sum_sub_distrib]
    change ((∑ b : Mask,∏ j,bit t (b j))-mean (indicator i) t)*a = _
    rw [mass,single]
  have inner (b : Mask) : mean (fun c => ∑ i, if joinMask (bits (C b)) c i then 0 else f b i) t =
      (1-t)*∑ i, if i∈C b then 0 else f b i := by
    unfold mean
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases inside : i∈C b
    · simp [bits,joinMask,inside]
    · simpa only [bits,joinMask,decide_eq_false inside,Bool.false_or,if_neg inside,mean] using old i (f b i)
  unfold average
  simp_rw [inner]
  let G (b : Mask) : ℝ := ∑ i, if i∈C b then 0 else f b i
  change (∑ b, (∏ i, bit l (b i))*((1-t)*G b)) = (1-t)*∑ b,(∏ i, bit l (b i))*G b
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem mass_lower (C : Mask → Finset (Fin m)) (r : ℕ) (ext : ∀ b, sites b ⊆ C b)
    (hr : ∀ b,(C b).card-(sites b).card≤r) (l t : ℝ) (hl : l∈Set.Icc 0 1) (ht : t≤1) :
    (1-t)*((m:ℝ)*(1-l)-(r:ℝ)) ≤ average C l t (fun _ _ _ => 1) := by
  rw [thinning C l t (fun _ _ => 1)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht)
  have each (b : Mask) : (m:ℝ)-count b-r ≤ ∑ i, if i∈C b then 0 else (1:ℝ) := by
    have h := hr b
    have sub := card_le_card (ext b)
    have h' : (C b).card≤(sites b).card+r := by omega
    have room := Finset.card_add_card_compl (C b)
    simp only [Fintype.card_fin] at room
    rw [count_eq_card]
    have q : (∑ i, if i∈C b then 0 else (1:ℝ))=((C b)ᶜ.card:ℝ) := by
      calc
        _ = ∑ i, if i∈(C b)ᶜ then (1:ℝ) else 0 := Finset.sum_congr rfl fun i _ => by
          by_cases hi : i∈C b <;> simp [hi]
        _ = _ := by rw [Finset.sum_boole]; simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [q]
    have q' : (m:ℝ)≤(sites b).card+(r:ℝ)+((C b)ᶜ.card:ℝ) := by
      exact_mod_cast (by omega : m≤(sites b).card+r+(C b)ᶜ.card)
    change (m:ℝ)-((sites b).card:ℝ)-(r:ℝ)≤_
    linarith only [q']
  let w (b : Mask) := ∏ i,bit l (b i)
  have positive (b : Mask) : 0≤w b := prod_nonneg fun i _ => by cases b i <;> simp [bit,hl.1,sub_nonneg.mpr hl.2]
  have avg := Finset.sum_le_sum (s:=univ) fun (b : Mask) _ => mul_le_mul_of_nonneg_left (each b) (positive b)
  have normal : ∑ b,w b=1 := MaskCounts.normalized l
  have avgcount : ∑ b,w b*count b=(m:ℝ)*l := MaskCounts.first l
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,normal,one_mul,avgcount] at avg
  change (m:ℝ)*(1-l)-(r:ℝ) ≤ ∑ b,w b*∑ i,if i∈C b then 0 else (1:ℝ)
  linarith only [avg]

theorem relative_entropy (P : System p m d) (ρ : Entropy.DensityMatrix d) (C : Mask → Finset (Fin m)) (l t : ℝ) :
    let b' := fun b c => joinMask (bits (C b)) c
    average C l t (fun b c i => Affinity.relativeEntropy (state P ρ (Function.update (b' b c) i true))
      (state P ρ (b' b c))) = (1-t)*deriv (sprinkled (deficit P ρ) (fun b => bits (C b)) l) t := by
  dsimp only
  rw [← EnlargedContact.eligible]
  unfold average
  congr 1
  funext b
  congr 1
  funext c
  apply Finset.sum_congr rfl
  intro i _
  cases h : joinMask (bits (C b)) c i <;> simp [h,eligible_identity]

theorem centered (C : Mask → Finset (Fin m)) (l t θ : ℝ) (D : Mask → Mask → Fin m → ℝ) :
    average C l t (fun b c i => D b c i-θ) =
      average C l t D-θ*average C l t (fun _ _ _ => 1) := by
  let q (b c : Mask) (i : Fin m) := joinMask (bits (C b)) c i
  have point (b c : Mask) (i : Fin m) :
      (if q b c i then 0 else D b c i-θ)=(if q b c i then 0 else D b c i)-
        θ*(if q b c i then 0 else 1) := by cases q b c i <;> simp
  let w (s : ℝ) (b : Mask) := ∏ i,bit s (b i)
  change (∑ b,w l b*∑ c,w t c*∑ i,if q b c i then 0 else D b c i-θ) =
    (∑ b,w l b*∑ c,w t c*∑ i,if q b c i then 0 else D b c i)-
    θ*(∑ b,w l b*∑ c,w t c*∑ i,if q b c i then 0 else (1:ℝ))
  simp_rw [point]
  simp only [Finset.sum_sub_distrib,mul_sub,← Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_left_comm θ]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem centered_bound (C : Mask → Finset (Fin m)) (r : ℕ) (ex : ∀ b,sites b⊆C b)
    (hr : ∀ b,(C b).card-(sites b).card≤r) (l t θ e L δ η : ℝ)
    (hl : l∈Set.Icc 0 1) (ht : 0<t) (ht1 : t≤1) (hθ : 0≤θ)
    (D : Mask → Mask → Fin m → ℝ)
    (upper : t*average C l t D ≤ (1-t)*((m:ℝ)*((1-l)*t*(θ+e)+4*(1-l)*t^2/l+δ+η)+(r:ℝ)*L)) :
    t*average C l t (fun b c i => D b c i-θ) ≤ (1-t)*((m:ℝ)*((1-l)*t*e+4*(1-l)*t^2/l+δ+η)+
      (r:ℝ)*(L+θ*t)) := by
  rw [centered]
  have q := mul_le_mul_of_nonneg_left (mass_lower C r ex hr l t hl ht1) (mul_nonneg ht.le hθ)
  nlinarith only [upper,q]

end Nonadditivity.QueryAccounting
