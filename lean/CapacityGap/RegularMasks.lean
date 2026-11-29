import CapacityGap.MaskCounts
import CapacityGap.PhysicalSprinkling
import CapacityGap.SchurRectangle

/-! The proportion of exceptional blocks is controlled by one-block
Bernoulli variances, even when the number of channel uses is unbounded. -/
noncomputable section
namespace Nonadditivity.RegularMasks
open MaskDerivative MaskCounts PhysicalSprinkling SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

def flip (b : Mask) : Mask := fun i => !(b i)
def query (b c : Mask) := flip (joinMask b c)
def added (b c : Mask) := flip (joinMask b (flip c))

theorem complement (f : Mask → ℝ) (v : ℝ) : mean (fun b => f (flip b)) v = mean f (1-v) := by
  let E : Mask ≃ Mask := ⟨flip,flip,fun b => by funext i; simp [flip],fun b => by funext i; simp [flip]⟩
  unfold mean
  rw [← E.sum_comp (fun b => (∏ i,bit v (b i))*f (flip b))]
  apply Finset.sum_congr rfl
  intro b _
  change (∏ i,bit v (!(b i))) * f (flip (flip b)) = _
  rw [show flip (flip b)=b by funext i; simp [flip]]
  congr 1
  apply prod_congr rfl
  intro i _
  cases h : b i <;> simp [bit]

theorem query_law (f : Mask → ℝ) (l t : ℝ) :
    mean (fun b => mean (fun c => f (query b c)) t) l = mean f ((1-l)*(1-t)) := by
  change mean (fun b => mean (fun c => (fun z => f (flip z)) (fun i => b i || c i)) t) l = _
  rw [mean_union (fun z => f (flip z)) l t,complement]
  congr 1
  ring

theorem added_law (f : Mask → ℝ) (l t : ℝ) :
    mean (fun b => mean (fun c => f (added b c)) t) l = mean f ((1-l)*t) := by
  have inner (b : Mask) : mean (fun c => f (added b c)) t = mean (fun c => f (query b c)) (1-t) :=
    complement (fun c => f (query b c)) t
  simp_rw [inner]
  rw [query_law]
  congr 1
  ring

def color (b c : Mask) : Fin m → Fin 4 := fun i => if b i then 0 else if c i then 1 else 2

theorem positions_query (b c : Mask) : SchurRectangle.positions (color b c) 2 = sites (query b c) := by
  ext i
  cases h : b i <;> cases hc : c i <;> simp [color,SchurRectangle.positions,sites,query,flip,joinMask,h,hc]

theorem positions_added (b c : Mask) : SchurRectangle.positions (color b c) 1 = sites (added b c) := by
  ext i
  cases h : b i <;> cases hc : c i <;> simp [color,SchurRectangle.positions,sites,added,flip,joinMask,h,hc]

theorem counts (b c : Mask) (C : Finset (Fin m)) (sub : sites b ⊆ C) :
    count (query b c)-((C.card-(sites b).card:ℕ):ℝ) ≤ count (query (bits C) c) ∧
      count (added (bits C) c) ≤ count (added b c) := by
  have incl : sites (query (bits C) c) ⊆ sites (query b c) := by
    intro i hi
    simp [query,sites,flip,joinMask,bits] at hi ⊢
    exact ⟨Bool.eq_false_iff.mpr (fun hb => hi.1 (sub (by simp [sites,hb]))),hi.2⟩
  have lost : sites (query b c) \ sites (query (bits C) c) ⊆ C \ sites b := by
    intro i hi
    simp [query,sites,flip,joinMask,bits] at hi ⊢
    grind
  have inc : sites (added (bits C) c) ⊆ sites (added b c) := by
    intro i hi
    simp [added,sites,flip,joinMask,bits] at hi ⊢
    exact ⟨Bool.eq_false_iff.mpr (fun hb => hi.1 (sub (by simp [sites,hb]))),hi.2⟩
  have h := card_le_card lost
  rw [card_sdiff_of_subset incl,card_sdiff_of_subset sub] at h
  simp only [count_eq_card]
  change ((sites (query b c)).card:ℝ)-_ ≤ (sites (query (bits C) c)).card ∧
    ((sites (added (bits C) c)).card:ℝ) ≤ (sites (added b c)).card
  constructor
  · have h' : (sites (query b c)).card ≤ (sites (query (bits C) c)).card+(C.card-(sites b).card) := by omega
    have real : ((sites (query b c)).card:ℝ) ≤ (sites (query (bits C) c)).card+((C.card-(sites b).card:ℕ):ℝ) := by exact_mod_cast h'
    linarith only [real]
  · exact_mod_cast card_le_card inc

def joint (l t : ℝ) (f : Mask → Mask → ℝ) := mean (fun b => mean (f b) t) l

private theorem mono {v : ℝ} (hv : v∈Set.Icc 0 1) {f g : Mask → ℝ} (h : ∀ b, f b≤g b) :
    mean f v≤mean g v :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (prod_nonneg fun i _ => by
    cases b i <;> simp [bit,hv.1,sub_nonneg.mpr hv.2])

private theorem add_mean (v : ℝ) (f g : Mask → ℝ) : mean (fun b => f b+g b) v=mean f v+mean g v := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

/-- At fixed prime, both widths may be taken proportional to m. The
exceptional-block fraction is then O(1/m), independent of the blocklength. -/
theorem exceptional_rate {p r : ℕ} (core : Mask → Finset (Fin m))
    (hC : ∀ b, sites b ⊆ core b) (hsize : ∀ b, (core b).card-(sites b).card ≤ r)
    (l t aQ aU : ℝ) (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1)
    (hq : 0<aQ) (hu : 0<aU) (hL : 0<Real.log (p:ℝ))
    (qroom : (48:ℝ)/100*m+r+aQ ≤ (m:ℝ)*((1-l)*(1-t)))
    (uroom : ((m:ℝ)*((1-l)*t)+aU)*Real.log p ≤ (78:ℝ)/10*m) :
    let q := (1-l)*(1-t)
    let u := (1-l)*t
    joint l t (fun b c => if color (bits (core b)) c ∈ SchurRectangle.regular p m then 0 else 1) ≤
      (m:ℝ)*q*(1-q)/aQ^2+(m:ℝ)*u*(1-u)/aU^2 := by
  classical
  let q := (1-l)*(1-t)
  let u := (1-l)*t
  let Q (b : Mask) : ℝ := if aQ ≤ |count b-(m:ℝ)*q| then 1 else 0
  let U (b : Mask) : ℝ := if aU ≤ |count b-(m:ℝ)*u| then 1 else 0
  have qpos : q∈Set.Icc 0 1 := ⟨mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr ht.2),
    mul_le_one₀ (by linarith only [hl.1]) (sub_nonneg.mpr ht.2) (by linarith only [ht.1])⟩
  have upos : u∈Set.Icc 0 1 := ⟨mul_nonneg (sub_nonneg.mpr hl.2) ht.1,
    mul_le_one₀ (by linarith only [hl.1]) ht.1 ht.2⟩
  have mask (b c : Mask) : (if color (bits (core b)) c ∈ SchurRectangle.regular p m then (0:ℝ) else 1) ≤
      Q (query b c)+U (added b c) := by
    have qn : 0≤Q (query b c) := by dsimp [Q]; split <;> norm_num
    have un : 0≤U (added b c) := by dsimp [U]; split <;> norm_num
    by_cases qr : aQ ≤ |count (query b c)-(m:ℝ)*q|
    · rw [show Q (query b c)=1 by simp [Q,qr]]
      split <;> linarith
    by_cases ur : aU ≤ |count (added b c)-(m:ℝ)*u|
    · rw [show U (added b c)=1 by simp [U,ur]]
      split <;> linarith
    have lo := (abs_lt.mp (lt_of_not_ge qr)).1
    have hi := (abs_lt.mp (lt_of_not_ge ur)).2
    have h := counts b c (core b) (hC b)
    have rc : (((core b).card-(sites b).card:ℕ):ℝ) ≤ r := by exact_mod_cast hsize b
    change (48:ℝ)/100*m+r+aQ ≤ (m:ℝ)*q at qroom
    change ((m:ℝ)*u+aU)*Real.log p ≤ _ at uroom
    have qgood : (48:ℝ)/100*m ≤ count (query (bits (core b)) c) := by linarith only [h.1,lo,rc,qroom]
    have ugood : count (added (bits (core b)) c)*Real.log p ≤ (78:ℝ)/10*m :=
      (mul_le_mul_of_nonneg_right (by linarith only [h.2,hi]) hL.le).trans uroom
    have good : color (bits (core b)) c ∈ SchurRectangle.regular p m := by
      apply Finset.mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [positions_query,positions_added]
      simpa only [count_eq_card,sites] using And.intro qgood ugood
    rw [if_pos good]
    linarith
  have estimate := mono hl fun b => mono ht (mask b)
  have add (b : Mask) := add_mean t (fun c => Q (query b c)) (fun c => U (added b c))
  simp_rw [add] at estimate
  rw [add_mean,query_law,added_law] at estimate
  have tailQ := (le_div_iff₀ (sq_pos_of_pos hq)).mpr ((mul_comm _ _).trans_le (MaskCounts.tail (m:=m) qpos hq))
  have tailU := (le_div_iff₀ (sq_pos_of_pos hu)).mpr ((mul_comm _ _).trans_le (MaskCounts.tail (m:=m) upos hu))
  exact estimate.trans (add_le_add tailQ tailU)

end Nonadditivity.RegularMasks
