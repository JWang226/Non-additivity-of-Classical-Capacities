import CapacityGap.AlternatingMatrix
import CapacityGap.ListRecovery
import CapacityGap.Enumerator

/-! Uniform bounds on the nullities of all coordinate restrictions.
A pair of disjoint information sets within a single radical forces a unique
completion of their rectangular cross-block after the other entries are fixed. -/
noncomputable section
namespace Nonadditivity.PrincipalMinor

open Finset RandomForm ListRecovery ChartCore
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]

/-- Radical in the coordinates actually belonging to the mask. -/
def restrictedRad (J : UpperPairs ι → K) (s : Finset ι) : Submodule K (s → K) :=
  LinearMap.ker ((matrix J).submatrix Subtype.val Subtype.val : Matrix s s K).toBilin'

/-- A subrectangle whose two sets of coordinates can be prescribed jointly
on the radical of the restriction. -/
def HasPivots (J : UpperPairs ι → K) (s : Finset ι) (a b : Finset s) : Prop :=
  Function.Surjective (fun x : restrictedRad J s =>
    ((fun i : a => x.val i.val), (fun j : b => x.val j.val)))

private def coord {s : Finset ι} (a : Finset s) : a ↪ ι :=
  ⟨fun i => i.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩

omit [Fintype ι] [LinearOrder ι] in
private theorem apart {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    (i : a) (j : b) : coord a i ≠ coord b j := by
  intro he
  have h : i.val = j.val := Subtype.ext he
  exact Finset.disjoint_left.mp hab i.property (h ▸ j.property)

omit [Fintype ι] in
private theorem edge_outside {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    {u v : s} (huv : u.val < v.val)
    (h : ¬((u ∈ a ∧ v ∈ b) ∨ (u ∈ b ∧ v ∈ a))) :
    (⟨(u.val,v.val),huv⟩ : UpperPairs ι) ∉ Set.range (rectangleEdges (coord a) (coord b) (apart hab)) := by
  rintro ⟨⟨i,j⟩, he⟩
  have he' := congrArg Subtype.val he
  dsimp only [rectangleEdges, Function.Embedding.coeFn_mk] at he'
  split_ifs at he' with hz
  · have h₁ : i.val = u := Subtype.ext (congrArg Prod.fst he')
    have h₂ : j.val = v := Subtype.ext (congrArg Prod.snd he')
    exact h (.inl ⟨h₁ ▸ i.property,h₂ ▸ j.property⟩)
  · have h₁ : j.val = u := Subtype.ext (congrArg Prod.fst he')
    have h₂ : i.val = v := Subtype.ext (congrArg Prod.snd he')
    exact h (.inr ⟨h₁ ▸ j.property,h₂ ▸ i.property⟩)

omit [Fintype ι] in
/-- Two alternating forms with the same complementary entries and a full
radical projection on the same disjoint sets must coincide. -/
theorem unique_completion {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    {J H : UpperPairs ι → K} (h₂ : (2:K) ≠ 0)
    (hJ : HasPivots J s a b) (hH : HasPivots H s a b)
    (hfree : ∀ e ∉ Set.range (rectangleEdges (coord a) (coord b) (apart hab)), J e = H e) :
    J = H := by
  classical
  have same (u v : s) (h : ¬((u ∈ a ∧ v ∈ b) ∨ (u ∈ b ∧ v ∈ a))) :
      matrix J u.val v.val = matrix H u.val v.val := by
    rcases lt_trichotomy u.val v.val with huv | huv | huv
    · simp [matrix,huv,hfree _ (edge_outside hab huv h)]
    · simp [matrix,huv]
    · have hh : ¬((v ∈ a ∧ u ∈ b) ∨ (v ∈ b ∧ u ∈ a)) := by tauto
      simp [matrix,huv,huv.not_gt,hfree _ (edge_outside hab huv hh)]
  have inside (i : a) (j : b) : matrix J (coord a i) (coord b j) = matrix H (coord a i) (coord b j) := by
    obtain ⟨x,hx⟩ := hJ (Pi.single i 1,0)
    obtain ⟨y,hy⟩ := hH (0,Pi.single j 1)
    have hxA (u : a) := congrFun (congrArg Prod.fst hx) u
    have hxB (u : b) := congrFun (congrArg Prod.snd hx) u
    have hyA (u : a) := congrFun (congrArg Prod.fst hy) u
    have hyB (u : b) := congrFun (congrArg Prod.snd hy) u
    have xJ := LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) y.val
    have yH := LinearMap.congr_fun (LinearMap.mem_ker.mp y.property) x.val
    have halt := submatrix_isAlt H (Subtype.val : s → ι) h₂
    have xH := halt.isRefl y.val x.val yH
    have hz : (∑ u, ∑ v, x.val u * (matrix J u.val v.val - matrix H u.val v.val) * y.val v) = 0 := by
      simp only [Matrix.toBilin'_apply, Matrix.submatrix_apply, LinearMap.zero_apply] at xJ xH
      simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,xJ,xH,sub_self]
    have term (u v : s) : x.val u * (matrix J u.val v.val - matrix H u.val v.val) * y.val v =
        if u = i.val then if v=j.val then matrix J (coord a i) (coord b j) - matrix H (coord a i) (coord b j)
        else 0 else 0 := by
      by_cases ha : u∈a ∧ v∈b
      · obtain ⟨hu,hv⟩ := ha
        have xx := hxA ⟨u,hu⟩
        have yy := hyB ⟨v,hv⟩
        change x.val u = (Pi.single i 1 : a → K) ⟨u,hu⟩ at xx
        change y.val v = (Pi.single j 1 : b → K) ⟨v,hv⟩ at yy
        rw [xx,yy]
        by_cases hui : u=i.val
        · subst u
          by_cases hvj : v=j.val
          · subst v
            simp [coord]
          · have hj' : (⟨v,hv⟩:b) ≠ j := fun h => hvj (congrArg Subtype.val h)
            simp [hvj,hj']
        · have hi' : (⟨u,hu⟩:a) ≠ i := fun h => hui (congrArg Subtype.val h)
          simp [hui,hi']
      · have hn : u ≠ i.val ∨ v ≠ j.val := by
          by_contra! h
          exact ha ⟨h.1 ▸ i.property,h.2 ▸ j.property⟩
        by_cases hb : u∈b ∧ v∈a
        · have hu := hxB ⟨u,hb.1⟩
          change x.val u = 0 at hu
          rcases hn with hn|hn <;> simp [hu,hn]
        · have he := same u v (by tauto)
          rcases hn with hn|hn <;> simp [he,hn]
    simp_rw [term] at hz
    simpa using sub_eq_zero.mp (by simpa using hz :
      matrix J (coord a i) (coord b j) - matrix H (coord a i) (coord b j) = 0)
  funext e
  by_cases he : e ∈ Set.range (rectangleEdges (coord a) (coord b) (apart hab))
  · obtain ⟨⟨i,j⟩,rfl⟩ := he
    have hv := inside i j
    by_cases hh : coord a i < coord b j
    · simpa [rectangleEdges,hh,matrix] using hv
    · have hh' := lt_of_le_of_ne (le_of_not_gt hh) (apart hab i j).symm
      simpa [rectangleEdges,hh,hh',matrix] using hv
  · exact hfree e he

/-- Counting completions gives a uniform bound for each prescribed pair
of pivot sets, without counting subspaces over the ground field. -/
theorem pivot_fraction [Fintype K] {s : Finset ι} {a b : Finset s} (hab : Disjoint a b)
    (h₂ : (2:K) ≠ 0) :
    ((univ.filter (fun J : UpperPairs ι → K => HasPivots J s a b)).card : ℝ) /
      Fintype.card (UpperPairs ι → K) ≤ 1/(Fintype.card K : ℝ)^(a.card*b.card) := by
  classical
  let edges := rectangleEdges (coord a) (coord b) (apart hab)
  let Extra := {e : UpperPairs ι // e ∉ Set.range edges} → K
  let forms := univ.filter (fun J : UpperPairs ι → K => HasPivots J s a b)
  let get (J : forms) : Extra := fun e => J.val e.val
  have inj : Function.Injective get := by
    intro J H he
    apply Subtype.ext
    exact unique_completion hab h₂ (mem_filter.mp J.property).2 (mem_filter.mp H.property).2
      (fun e he' => congrFun he ⟨e,he'⟩)
  have hcard : forms.card ≤ Fintype.card Extra := by simpa using Fintype.card_le_of_injective get inj
  have hdim : Fintype.card (UpperPairs ι → K) =
      Fintype.card K ^ (a.card*b.card) * Fintype.card Extra := by
    simpa [Extra] using Fintype.card_congr (coordinateSplit (A:=K) edges)
  letI : Nonempty Extra := ⟨fun _ => 0⟩
  have hE : (0:ℝ) < Fintype.card Extra := by exact_mod_cast Fintype.card_pos
  change (forms.card:ℝ) / _ ≤ _
  rw [hdim]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (Fintype.card Extra : ℝ) * (Fintype.card K : ℝ)^(a.card*b.card) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

omit [Fintype ι] in
/-- A radical of dimension at least twice k has two disjoint sets of k
coordinates on which it can simultaneously interpolate arbitrary values. -/
theorem pivots_of_large_rad (J : UpperPairs ι → K) (s : Finset ι) (k : ℕ)
    (h : 2*k ≤ Module.finrank K (restrictedRad J s)) :
    ∃ a b : Finset s, Disjoint a b ∧ a.card=k ∧ b.card=k ∧ HasPivots J s a b := by
  classical
  obtain ⟨T,hT,_,honto⟩ := Enumerator.information_set (restrictedRad J s)
  obtain ⟨a,ha,ha'⟩ := Finset.exists_subset_card_eq (show k ≤ T.card by omega)
  obtain ⟨b,hb,hb'⟩ := Finset.exists_subset_card_eq (show k ≤ (T \ a).card by
    rw [Finset.card_sdiff_of_subset ha]; omega)
  have hab : Disjoint a b := Finset.disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hb hi')).2 hi
  refine ⟨a,b,hab,ha',hb',?_⟩
  intro ⟨x,y⟩
  let z (i : T) : K := if hi : i.val ∈ a then x ⟨i.val,hi⟩
    else if hj : i.val ∈ b then y ⟨i.val,hj⟩ else 0
  obtain ⟨v,hv⟩ := honto z
  refine ⟨v, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
  · have hv' := congrFun hv ⟨i.val,ha i.property⟩
    simpa [z,i.property] using hv'
  · have hj : j.val ∉ a := fun h => Finset.disjoint_left.mp hab h j.property
    have hv' := congrFun hv ⟨j.val,(mem_sdiff.mp (hb j.property)).1⟩
    simpa [z,j.property,hj] using hv'

private theorem unionMass {α F : Type*} [DecidableEq F] (C : ℝ) (hC : 0 ≤ C)
    (A : Finset α) (X : α → Finset F) {r : ℝ}
      (h : ∀ a ∈ A, ((X a).card : ℝ)/C ≤ r) :
      ((A.biUnion X).card : ℝ)/C ≤ A.card*r := by
  calc
      _ ≤ (↑(∑ a ∈ A, (X a).card) : ℝ)/C := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le (s:=A) (t:=X)) hC
      _ = ∑ a ∈ A, ((X a).card:ℝ)/C := by rw [Nat.cast_sum,sum_div]
      _ ≤ ∑ _a ∈ A, r := sum_le_sum h
      _ = _ := by simp

/-- One exceptional event works for every mask of the sampled form.
The bound counts masks and pairs of pivot sets with a coarse factor 8^m. -/
theorem simultaneous_nullity [Fintype K] (k : ℕ) (h₂ : (2:K) ≠ 0) :
    ∃ G : Finset (UpperPairs ι → K),
      (Gᶜ.card : ℝ) / Fintype.card (UpperPairs ι → K) ≤
        (8:ℝ)^(Fintype.card ι)/(Fintype.card K : ℝ)^(k*k) ∧
      ∀ J ∈ G, ∀ s : Finset ι, Module.finrank K (restrictedRad J s) < 2*k := by
  classical
  let F := UpperPairs ι → K
  let C : ℝ := Fintype.card F
  let P : ℝ := Fintype.card K
  let n := Fintype.card ι
  let valid (s : Finset ι) := univ.filter (fun ab : Finset s × Finset s =>
    Disjoint ab.1 ab.2 ∧ ab.1.card=k ∧ ab.2.card=k)
  let hits (s : Finset ι) (ab : Finset s × Finset s) : Finset F :=
    univ.filter fun J => HasPivots J s ab.1 ab.2
  let bad (s : Finset ι) := (valid s).biUnion (hits s)
  let allbad := univ.biUnion bad
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have localMass (s : Finset ι) : ((bad s).card : ℝ)/C ≤ (4:ℝ)^n*(1/P^(k*k)) := by
    have single (ab : Finset s × Finset s) (hab : ab ∈ valid s) :
        ((hits s ab).card:ℝ)/C ≤ 1/P^(k*k) := by
      obtain ⟨hd,ha,hb⟩ := (mem_filter.mp hab).2
      have hx := pivot_fraction (K:=K) hd h₂
      rw [ha,hb] at hx
      exact hx
    have size : (valid s).card ≤ 4^n := by
      calc
        _ ≤ Fintype.card (Finset s × Finset s) := (valid s).card_le_univ
        _ = 4^s.card := by simp [Fintype.card_finset, ← mul_pow]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) s.card_le_univ
    have size' : ((valid s).card:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast size
    have first := unionMass C hC (valid s) (hits s) (r:=1/P^(k*k)) single
    have second := mul_le_mul_of_nonneg_right size' (show 0 ≤ 1/P^(k*k) by positivity)
    exact first.trans second
  refine ⟨allbadᶜ,?_,?_⟩
  · rw [compl_compl]
    change ((allbad.card:ℝ)/C) ≤ (8:ℝ)^n/P^(k*k)
    have first := unionMass C hC (univ : Finset (Finset ι)) bad (r:=(4:ℝ)^n*(1/P^(k*k)))
      (fun s _ => localMass s)
    have factor : ((univ : Finset (Finset ι)).card:ℝ) * ((4:ℝ)^n*(1/P^(k*k))) =
        (8:ℝ)^n/P^(k*k) := by
      norm_num [Fintype.card_finset,n, ← mul_assoc, ← mul_pow,div_eq_mul_inv]
    exact first.trans_eq factor
  · intro J hJ s
    by_contra! h
    obtain ⟨a,b,hab,ha,hb,hp⟩ := pivots_of_large_rad J s k h
    exact mem_compl.mp hJ (mem_biUnion.mpr ⟨s,mem_univ _,mem_biUnion.mpr
      ⟨(a,b), mem_filter.mpr ⟨mem_univ _,hab,ha,hb⟩, mem_filter.mpr ⟨mem_univ _,hp⟩⟩⟩)

end Nonadditivity.PrincipalMinor
