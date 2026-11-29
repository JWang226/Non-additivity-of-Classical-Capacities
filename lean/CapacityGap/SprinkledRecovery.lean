import CapacityGap.SprinkledGeometry

/-! Real-threshold list recovery and exact accounting of the eligible physical coordinates. -/
noncomputable section
namespace Nonadditivity.SprinkledRecovery
open Finset RandomForm ColorGeometry SprinkledGeometry SchurRectangle LocalChart
open scoped Classical Matrix
variable {p g n : ℕ} [Fact p.Prime] (A : LocalChart.Chart p g)
local notation "m" => (2*g^2)
local notation "Mask" => Fin (n*m) → Bool
variable (b c : Fin (n*(2*g^2)) → Bool)

abbrev V (j : Fin n) := Fin (positions (color A b c j) 1).card → ZMod p
abbrev q (j : Fin n) := (positions (color A b c j) 2).card
abbrev W := BlockSchur.support A.J (idx A b c 0) (idx A b c 1)

def coordinate (j : Fin n) (w : W A b c) : V A b c j := (words A b c).symm w j

theorem separates (x y : W A b c) (h : ∀ j, coordinate A b c j x=coordinate A b c j y) : x=y :=
  (words A b c).symm.injective (funext h)

def parity (j : Fin n) (i : Fin (q A b c j)) : V A b c j →ₗ[ZMod p] ZMod p :=
  (LinearMap.proj i).comp ((schur (idx A b c 2 j) (idx A b c 1 j) (idx A b c 0 j) A.J).toLin')

theorem physical (j : Fin n) (i : Fin (q A b c j)) (w : W A b c) :
    let B := BlockSchur.manyForm (n:=n) A.J
    (B.restrict (B.orthogonal (BlockSchur.coreSpace (idx A b c 0)))) (query A b c j i) w.val =
      parity A b c j i (coordinate A b c j w) := by
  have h := SprinkledGeometry.test A b c j i ((words A b c).symm w)
  dsimp only at h
  rw [LinearEquiv.apply_symm_apply,ColorGeometry.corrected] at h
  exact h

def regularBlocks : Finset (Fin n) := univ.filter fun j => color A b c j ∈ regular p m

theorem recover (j : Fin n) (hj : j ∈ regularBlocks A b c) (Z : Fin (q A b c j) → Finset (ZMod p))
    (hZ : ∀ i,((Z i).card:ℝ) ≤ Real.exp (7*Real.log (p:ℝ)/8)) :
    ((univ.filter fun x : V A b c j =>
      (9:ℝ)/100*(q A b c j) ≤ (univ.filter fun i => parity A b c j i x∈Z i).card).card:ℝ) ≤
      (p:ℝ)^⌈300*(p:ℝ)/Real.log (p:ℝ)⌉₊ := by
  let a := color A b c j
  have hpos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hZ' (i) : (Z i).card ≤ ⌈(p:ℝ)^((7:ℝ)/8)⌉₊ := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (hZ i).trans
    rw [show 7*Real.log (p:ℝ)/8 = Real.log (p:ℝ)*(7/8) by ring,←Real.rpow_def_of_pos hpos]
    exact Nat.le_ceil _
  have h := ColorGeometry.lists a A.J _ _ (A.lists a (mem_filter.mp hj).2) Z hZ'
  have eq : (univ.filter fun x : V A b c j => (9:ℝ)/100*(q A b c j) ≤ (univ.filter fun i => parity A b c j i x∈Z i).card) =
      (univ.filter fun x : V A b c j => (schur (idx A b c 2 j) (idx A b c 1 j) (idx A b c 0 j) A.J).toLin' x ∈
        ListRecovery.agreeing Z (scheme (ZMod p) a).threshold) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,ListRecovery.agreeing]
    exact Nat.ceil_le.symm
  rw [eq]
  exact_mod_cast h

theorem sizes (hg : 0<g) (hL : 0<Real.log (p:ℝ)) (j : Fin n) (hj : j ∈ regularBlocks A b c) :
    0<q A b c j ∧
      (Module.finrank (ZMod p) (V A b c j):ℝ) ≤ ((78:ℝ)/10/Real.log p)*((m:ℕ):ℝ) ∧
      (Module.finrank (ZMod p) (V A b c j):ℝ)*(3*Real.log p/(q A b c j:ℝ))≤49 := by
  let a := color A b c j
  obtain ⟨hq,hb,-,-⟩ := regular_sizes (ZMod p) a (mem_filter.mp hj).2
  change (48:ℝ)/100*((m:ℕ):ℝ) ≤ (q A b c j:ℝ) at hq
  change ((positions a 1).card:ℝ)*Real.log p ≤ 78/10*((m:ℕ):ℝ) at hb
  have mp : 0<((m:ℕ):ℝ) := by positivity
  have qp : 0<(q A b c j:ℝ) := by linarith only [hq,mp]
  have dim : Module.finrank (ZMod p) (V A b c j)=(positions a 1).card := by simp [V,a]
  rw [dim]
  refine ⟨by exact_mod_cast qp,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    exact hb
  · rw [←mul_div_assoc,div_le_iff₀ qp]
    linarith only [hb,hq]

theorem alphabet (j : Fin n) (hL : 0 ≤ Real.log (p:ℝ)) :
    Real.log (Fintype.card (V A b c j)) ≤ ((m:ℕ):ℝ)*Real.log p := by
  simp only [V,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Real.log_pow]
  apply mul_le_mul_of_nonneg_right _ hL
  exact_mod_cast (Finset.card_le_univ (positions (color A b c j) 1)).trans_eq (Fintype.card_fin _)

theorem row_sum (a : Fin m → Fin 4) (f : Fin m → ℝ) :
    (∑ i : Fin (positions a 2).card, f (coords a 2 i))=∑ i,if a i=2 then f i else 0 := by
  let e := ((positions a 2).orderIsoOfFin rfl).toEquiv
  calc
    _ = ∑ z : (positions a 2), f z.val := e.sum_comp (fun z => f z.val)
    _ = ∑ i ∈ positions a 2, f i := Finset.sum_attach _ _
    _ = _ := Finset.sum_filter ..

/-- The sum of all physical row tests is exactly the unnormalized eligible-query sum. -/
theorem sum_rows (h : Fin (n*m) → ℝ) :
    (∑ j, ∑ i : Fin (q A b c j), h (finProdFinEquiv (j,idx A b c 2 j i))) =
      ∑ k, if SprinkledMask.joinMask (coreMask A b) c k then 0 else h k := by
  let T (k : Fin (n*m)) := if SprinkledMask.joinMask (coreMask A b) c k then 0 else h k
  change _=∑ k, T k
  rw [←finProdFinEquiv.sum_comp T,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [row_sum (color A b c j) (fun i => h (finProdFinEquiv (j,i)))]
  apply sum_congr rfl
  intro i _
  simp only [T,SprinkledMask.joinMask,core_at,color,RegularMasks.color,sectionMask]
  by_cases h₁ : localMask A b j i=true <;> by_cases h₂ : c (finProdFinEquiv (j,i))=true <;> simp [h₁,h₂]

end Nonadditivity.SprinkledRecovery
