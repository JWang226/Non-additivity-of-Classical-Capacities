import CapacityGap.TreeNodes
import CapacityGap.PosteriorRows

/-! The list-recovery information inequality for the same physical word
ensemble and tests, proved by adaptive queries on its conditional states. -/
noncomputable section
namespace Nonadditivity.TreeRecovery
open Finset Entropy Channels TreeBudget PosteriorEntropy
open scoped Matrix MatrixOrder ComplexOrder
private theorem nonconstant {K V : Type*} [Fintype K] [DecidableEq K]
    (p : V → ℝ) (s : Finset V) (f : V → K) (h : 0 < mass p s)
    (hs : 0 < shannon (prob p s f)) : ∃ x ∈ s, ∃ y ∈ s, f x ≠ f y := by
  by_contra! same
  obtain ⟨x,hx⟩ : s.Nonempty := by
    by_contra! z
    simp [z,mass] at h
  have cellEq (k : K) : cell s f k = if k=f x then s else ∅ := by
    by_cases eq : k=f x
    · ext y
      simp only [if_pos eq,cell,mem_filter,and_iff_left_iff_imp]
      exact fun hy => (same y hy x hx).trans eq.symm
    · ext y
      simp only [if_neg eq,cell,mem_filter,notMem_empty,iff_false,not_and]
      intro hy equ
      exact eq (equ.symm.trans (same y hy x hx))
  have pr (k : K) : prob p s f k = if k=f x then 1 else 0 := by
    rw [prob,cellEq]
    by_cases eq : k=f x
    · rw [if_pos eq,if_pos eq,div_self h.ne']
    · simp [eq,mass]
  have zero : shannon (prob p s f) = 0 := by
    unfold shannon
    rw [sum_eq_zero (fun k _ => by rw [pr]; split <;> simp)]
    simp
  exact hs.ne' zero

variable {K V d : Type*} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V] [DecidableEq V] [Fintype d] [DecidableEq d] [Nonempty d]

/-- The actual posterior error for the chosen row controls each linear
query. The rank counts how many such queries can appear along a branch. -/
theorem information_bound {q : ℕ} (hq : 0 < q) (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x=1)
    (ρ : V → DensityMatrix d) (f : Fin q → V →ₗ[K] K)
    (E : Fin q → K → Matrix d d ℂ) (h₀ : ∀ i y, 0 ≤ E i y) (h₁ : ∀ i y, E i y ≤ 1)
    (L B H ω : ℝ) (hL : L = Real.log (Fintype.card K)) (hpos : 0<L)
    (hB : 0<B) (hH : 1≤H) (hω : 0≤ω) (smallH : Real.log H ≤ L/2)
    (pack : ∀ i, ∑ y, E i y ≤ (H*Real.exp ω) • (1 : Matrix d d ℂ))
    (hc : ∀ D : Fin q → Finset K, (∀ i, ((D i).card:ℝ) ≤ Real.exp (7*L/8)) →
      ((univ.filter (fun x : V => (9:ℝ)/100*q ≤ (univ.filter (fun i => f i x ∈ D i)).card)).card:ℝ) ≤ B) :
    let e := fun i x => 1-((ρ x).matrix*E i (f i x)).trace.re;
    -((Real.log 2/3)*(200*B)) - (Module.finrank K V:ℝ) *
      (ω + Real.log 2 + (3*L/q)*(∑ x, p x*(∑ i, e i x))) ≤
      (posterior p hp ρ univ).vonNeumann - (∑ x, p x*(ρ x).vonNeumann) - shannon p/3 := by
  let e (i : Fin q) (x : V) := 1-((ρ x).matrix*E i (f i x)).trace.re
  have en (i x) : 0 ≤ e i x := by
    have ub := Affinity.trace_mono _ (ρ x).positive (h₁ i (f i x))
    rw [Matrix.mul_one,(ρ x).normalized,Complex.one_re] at ub
    exact sub_nonneg.mpr ub
  let err (x : V) := p x*∑ i, e i x
  have he (x) : 0 ≤ err x := mul_nonneg (hp x) (sum_nonneg fun i _ => en i x)
  let C := (Real.log 2/3)*(200*B)
  have hC : 0≤C := by dsimp [C]; positivity
  have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
  have hA : 0 ≤ ω+Real.log 2 := by positivity
  have hcoef : 0 ≤ 3*L/q := by positivity
  have leaf (s : Finset V) (small : s.card ≤ 1) : 0 ≤ score p hp ρ s := by
    rcases s.eq_empty_or_nonempty with z|⟨x,hx⟩
    · rw [z,TreeNodes.zero_score _ _ _ _ (by simp [mass])]
    · have eq : s={x} := Finset.Subset.antisymm
          (fun y hy => mem_singleton.mpr ((card_le_one.mp small) y hy x hx)) (singleton_subset_iff.mpr hx)
      rw [eq,TreeNodes.singleton_score]
  have result := tree_bound p err hp he (score p hp ρ) C (ω+Real.log 2) (3*L/q) (Real.log 2/3)
    hC hA hcoef leaf (fun s big => by
      have ne : s.Nonempty := card_pos.mp (by omega)
      by_cases h : 0 < mass p s
      · let loss (i : Fin q) := ∑ x ∈ s, p x*e i x
        have lossPos (i) : 0 ≤ loss i := sum_nonneg fun x _ => mul_nonneg (hp x) (en i x)
        rcases PosteriorRows.select p hq s h hp (fun i x => f i x) L B hpos hB hc loss lossPos with
          ⟨x,hx,hheavy⟩|⟨i,high,low⟩
        · left
          refine ⟨x,hx,?_,TreeNodes.atom p hp ρ s x hx h⟩
          have hw := (div_le_iff₀ (show 0 < 200*B by positivity)).mp
            (show mass p s/(200*B) ≤ p x by
              convert hheavy using 1
              ring)
          dsimp [C]
          have logpos : 0 ≤ Real.log 2/3 := by positivity
          nlinarith only [mul_le_mul_of_nonneg_left hw logpos]
        · right
          refine ⟨f i,nonconstant p s _ h (by linarith only [high,hpos]),?_⟩
          have node := TreeNodes.high p hp ρ s (f i) (E i) h (h₀ i) (h₁ i) H ω hH hω
            (by linarith only [smallH,high]) (pack i)
          have total : ∑ i, loss i = mass err s := by
            simp only [loss,err,mass,Finset.mul_sum]; rw [Finset.sum_comm]
          rw [total] at low
          have er := mul_le_mul_of_nonneg_left ((le_div_iff₀ qpos).mpr (by linarith only [low] : loss i*q ≤ 3*mass err s)) hpos.le
          rw [← hL] at node
          change (∑ k, score p hp ρ (fiber s (f i) k)) - _ - L*loss i ≤ _ at node
          have dist : L*(3*mass err s/(q:ℝ)) = (3*L/q)*mass err s := by ring
          rw [dist] at er
          linarith only [node,er]
      · left
        obtain ⟨x,hx⟩ := ne
        have hz : mass p s = 0 := le_antisymm (le_of_not_gt h) (sum_nonneg fun x _ => hp x)
        have hz' : mass p (s.erase x) = 0 := le_antisymm (hz ▸
          (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun y _ _ => hp y : mass p (s.erase x) ≤ mass p s))
          (sum_nonneg fun y _ => hp y)
        exact ⟨x,hx,by rw [hz,mul_zero]; exact mul_nonneg hC (hp x),by
          rw [hz,TreeNodes.zero_score _ _ _ _ hz',TreeNodes.zero_score _ _ _ _ hz]; simp⟩) univ
  have m : mass p univ=1 := hs
  have wh : weightedEntropy p univ = shannon p := by simp [weightedEntropy,m,shannon]
  simp only [score,m,one_mul,wh,mul_one] at result
  have rank_le : (rank (K:=K) (univ:Finset V):ℝ) ≤ Module.finrank K V := by
    exact_mod_cast Submodule.finrank_le _
  have budget := mul_le_mul_of_nonneg_right rank_le (add_nonneg hA (mul_nonneg hcoef
    (show 0 ≤ mass err univ from sum_nonneg fun x _ => he x)))
  dsimp only
  change -C-(Module.finrank K V:ℝ)*((ω+Real.log 2)+(3*L/q)*mass err univ) ≤ _
  linarith only [result,budget]

theorem ensemble_information {q : ℕ} (hq : 0 < q) (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x=1)
    (ρ : V → DensityMatrix d) (f : Fin q → V →ₗ[K] K)
    (E : Fin q → K → Matrix d d ℂ) (h₀ : ∀ i y, 0 ≤ E i y) (h₁ : ∀ i y, E i y ≤ 1)
    (L B H ω : ℝ) (hL : L = Real.log (Fintype.card K)) (hpos : 0<L)
    (hB : 0<B) (hH : 1≤H) (hω : 0≤ω) (smallH : Real.log H ≤ L/2)
    (pack : ∀ i, ∑ y, E i y ≤ (H*Real.exp ω) • (1 : Matrix d d ℂ))
    (hc : ∀ D : Fin q → Finset K, (∀ i, ((D i).card:ℝ) ≤ Real.exp (7*L/8)) →
      ((univ.filter (fun x : V => (9:ℝ)/100*q ≤ (univ.filter (fun i => f i x ∈ D i)).card)).card:ℝ) ≤ B) :
    let e := fun i x => 1-((ρ x).matrix*E i (f i x)).trace.re;
    -((Real.log 2/3)*(200*B)) - (Module.finrank K V:ℝ) *
      (ω + Real.log 2 + (3*L/q)*(∑ x, p x*(∑ i, e i x))) ≤
      (DensityMatrix.mixture p hp hs ρ).vonNeumann - (∑ x, p x*(ρ x).vonNeumann) - shannon p/3 := by
  have r := information_bound hq p hp hs ρ f E h₀ h₁ L B H ω hL hpos hB hH hω smallH pack hc
  dsimp only at r ⊢
  rwa [posterior_univ p hp ρ hs] at r

end Nonadditivity.TreeRecovery
