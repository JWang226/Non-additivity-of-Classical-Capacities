import CapacityGap.DeterministicChannelsTable
import CapacityGap.CollisionAffinity

/-! The mask entropy estimate applied to the actual ordered Kraus product and its powers. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo PhysicalSprinkling Entropy Finset
open scoped Matrix ComplexOrder
variable {p m n : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

private def maskOutputs :
    ((Fin (n*m) → Bool) × (Fin n → d)) ≃ (Fin n → (Fin m → Bool) × d) :=
  (((ChartPresentation.reshape Bool n m).prodCongr (Equiv.refl _)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm)

/-- A single flat mask channel on the tensor Weyl system has exactly the
Kraus table of the individual mask channels, including all flags and samples. -/
def maskTable (l : ℝ) (lo : 0≤l) (hi : l≤1) (S : Fin n → System p m d) :
    ProductTable (.ofKraus (Flagged.maskChannel l lo hi (productSystem S).U))
      (fun j => Flagged.maskChannel l lo hi (S j).U) where
  i := Equiv.refl _
  o := maskOutputs
  k := ChartPresentation.reshape _ n m
  entries k a y := by
    obtain ⟨A,x⟩ := a
    let K := Bool × ZMod p
    let sample (c : K) := (if c.1 then l else 1-l)/(p:ℝ)
    let word (c : K) : ZMod p := if c.1 then 0 else c.2
    let E := ChartPresentation.reshape K n m
    let F := ChartPresentation.reshape Bool n m
    let w j := ∏ i, sample (E k j i)
    have pw : (∏ i, sample (k i)) = ∏ j, w j := by
      rw [← finProdFinEquiv.prod_comp (fun i => sample (k i)), Fintype.prod_prod_type]
      rfl
    have wpos j : 0 ≤ w j := Finset.prod_nonneg (fun i _ => div_nonneg
      (by split <;> linarith) (Nat.cast_nonneg p))
    have ff (j : Fin n) : F (Prod.fst ∘ k) j = Prod.fst ∘ E k j := rfl
    change (Flagged.maskChannel l lo hi (productSystem S).U).kraus k (A,x) y =
      ∏ j, (Flagged.maskChannel l lo hi (S j).U).kraus (E k j) (F A j,x j) (y j)
    simp only [Flagged.maskChannel, Flagged.independentChannel, TensorFlags.flagged_kraus]
    change (if Prod.fst ∘ k = A then (Real.sqrt (∏ i, sample (k i)) : ℂ) *
      (∏ j, ((S j).U (word ∘ E k j) : Matrix d d ℂ) (x j) (y j)) else 0) =
      ∏ j, if Prod.fst ∘ E k j = F A j then (Real.sqrt (w j) : ℂ) *
        ((S j).U (word ∘ E k j) : Matrix d d ℂ) (x j) (y j) else 0
    rw [pw, Real.sqrt_prod _ (fun j _ => wpos j), Complex.ofReal_prod]
    by_cases he : Prod.fst ∘ k = A
    · subst A
      simp only [ff, if_true, prod_mul_distrib]
    · have ffne : ∃ j, Prod.fst ∘ E k j ≠ F A j := by
        by_contra! all
        exact he (F.injective (funext all))
      obtain ⟨j,hj⟩ := ffne
      rw [if_neg he]
      exact (Finset.prod_eq_zero (mem_univ j) (if_neg hj)).symm

/-- A bound on the mask deficit of every full-rank input gives the normalized
Holevo rate for the ordered block product. Each use repeats its actual local Weyl systems. -/
theorem ordered_mask_rate (S : Fin n → System p m d) (l : ℝ) (lo : 0≤l) (hi : l≤1)
    (r : ℕ) (R : ℝ) :
    let repeated (j : Fin ((r+1)*n)) := S (finProdFinEquiv.symm j).2
    (∀ ρ : DensityMatrix (Fin ((r+1)*n) → d), ρ.matrix.PosDef →
      MaskDerivative.mean (deficit (productSystem repeated) ρ) l ≤ (((r+1)*n*m : ℕ):ℝ)*R) →
    normalizedPowerHolevo (channelProduct
      (List.ofFn fun j => .ofKraus (Flagged.maskChannel l lo hi (S j).U))).channel r ≤
      ((n*m:ℕ):ℝ)*R / Real.log 2 := by
  intro repeated hf
  let T := channelProduct (List.ofFn fun j => FiniteQuantumChannel.ofKraus (Flagged.maskChannel l lo hi (S j).U))
  let t := (Classical.choice (table_list (fun j => Flagged.maskChannel l lo hi (S j).U))).power r
  have e := (tableRelabel t (maskTable l lo hi repeated)).chi_eq
  let U := (productSystem repeated).U
  have hraw : (Flagged.maskChannel l lo hi U).holevo ≤ (((r+1)*n*m : ℕ):ℝ)*R := by
    apply FlagEntropy.mask_holevo
    apply Collision.entropy_bound_of_full_rank
    exact hf
  change (blockChannel T r).chi = (Flagged.maskChannel l lo hi U).holevoBits at e
  change (blockChannel T r).chi/((r+1 : ℕ):ℝ) ≤ _
  rw [e, KrausChannel.holevoBits_def]
  apply (div_le_iff₀ (by positivity)).2
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
  apply hraw.trans_eq
  push_cast
  field_simp [(Real.log_pos one_lt_two).ne']

end Nonadditivity.DeterministicCatalogue
