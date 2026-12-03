import CapacityGap.DeterministicChannelsTable

/-! The dilation purity bound on the actual products of separate catalogue blocks. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo PhysicalSprinkling
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n h : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

private def splitBasis (X Y : Type) (n m : ℕ) :
    ((Fin (n*m) → X) × (Fin n → Y)) ≃ (Fin n → (Fin m → X) × Y) :=
  (((ChartPresentation.reshape X n m).prodCongr (Equiv.refl _)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm)

private def splitEnv (X Y : Type) (n m : ℕ) :
    ((Fin (n*m) → X) × (Fin (n*m) → Y)) ≃ (Fin n → (Fin m → X) × (Fin m → Y)) :=
  (((ChartPresentation.reshape X n m).prodCongr (ChartPresentation.reshape Y n m)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm)

private def compactTable (hh : 0 < h) (S : Fin n → System p m d) :
    ProductTable (.ofKraus (Dilation.partner hh (productSystem S).U))
      (fun j => Dilation.partner hh (S j).U) where
  i := Equiv.refl _
  o := splitBasis _ _ n m
  k := splitEnv _ _ n m
  entries u a y := by
    classical
    obtain ⟨A,r⟩ := u
    obtain ⟨C,x⟩ := a
    let F := ChartPresentation.reshape (ZMod p)ˣ n m
    let H := ChartPresentation.reshape (Fin h) n m
    let w := ((Fintype.card ((Fin m → (ZMod p)ˣ) × (Fin m → Fin h)) : ℝ))⁻¹
    have pw : ((Fintype.card ((Fin (n*m) → (ZMod p)ˣ) × (Fin (n*m) → Fin h)) : ℝ))⁻¹ =
        ∏ _ : Fin n, w := by
      rw [← Fintype.card_congr (splitEnv (ZMod p)ˣ (Fin h) n m).symm]
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have wpos : 0 ≤ w := by dsimp [w]; positivity
    have block (j : Fin n) : BlockCoordinates.blocks n m (Dilation.word A r) j =
        Dilation.word (F A j) (H r j) := rfl
    change (Dilation.partner hh (productSystem S).U).kraus (A,r) (C,x) y =
      ∏ j, (Dilation.partner hh (S j).U).kraus ((F A) j,(H r) j) ((F C) j,x j) (y j)
    simp only [Dilation.partner, SubsetCapacity.pairChannel, TensorFlags.flagged_kraus,
      SubsetCapacity.prob, pw, Real.sqrt_prod _ (fun _ _ => wpos), Complex.ofReal_prod]
    by_cases e : A = C
    · subst C
      simp only [if_true]
      change (∏ _ : Fin n, (Real.sqrt w : ℂ)) *
          (starRingEnd ℂ) (∏ j, ((S j).U (BlockCoordinates.blocks n m (Dilation.word A r) j) :
          Matrix d d ℂ) (x j) (y j)) = _
      rw [map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [block]
      rfl
    · have hj : ∃ j, F A j ≠ F C j := by
        by_contra! he
        exact e (F.injective (funext he))
      obtain ⟨j, hj⟩ := hj
      rw [if_neg e]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm

/-- The local norm bound on each good block controls the normalized Holevo
information of the ordered dilation product at every positive blocklength. -/
theorem ordered_dilation_rate (S : Fin n → System p m d) (hh : 0 < h) (hhp : h ≤ p)
    (radius : ℝ) (r : ℕ) :
    let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
    let w := fun v : Fin m → ZMod p => u ^ (Finset.univ.filter (fun i => v i ≠ 0)).card
    let B := fun j => ∑ v, (w v : ℂ) • ((S j).W v ⊗ₖ ((S j).W v)ᴴ)
    (∀ j, (B j).IsHermitian) → (∀ j, ‖B j‖ ≤ Real.exp radius) →
      normalizedPowerHolevo (channelProduct
        (List.ofFn (fun j => .ofKraus (Dilation.partner hh (S j).U)))).channel r ≤
        (n : ℝ) * radius / Real.log 2 := by
  intro u w B herm good
  let T := channelProduct (List.ofFn (fun j => FiniteQuantumChannel.ofKraus
    (Dilation.partner hh (S j).U)))
  let S' (j : Fin ((r+1)*n)) := S (finProdFinEquiv.symm j).2
  let t := (Classical.choice (table_list (fun j => Dilation.partner hh (S j).U))).power r
  let c := compactTable hh S'
  have eq := (tableRelabel t c).chi_eq
  have ub := product_dilation_holevo S' hh hhp radius (fun j => herm _) (fun j => good _)
  change (blockChannel T r).chi = (Dilation.partner hh (productSystem S').U).holevoBits at eq
  change (blockChannel T r).chi / ((r+1 : ℕ) : ℝ) ≤ _
  rw [eq, KrausChannel.holevoBits_def]
  apply (div_le_iff₀ (by positivity)).2
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
  apply ub.trans_eq
  push_cast
  field_simp [(Real.log_pos one_lt_two).ne']

end Nonadditivity.DeterministicCatalogue
