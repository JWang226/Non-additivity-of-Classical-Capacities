import CapacityGap.DeterministicChannelsPartition
import CapacityGap.DeterministicChannelsDilation
import Mathlib.Data.List.OfFn

/-! Kraus basis permutations for ordered lists and their positive tensor powers. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo

variable {I O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype O] [DecidableEq O] [Nonempty O] [Fintype K] {n : ℕ}

/-- Entries of an actual Kraus channel in the tensor product bases of its
local channels, whose Kraus matrices may vary from slot to slot. -/
structure ProductTable (T : FiniteQuantumChannel) (C : Fin n → KrausChannel I O K) where
  i : T.Input ≃ (Fin n → I)
  o : T.Output ≃ (Fin n → O)
  k : T.Environment ≃ (Fin n → K)
  entries : ∀ u a b, T.channel.kraus u a b =
    ∏ j, (C j).kraus (k u j) (o a j) (i b j)

private def joinBasis {A B : Type} (e : B ≃ (Fin n → A)) : A × B ≃ (Fin (n+1) → A) :=
  ((Equiv.refl A).prodCongr e).trans (Fin.consEquiv (fun _ : Fin (n+1) => A))

set_option backward.isDefEq.respectTransparency false in
private theorem consTable (C : Fin (n+1) → KrausChannel I O K) (T : FiniteQuantumChannel)
    (t : ProductTable T (fun j => C j.succ)) :
    Nonempty (ProductTable (tensorChannel (.ofKraus (C 0)) T) C) := by
  refine ⟨⟨joinBasis t.i, joinBasis t.o, joinBasis t.k, ?_⟩⟩
  rintro ⟨k,u⟩ ⟨a,v⟩ ⟨b,w⟩
  change (C 0).kraus k a b * T.channel.kraus u v w = _
  rw [t.entries, Fin.prod_univ_succ]
  congr 1

theorem table_list : ∀ {n : ℕ} (C : Fin n → KrausChannel I O K),
    Nonempty (ProductTable (channelProduct (List.ofFn (fun j => .ofKraus (C j)))) C)
  | 0, C => by
    rw [List.ofFn_zero]
    refine ⟨⟨Equiv.ofUnique Unit (Fin 0 → I), Equiv.ofUnique Unit (Fin 0 → O), Equiv.ofUnique Unit (Fin 0 → K), ?_⟩⟩
    intro u a b
    change (1 : Matrix Unit Unit ℂ) a b = _
    cases a; cases b; simp
  | _ + 1, C => by
    rw [List.ofFn_succ]
    exact consTable C _ (Classical.choice (table_list (fun j => C j.succ)))

private def expandBasis {B A : Type} (e : B ≃ (Fin n → A)) (r : ℕ) :
    PositiveTensorIndex B r ≃ (Fin ((r+1)*n) → A) :=
  ((TensorFlags.tuple B r).trans (Equiv.piCongrRight fun _ => e)).trans
    (ChartPresentation.reshape A (r+1) n).symm

/-- The block table for a tensor power repeats the same ordered list in each use. -/
def ProductTable.power {T : FiniteQuantumChannel} {C : Fin n → KrausChannel I O K}
    (t : ProductTable T C) (r : ℕ) :
    ProductTable (blockChannel T r) (fun j : Fin ((r+1)*n) => C (finProdFinEquiv.symm j).2) where
  i := expandBasis t.i r
  o := expandBasis t.o r
  k := expandBasis t.k r
  entries u a b := by
    change (positiveTensorPower T.channel r).kraus u a b = _
    rw [TensorFlags.tensor_kraus]
    simp_rw [t.entries]
    let f := fun j : Fin ((r+1)*n) => (C (finProdFinEquiv.symm j).2).kraus
      ((expandBasis t.k r) u j) ((expandBasis t.o r) a j) ((expandBasis t.i r) b j)
    change _ = ∏ j, f j
    rw [← finProdFinEquiv.prod_comp f, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro u₀ _
    apply Finset.prod_congr rfl
    intro j _
    let z := finProdFinEquiv (u₀,j)
    change _ = (C (finProdFinEquiv.symm z).2).kraus
      (t.k (TensorFlags.tuple _ r u (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2)
      (t.o (TensorFlags.tuple _ r a (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2)
      (t.i (TensorFlags.tuple _ r b (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2)
    rw [show finProdFinEquiv.symm z = (u₀,j) from finProdFinEquiv.symm_apply_apply _]

def tableRelabel {I O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O] [DecidableEq O] [Nonempty O] [Fintype K] {C : Fin n → KrausChannel I O K}
    {S T : FiniteQuantumChannel} (t : ProductTable S C) (s : ProductTable T C) : Relabel S T where
  i := t.i.trans s.i.symm
  o := t.o.trans s.o.symm
  k := t.k.trans s.k.symm
  entries u a b := by
    rw [t.entries, s.entries]
    simp

end Nonadditivity.DeterministicCatalogue
