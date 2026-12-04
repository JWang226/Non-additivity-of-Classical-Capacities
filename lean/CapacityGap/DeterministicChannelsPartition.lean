import CapacityGap.DeterministicChannels

/-! Splitting the deterministic product into good and exceptional factors for
analysis. The order and membership of the original catalogue are arbitrary. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational RegularizedHolevo

/-- A simultaneous relabeling of the input, output, and environment bases. -/
structure Relabel (T S : FiniteQuantumChannel) where
  i : T.Input ≃ S.Input
  o : T.Output ≃ S.Output
  k : T.Environment ≃ S.Environment
  entries : ∀ u a b, T.channel.kraus u a b = S.channel.kraus (k u) (o a) (i b)

namespace Relabel

private def refl (T : FiniteQuantumChannel) : Relabel T T :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩

private def trans {A B C : FiniteQuantumChannel} (e : Relabel A B) (f : Relabel B C) :
    Relabel A C :=
  ⟨e.i.trans f.i, e.o.trans f.o, e.k.trans f.k,
    fun u a b => (e.entries u a b).trans (f.entries _ _ _)⟩

private def prod {A B C D : FiniteQuantumChannel} (e : Relabel A B) (f : Relabel C D) :
    Relabel (tensorChannel A C) (tensorChannel B D) where
  i := e.i.prodCongr f.i
  o := e.o.prodCongr f.o
  k := e.k.prodCongr f.k
  entries u a b := congrArg₂ (· * ·) (e.entries u.1 a.1 b.1) (f.entries u.2 a.2 b.2)

private def groupLeft (A B C : FiniteQuantumChannel) :
    Relabel (tensorChannel A (tensorChannel B C)) (tensorChannel (tensorChannel A B) C) :=
  ⟨(Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm, (Equiv.prodAssoc _ _ _).symm,
    fun _ _ _ => (mul_assoc _ _ _).symm⟩

private def swapFirstTwo (α β γ : Type) : α × β × γ ≃ β × α × γ where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def swapLeft (A B C : FiniteQuantumChannel) :
    Relabel (tensorChannel A (tensorChannel B C)) (tensorChannel B (tensorChannel A C)) :=
  ⟨swapFirstTwo _ _ _, swapFirstTwo _ _ _, swapFirstTwo _ _ _,
    fun _ _ _ => mul_left_comm _ _ _⟩

private def unitSplit :
    Relabel (channelProduct []) (tensorChannel (channelProduct []) (channelProduct [])) where
  i := (Equiv.uniqueProd Unit Unit).symm
  o := (Equiv.uniqueProd Unit Unit).symm
  k := (Equiv.uniqueProd Unit Unit).symm
  entries u a b := by
    cases u; cases a; cases b
    change (1 : ℂ) = 1 * 1
    simp

theorem chi_eq {T S : FiniteQuantumChannel} (e : Relabel T S) : T.chi = S.chi := by
  change T.channel.holevoBits = S.channel.holevoBits
  rw [← KrausChannel.holevoBits_reindex T.channel e.i e.o]
  apply KrausChannel.holevoBits_eq_of_map_eq
  intro X
  symm
  apply KrausChannel.map_eq_of_kraus_equiv _ _ e.k
  intro u
  ext a b
  exact (e.entries (e.k.symm u) (e.o.symm a) (e.i.symm b) |>.trans
    (by simp)).symm

private def power {T S : FiniteQuantumChannel} (e : Relabel T S) :
    (n : ℕ) → Relabel (blockChannel T n) (blockChannel S n)
  | 0 => e
  | n + 1 => (power e n).prod e

private theorem normalized_eq {T S : FiniteQuantumChannel} (e : Relabel T S) (n : ℕ) :
    normalizedPowerHolevo T.channel n = normalizedPowerHolevo S.channel n :=
  congrArg (fun z : ℝ => z / ((n+1 : ℕ) : ℝ)) ((e.power n).chi_eq)

private theorem capacity_eq {T S : FiniteQuantumChannel} (e : Relabel T S) :
    T.regularizedHolevo = S.regularizedHolevo := by
  unfold FiniteQuantumChannel.regularizedHolevo
  rw [show normalizedPowerHolevo T.channel = normalizedPowerHolevo S.channel from
    funext e.normalized_eq]

end Relabel

private def partitionProduct {α : Type} (f : α → FiniteQuantumChannel) (bad : α → Bool) :
    (xs : List α) → Relabel (channelProduct (xs.map f))
      (tensorChannel (channelProduct ((xs.filter bad).map f))
        (channelProduct ((xs.filter (fun x => !bad x)).map f)))
  | [] => Relabel.unitSplit
  | x :: xs => by
    let B := channelProduct ((xs.filter bad).map f)
    let G := channelProduct ((xs.filter (fun y => !bad y)).map f)
    let e := (Relabel.refl (f x)).prod (partitionProduct f bad xs)
    cases h : bad x with
    | false => simpa only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true,
        decide_true, ↓reduceIte, List.map_cons] using e.trans (Relabel.swapLeft (f x) B G)
    | true => simpa only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true,
        decide_true, ↓reduceIte, List.map_cons] using e.trans (Relabel.groupLeft (f x) B G)

/-- The discarded factors may be interleaved arbitrarily with good ones,
and the input may be entangled over all factors and all repeated uses. -/
theorem ordered_rate_le_good {α : Type} (xs : List α) (f : α → FiniteQuantumChannel)
    (bad : α → Bool) (n : ℕ) :
    normalizedPowerHolevo (channelProduct (xs.map f)).channel n ≤
      normalizedPowerHolevo (channelProduct ((xs.filter (fun x => !bad x)).map f)).channel n +
      2 * QIT.log2 (Fintype.card (channelProduct ((xs.filter bad).map f)).Output) := by
  rw [(partitionProduct f bad xs).normalized_eq n]
  exact normalized_tensor_le_good_add_two_log_card _ _ n

end Nonadditivity.DeterministicCatalogue
