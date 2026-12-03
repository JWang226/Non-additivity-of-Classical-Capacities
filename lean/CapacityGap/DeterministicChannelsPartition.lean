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

variable {p : ℕ} [Fact p.Prime]

/-- The sum of the two exceptional log dimensions, counting both flags. -/
theorem product_output_bits (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    QIT.log2 (Fintype.card (maskProduct xs two l lo hi).Output) +
      QIT.log2 (Fintype.card (dilationProduct xs two).Output) =
      ((xs.map WeylBlock.size).sum : ℝ) * (QIT.log2 p + 1 + QIT.log2 (p - 1)) := by
  let P := maskProduct xs two l lo hi
  let Q := dilationProduct xs two
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp' : (p : ℝ) ≠ 0 := by linarith
  have hm : (p : ℝ) - 1 ≠ 0 := by linarith
  have dim := (product_dimensions xs two l lo hi).2
  change QIT.log2 (Fintype.card P.Output) + QIT.log2 (Fintype.card Q.Output) = _
  have dims : (Fintype.card P.Output : ℝ) * (Fintype.card Q.Output : ℝ) =
      (2 * (p : ℝ) * (p - 1)) ^ (xs.map WeylBlock.size).sum := by
    rw [Fintype.card_prod] at dim
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (Fact.out : p.Prime).one_le,
      Nat.cast_ofNat, Nat.cast_one] using congrArg Nat.cast (α := ℕ) (β := ℝ) dim
  unfold QIT.log2
  rw [← add_div, ← Real.log_mul (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := P.Output)))
    (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Q.Output))), dims, Real.log_pow,
    Real.log_mul (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hp') hm,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp']
  field_simp [(Real.log_pos one_lt_two).ne']
  ring

private theorem count_filter_le (xs : List (WeylBlock p)) (bad : WeylBlock p → Bool) :
    ((xs.filter bad).map WeylBlock.size).sum ≤ (xs.map WeylBlock.size).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : bad x <;> simp [h] <;> omega

/-- For the original ordered product (whose parameters do not depend on the
exceptional set), the good-product estimate and the exceptional count imply a
one-joint-use gap of at least one quarter of the good-coordinate deficit. -/
theorem ordered_catalogue_bell_gap (xs : List (WeylBlock p)) (bad : WeylBlock p → Bool)
    (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) (error : ℝ)
    (hε : error ≤ 4 / (p : ℝ) ^ 512) :
    let m : ℝ := (xs.map WeylBlock.size).sum
    let E : ℝ := ((xs.filter bad).map WeylBlock.size).sum
    let G := xs.filter (fun x => !bad x)
    let R := l * QIT.log2 ((p : ℝ) / Nat.sqrt p)
    E ≤ 9 * m / (p : ℝ) ^ 2048 →
    (∀ r s, normalizedPowerHolevo (maskProduct G two l lo hi).channel r +
      normalizedPowerHolevo (dilationProduct G two).channel s ≤ (m - E) *
        (R - 1 / (p : ℝ) ^ 128 + error)) →
    (maskProduct xs two l lo hi).regularizedHolevo +
      (dilationProduct xs two).regularizedHolevo + m / (4 * (p : ℝ) ^ 128) ≤
      m * R := by
  intro m E G R hcount hgood
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hs : (0 : ℝ) < Nat.sqrt p := by exact_mod_cast Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have hR : 0 ≤ R := mul_nonneg lo (div_nonneg (Real.log_nonneg
    ((one_le_div hs).mpr (by exact_mod_cast Nat.sqrt_le_self p))) (Real.log_pos one_lt_two).le)
  have hP := (partitionProduct (fun a : WeylBlock p => a.mask two l lo hi) bad xs).capacity_eq
  have hQ := (partitionProduct (fun a : WeylBlock p => a.dilation two) bad xs).capacity_eq
  change (channelProduct _).regularizedHolevo + (channelProduct _).regularizedHolevo + _ ≤ _
  rw [hP, hQ]
  apply catalogue_capacity_gap_of_good_blocks _ _ _ _ hp (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by exact_mod_cast count_filter_le xs bad) hcount hR hε
  · exact (product_output_bits (xs.filter bad) two l lo hi).le
  · exact hgood

/-- The Bell comparison also lower-bounds the optimized joint Holevo gap. -/
theorem ordered_catalogue_gap (xs : List (WeylBlock p)) (bad : WeylBlock p → Bool)
    (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) (error : ℝ)
    (hε : error ≤ 4 / (p : ℝ) ^ 512) :
    let m : ℝ := (xs.map WeylBlock.size).sum
    let E : ℝ := ((xs.filter bad).map WeylBlock.size).sum
    let G := xs.filter (fun x => !bad x)
    let R := l * QIT.log2 ((p : ℝ) / Nat.sqrt p)
    E ≤ 9 * m / (p : ℝ) ^ 2048 →
    (∀ r s, normalizedPowerHolevo (maskProduct G two l lo hi).channel r +
      normalizedPowerHolevo (dilationProduct G two).channel s ≤ (m - E) *
        (R - 1 / (p : ℝ) ^ 128 + error)) →
    (maskProduct xs two l lo hi).regularizedHolevo +
      (dilationProduct xs two).regularizedHolevo + m / (4 * (p : ℝ) ^ 128) ≤
      (tensorChannel (maskProduct xs two l lo hi) (dilationProduct xs two)).chi := by
  intro m E G R count good
  exact (ordered_catalogue_bell_gap xs bad two l lo hi error hε count good).trans
    (product_bell xs two l lo hi)

end Nonadditivity.DeterministicCatalogue
