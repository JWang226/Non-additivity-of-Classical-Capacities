import CapacityGap.RandomForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! List recovery for the uniform linear rectangle appearing after Schur
complementation of an alternating form. All counts are finite. -/
noncomputable section
namespace Nonadditivity.ListRecovery

open Finset

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [Fintype V]

/-- More than `p^k` words contain a linearly independent `k`-tuple. -/
theorem independent_words (S : Finset V) (k : ℕ) (h : Fintype.card K ^ k < S.card) :
    ∃ x : Fin k → V, LinearIndependent K x ∧ ∀ j, x j ∈ S := by
  classical
  obtain ⟨B,hB,hsp,hi⟩ := exists_linearIndependent K (S : Set V)
  letI : Fintype B := Fintype.ofFinite B
  let M := Submodule.span K B
  letI : Fintype M := Fintype.ofFinite M
  have hin (x : S) : (x : V) ∈ M := by
    change (x : V) ∈ Submodule.span K B
    rw [hsp]
    exact Submodule.subset_span x.property
  have hS := Fintype.card_le_of_injective (fun x : S => (⟨x.val, hin x⟩ : M))
    (fun x y hxy => Subtype.ext (congrArg (fun z : M => (z : V)) hxy))
  have hpow : Fintype.card M = Fintype.card K ^ Fintype.card B := by
    have hr : Set.range ((↑) : B → V) = B := Subtype.range_coe
    have hh := Module.card_fintype (Module.Basis.span hi)
    simpa [M, hr] using hh
  rw [Fintype.card_coe, hpow] at hS
  have hcard : k ≤ Fintype.card B := by
    by_contra! hn
    have hp := Nat.pow_le_pow_right (by exact Fintype.card_pos : 0 < Fintype.card K) hn.le
    omega
  let e : Fin k ↪ B := (Fin.castLEEmb hcard).trans (Fintype.equivFin B).symm.toEmbedding
  exact ⟨fun j => (e j).val, hi.comp e e.injective, fun j => hB (e j).property⟩

private def eval {Y : Type*} [AddCommGroup Y] [Module K Y] {k : ℕ} (x : Fin k → V) :
    (V →ₗ[K] Y) →+ (Fin k → Y) where
  toFun A := fun j => A (x j)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype V] [Fintype K] in
private theorem eval_surjective {Y : Type*} [AddCommGroup Y] [Module K Y] {k : ℕ}
    {x : Fin k → V} (h : LinearIndependent K x) :
    Function.Surjective (eval (K := K) (Y := Y) x) := by
  intro y
  let B := Module.Basis.span h
  obtain ⟨A, hA⟩ := (B.constr K y).exists_extend
  refine ⟨A, funext fun i => ?_⟩
  have hh := LinearMap.congr_fun hA (B i)
  rw [B.constr_basis K] at hh
  simpa [eval, B] using hh

/-- A surjective homomorphism on a uniform finite additive group is uniform.
The target may be an arbitrary event, including an intersection of tests. -/
theorem fraction_preimage {A Y : Type*} [AddGroup A] [AddGroup Y]
    [Fintype A] [Fintype Y] [DecidableEq Y] (f : A →+ Y) (hf : Function.Surjective f)
    (E : Finset Y) :
    ((univ.filter (fun a => f a ∈ E)).card : ℝ) / Fintype.card A =
      (E.card : ℝ) / Fintype.card Y := by
  classical
  let c := (univ.filter (fun a => f a = 0)).card
  have hfib (y : Y) : (univ.filter (fun a => f a = y)).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have count (T : Finset Y) : (univ.filter (fun a => f a ∈ T)).card = T.card*c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    simp [hfib]
  have total : Fintype.card A = Fintype.card Y * c := by simpa using count univ
  have hc : 0 < c := by
    have hh : 0 < Fintype.card A := Fintype.card_pos
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at total
  rw [count, total]
  push_cast
  field_simp

omit [Fintype V] [Fintype K] in
/-- The images of any independent input tuple under a uniform linear map
are independent uniform output words. -/
theorem independent_images {Y : Type*} [AddCommGroup Y] [Module K Y]
    [Fintype Y] [DecidableEq Y] [Fintype (V →ₗ[K] Y)] {k : ℕ}
    (x : Fin k → V) (hx : LinearIndependent K x) (E : Finset Y) :
    ((univ.filter (fun A : V →ₗ[K] Y => ∀ j, A (x j) ∈ E)).card : ℝ) /
      Fintype.card (V →ₗ[K] Y) = ((E.card:ℝ) / Fintype.card Y) ^ k := by
  classical
  have h := fraction_preimage (eval (K := K) (Y := Y) x) (eval_surjective hx) (Fintype.piFinset (fun _ : Fin k => E))
  simpa [eval, Fintype.card_piFinset, div_pow] using h

/-- Output words that agree with the coordinate lists at least `r` times. -/
def agreeing {Q : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq K] (D : Q → Finset K) (r : ℕ) :
    Finset (Q → K) :=
  univ.filter fun y => r ≤ (univ.filter fun i => y i ∈ D i).card

omit [Field K] in
/-- The agreement tail of one uniformly sampled output word. -/
theorem agreeing_card {q r ℓ : ℕ} [DecidableEq K] (D : Fin q → Finset K)
    (hD : ∀ i, (D i).card ≤ ℓ) :
    (agreeing D r).card ≤ 2^q * (ℓ^r * Fintype.card K^(q-r)) := by
  classical
  let T := (univ : Finset (Fin q)).powersetCard r
  let box (s : Finset (Fin q)) := Fintype.piFinset (fun i => if i ∈ s then D i else univ)
  have hcover : agreeing D r ⊆ T.biUnion box := by
    intro y hy
    have hz : r ≤ (univ.filter fun i => y i ∈ D i).card := (Finset.mem_filter.mp (show y ∈ univ.filter (fun z : Fin q → K => r ≤ (univ.filter (fun i => z i ∈ D i)).card) from hy)).2
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hz
    refine mem_biUnion.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ s
    · simpa [hi] using (mem_filter.mp (hs hi)).2
    · simp [hi]
  have hbox (s : Finset (Fin q)) (hs : s ∈ T) : (box s).card ≤ ℓ^r * Fintype.card K^(q-r) := by
    have hc := (mem_powersetCard.mp hs).2
    dsimp only [box]
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ i : Fin q, (if i ∈ s then ℓ else Fintype.card K) := by
        apply prod_le_prod'
        intro i _
        by_cases hi : i ∈ s <;> simp [hi, hD i]
      _ = _ := by simp [Finset.prod_ite, Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset (subset_univ s), hc]
  calc
    _ ≤ (T.biUnion box).card := card_le_card hcover
    _ ≤ ∑ s ∈ T, (box s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ T, ℓ^r * Fintype.card K^(q-r) := sum_le_sum hbox
    _ ≤ _ := by
      simp only [sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (Finset.card_le_univ T).trans (by simp)


/-- Rectangles admitting a list family with more than `|K|^k` agreeing inputs. -/
def badRectangles (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] (q r ℓ k : ℕ) [Fintype (V →ₗ[K] (Fin q → K))] :
    Finset (V →ₗ[K] (Fin q → K)) := by
  classical
  exact univ.filter fun A => ∃ D : Fin q → Finset K, (∀ i, (D i).card ≤ ℓ) ∧
    Fintype.card K ^ k < (univ.filter fun x : V => A x ∈ agreeing D r).card

/-- Uniform finite-rectangle list recovery, with the quantifier over the list
family *inside* the bad event. The factor on the right counts every list
family and every ordered input tuple before applying the independent-image
estimate. The integer agreement threshold can be the ceiling of any fraction
of the rows. -/
theorem bad_fraction (q r ℓ k : ℕ) [Fintype (V →ₗ[K] (Fin q → K))] :
    ((badRectangles K V q r ℓ k).card : ℝ) / Fintype.card (V →ₗ[K] (Fin q → K)) ≤
      ((2 : ℝ) ^ Fintype.card K)^q * (Fintype.card V : ℝ)^k *
        ((2 : ℝ)^q * (ℓ^r * (Fintype.card K : ℝ)^(q-r)) / (Fintype.card K : ℝ)^q)^k := by
  classical
  let P := (Fin q → Finset K) × (Fin k → V)
  let M := V →ₗ[K] (Fin q → K)
  let U (z : P) : Finset M := if (∀ i, (z.1 i).card ≤ ℓ) ∧ LinearIndependent K z.2 then
    univ.filter (fun A : M => ∀ i, A (z.2 i) ∈ agreeing z.1 r) else ∅
  let B : ℝ := (2 : ℝ)^q * (ℓ^r * (Fintype.card K : ℝ)^(q-r)) / (Fintype.card K : ℝ)^q
  have hcover : badRectangles K V q r ℓ k ⊆ univ.biUnion U := by
    intro A hA
    obtain ⟨D, hD, hmany⟩ := (mem_filter.mp hA).2
    obtain ⟨x, hx, hxs⟩ := independent_words (K := K) _ k hmany
    refine mem_biUnion.mpr ⟨(D,x), mem_univ _, ?_⟩
    have hi : (∀ i, (D i).card ≤ ℓ) ∧ LinearIndependent K x := ⟨hD, hx⟩
    simpa [U, hi] using (fun j => (mem_filter.mp (hxs j)).2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsingle (z : P) : ((U z).card : ℝ) / Fintype.card M ≤ B^k := by
    dsimp only [U]
    split_ifs with hz
    · rw [independent_images z.2 hz.2 (agreeing z.1 r)]
      apply pow_le_pow_left₀ (by positivity)
      dsimp [B]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast agreeing_card z.1 hz.1
    · simpa using pow_nonneg hB k
  calc
    _ ≤ ((∑ z : P, (U z).card : ℕ):ℝ) / Fintype.card M := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ = ∑ z : P, ((U z).card : ℝ) / Fintype.card M := by rw [Nat.cast_sum, sum_div]
    _ ≤ ∑ _z : P, B^k := sum_le_sum (fun z _ => hsingle z)
    _ = _ := by simp [P, B, Fintype.card_finset]


section Alternating

open RandomForm
variable {I Q B : Type*} [LinearOrder I] [Fintype I] [Fintype Q] [DecidableEq Q]
  [Fintype B] [DecidableEq B]

/-- The independent entries of an alternating form used in a rectangular
off-diagonal block. Swapping the two indices cannot collide on disjoint rows
and columns. -/
def rectangleEdges (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j) :
    Q × B ↪ UpperPairs I where
  toFun z := if hz : row z.1 < col z.2 then ⟨(row z.1, col z.2),hz⟩
    else ⟨(col z.2, row z.1), lt_of_le_of_ne (le_of_not_gt hz) (h _ _).symm⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    dsimp only at he
    split_ifs at he with hi hi'
    · have he' := congrArg Subtype.val he
      exact Prod.ext (row.injective (congrArg Prod.fst he')) (col.injective (congrArg Prod.snd he'))
    · exact False.elim (h i j' (congrArg (fun e : UpperPairs I => e.val.1) he))
    · exact False.elim (h i' j (congrArg (fun e : UpperPairs I => e.val.1) he).symm)
    · have he' := congrArg Subtype.val he
      exact Prod.ext (row.injective (congrArg Prod.snd he')) (col.injective (congrArg Prod.fst he'))

def coordinateSplit {G T A : Type*} (e : T ↪ G) :
    (G → A) ≃ ((T → A) × ({i : G // i ∉ Set.range e} → A)) := by
  classical
  exact (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) (fun _ => A)).trans
    (Equiv.prodCongr ((Equiv.ofInjective e e.injective).symm.arrowCongr (Equiv.refl A)) (Equiv.refl _))

private def signedShift (forward : Prop) [Decidable forward] (c : K) : K ≃ K where
  toFun x := (if forward then x else -x) + c
  invFun y := if forward then y - c else -(y-c)
  left_inv x := by by_cases h : forward <;> simp [h]
  right_inv x := by by_cases h : forward <;> simp [h]

/-- Raw query-by-added entries, with their alternating signs, and the
deterministic correction computed from all entries outside the rectangle. -/
def correctedRectangle (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j)
    (C : ({e // e ∉ Set.range (rectangleEdges row col h)} → K) → Matrix Q B K)
    (J : UpperPairs I → K) : Matrix Q B K :=
  fun i j => (if row i < col j then J (rectangleEdges row col h (i,j))
    else -J (rectangleEdges row col h (i,j))) + C (fun e => J e.val) i j

omit [DecidableEq Q] in
/-- Even after any deterministic Schur correction from the untouched
entries, the rectangle of a uniform alternating form has exactly the uniform
law on linear maps. The quantifiers allow `C` to depend on the chosen core
minor and all entries crossing it. -/
theorem corrected_fraction (row : Q ↪ I) (col : B ↪ I) (h : ∀ i j, row i ≠ col j)
    (C : ({e // e ∉ Set.range (rectangleEdges row col h)} → K) → Matrix Q B K)
    [Fintype ((B → K) →ₗ[K] (Q → K))] (E : Finset ((B → K) →ₗ[K] (Q → K)))
    [DecidableEq ((B → K) →ₗ[K] (Q → K))] :
    ((univ.filter (fun J => (correctedRectangle row col h C J).toLin' ∈ E)).card:ℝ) /
      Fintype.card (UpperPairs I → K) = (E.card:ℝ) / Fintype.card ((B → K) →ₗ[K] (Q → K)) := by
  classical
  let edges := rectangleEdges row col h
  let Extra := {e : UpperPairs I // e ∉ Set.range edges} → K
  let M := (B → K) →ₗ[K] (Q → K)
  let twist (o : Extra) : (Q × B → K) ≃ M :=
    (Equiv.piCongrRight (fun z : Q × B => signedShift (row z.1 < col z.2) (C o z.1 z.2))).trans
    ((Equiv.curry Q B K).trans Matrix.toLin'.toEquiv)
  let F : (UpperPairs I → K) ≃ M × Extra :=
    (coordinateSplit edges).trans ((Equiv.prodComm _ _).trans
      ((Equiv.prodCongrRight twist).trans (Equiv.prodComm _ _)))
  have heq (J : UpperPairs I → K) : (F J).1 = (correctedRectangle row col h C J).toLin' := rfl
  have hcard : (univ.filter (fun J => (correctedRectangle row col h C J).toLin' ∈ E)).card =
      (E ×ˢ (univ : Finset Extra)).card := by
    apply Finset.card_equiv F
    intro J
    simp [heq]
  have hdim : Fintype.card (UpperPairs I → K) = Fintype.card M * Fintype.card Extra := by
    simpa using Fintype.card_congr F
  rw [hcard, hdim, Finset.card_product, Finset.card_univ]
  push_cast
  have hExtra : (Fintype.card Extra : ℝ) ≠ 0 := by
    letI : Nonempty Extra := ⟨fun _ => 0⟩
    exact_mod_cast Fintype.card_ne_zero (α := Extra)
  change _ / ((Fintype.card M : ℝ) * (Fintype.card Extra : ℝ)) = _ / (Fintype.card M : ℝ)
  rw [mul_div_mul_right _ _ hExtra]

end Alternating


/-- The explicit list-recovery exponent in the supplement. The dimension
and threshold inequalities are written without division to include zero
rows in the boundary cases. -/
theorem finite_tail_constant {p b q r ℓ k m : ℕ}
    (hp : 0 < p) (hl : 0 < ℓ) (hL : 2000 ≤ Real.log (p : ℝ))
    (hlen : Real.log (ℓ:ℝ) ≤ (7/8:ℝ)*Real.log (p:ℝ)+Real.log 2)
    (hrows : (48:ℝ)/100*m ≤ q) (hdim : (b:ℝ)*Real.log (p:ℝ) ≤ (78:ℝ)/10*m)
    (hr : (9:ℝ)/100*q ≤ r) (hrq : r ≤ q) (hk : 300*(p:ℝ) ≤ (k:ℝ)*Real.log (p:ℝ)) :
    ((2:ℝ)^p)^q * ((p:ℝ)^b)^k *
      ((2:ℝ)^q * ((ℓ:ℝ)^r*(p:ℝ)^(q-r)) / (p:ℝ)^q)^k ≤ Real.exp (-10*(m:ℝ)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hl' : (0:ℝ) < ℓ := by exact_mod_cast hl
  have hlog2 : Real.log 2 ≤ (694:ℝ)/1000 := by linarith [Real.log_two_lt_d9]
  have hcoeff : 0 ≤ Real.log (p:ℝ)/8 - Real.log 2 := by linarith
  have hprod : ((9:ℝ)/100*q)*(Real.log (p:ℝ)/8 - Real.log 2) ≤
      (r:ℝ)*(Real.log (p:ℝ)-Real.log (ℓ:ℝ)) :=
    mul_le_mul hr (by linarith) hcoeff (by positivity)
  have hdim' : (b:ℝ)*Real.log (p:ℝ) ≤ (65:ℝ)/4*q := by linarith
  have hexponent : (27:ℝ)/10000*q*Real.log (p:ℝ) ≤
      (r:ℝ)*(Real.log (p:ℝ)-Real.log (ℓ:ℝ)) - q*Real.log 2 - b*Real.log (p:ℝ) := by
    have t1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg q : (0:ℝ) ≤ q)
    have t2 := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg q : (0:ℝ) ≤ q)
    nlinarith only [t1,t2,hprod,hdim']
  have hn : (2000:ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos hp']
  have htotal : (q:ℝ)*p*Real.log 2 -
      k*((r:ℝ)*(Real.log (p:ℝ)-Real.log (ℓ:ℝ)) - q*Real.log 2 - b*Real.log (p:ℝ)) ≤ -10*(m:ℝ) := by
    have t1 := mul_le_mul_of_nonneg_left hexponent (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have t2 := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg q : (0:ℝ) ≤ q)
    have t3 := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (q:ℝ)*p by positivity)
    have t4 := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg q : (0:ℝ) ≤ q)
    nlinarith only [t1,t2,t3,t4,hrows]
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_exp]
  repeat first | rw [Real.log_mul (by positivity) (by positivity)] |
               rw [Real.log_div (by positivity) (by positivity)] | rw [Real.log_pow]
  rw [Nat.cast_sub hrq]
  linarith only [htotal]


/-- The bad event is defined using the actual corrected rectangular linear
map, on the same space of random alternating forms. -/
def badOn {m q b : ℕ} (row : Fin q ↪ Fin m) (col : Fin b ↪ Fin m)
    (disj : ∀ i j, row i ≠ col j)
    (C : ({e // e ∉ Set.range (rectangleEdges row col disj)} → K) → Matrix (Fin q) (Fin b) K)
    (r ℓ k : ℕ) : Finset (RandomForm.UpperPairs (Fin m) → K) := by
  classical
  exact univ.filter fun J => ∃ D : Fin q → Finset K, (∀ i, (D i).card ≤ ℓ) ∧
    Fintype.card K ^ k < (univ.filter fun x : Fin b → K =>
      (correctedRectangle row col disj C J).toLin' x ∈ agreeing D r).card

/-- For a fixed disjoint assignment of query and added coordinates, the
supplement's failure bound holds even when the Schur correction is computed
from the rest of the form. -/
theorem schur_bad_fraction {m q b r ℓ k : ℕ} (row : Fin q ↪ Fin m) (col : Fin b ↪ Fin m)
    (disj : ∀ i j, row i ≠ col j)
    (C : ({e // e ∉ Set.range (rectangleEdges row col disj)} → K) → Matrix (Fin q) (Fin b) K)
    (hl : 0 < ℓ) (hL : 2000 ≤ Real.log (Fintype.card K : ℝ))
    (hlen : Real.log (ℓ:ℝ) ≤ (7/8:ℝ)*Real.log (Fintype.card K:ℝ)+Real.log 2)
    (hrows : (48:ℝ)/100*m ≤ q)
    (hdim : (b:ℝ)*Real.log (Fintype.card K:ℝ) ≤ (78:ℝ)/10*m)
    (hr : (9:ℝ)/100*q ≤ r) (hrq : r ≤ q)
    (hk : 300*(Fintype.card K:ℝ) ≤ (k:ℝ)*Real.log (Fintype.card K:ℝ)) :
    ((badOn row col disj C r ℓ k).card : ℝ) / Fintype.card (RandomForm.UpperPairs (Fin m) → K) ≤
      Real.exp (-10*(m:ℝ)) := by
  classical
  letI : Fintype ((Fin b → K) →ₗ[K] (Fin q → K)) :=
    Fintype.ofEquiv (Matrix (Fin q) (Fin b) K) Matrix.toLin'.toEquiv
  let E := badRectangles K (Fin b → K) q r ℓ k
  have heq : badOn row col disj C r ℓ k = univ.filter (fun J =>
      (correctedRectangle row col disj C J).toLin' ∈ E) := by
    ext J
    simp [badOn, E, badRectangles]
  rw [heq, corrected_fraction]
  have hc := bad_fraction (K := K) (V := Fin b → K) q r ℓ k
  apply hc.trans
  simpa using finite_tail_constant Fintype.card_pos hl hL hlen hrows hdim hr hrq hk


/-- One assignment describes the query and added coordinates and the
correction determined by the entries outside that rectangle. -/
structure Assignment (K : Type*) (m : ℕ) where
  queries : ℕ
  added : ℕ
  threshold : ℕ
  row : Fin queries ↪ Fin m
  col : Fin added ↪ Fin m
  disjoint : ∀ i j, row i ≠ col j
  correction : ({e // e ∉ Set.range (rectangleEdges row col disjoint)} → K) →
    Matrix (Fin queries) (Fin added) K

/-- One set of alternating forms gives list recovery simultaneously for
every regular assignment. Four colors allow a core, added set, query set
and unused coordinates. The choice of an assignment may depend on the form
after it is drawn. -/
theorem simultaneous_schur [DecidableEq K] {m ℓ k : ℕ} (scheme : (Fin m → Fin 4) → Assignment K m)
    (regular : Finset (Fin m → Fin 4)) (hl : 0 < ℓ)
    (hL : 2000 ≤ Real.log (Fintype.card K : ℝ))
    (hlen : Real.log (ℓ:ℝ) ≤ (7/8:ℝ)*Real.log (Fintype.card K:ℝ)+Real.log 2)
    (hk : 300*(Fintype.card K:ℝ) ≤ (k:ℝ)*Real.log (Fintype.card K:ℝ))
    (hsizes : ∀ a ∈ regular, (48:ℝ)/100*m ≤ (scheme a).queries ∧
       ((scheme a).added:ℝ)*Real.log (Fintype.card K:ℝ) ≤ (78:ℝ)/10*m ∧
       (9:ℝ)/100*(scheme a).queries ≤ (scheme a).threshold ∧ (scheme a).threshold ≤ (scheme a).queries) :
    ∃ G : Finset (RandomForm.UpperPairs (Fin m) → K),
      (Gᶜ.card:ℝ) / Fintype.card (RandomForm.UpperPairs (Fin m) → K) ≤
        (4:ℝ)^m * Real.exp (-10*(m:ℝ)) ∧
      ∀ J ∈ G, ∀ a ∈ regular, J ∉ badOn (scheme a).row (scheme a).col
        (scheme a).disjoint (scheme a).correction (scheme a).threshold ℓ k := by
  classical
  let bad (a : Fin m → Fin 4) := badOn (scheme a).row (scheme a).col
    (scheme a).disjoint (scheme a).correction (scheme a).threshold ℓ k
  let total : ℝ := Fintype.card (RandomForm.UpperPairs (Fin m) → K)
  refine ⟨(regular.biUnion bad)ᶜ, ?_, ?_⟩
  · rw [compl_compl]
    have single (a) (ha : a ∈ regular) : ((bad a).card:ℝ)/total ≤ Real.exp (-10*(m:ℝ)) := by
      obtain ⟨hq, hb, hr, hrq⟩ := hsizes a ha
      exact schur_bad_fraction _ _ _ _ hl hL hlen hq hb hr hrq hk
    calc
      _ ≤ ((∑ a ∈ regular, (bad a).card : ℕ):ℝ)/total := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast card_biUnion_le (s := regular) (t := bad)
      _ = ∑ a ∈ regular, ((bad a).card:ℝ)/total := by rw [Nat.cast_sum, sum_div]
      _ ≤ ∑ _a ∈ regular, Real.exp (-10*(m:ℝ)) := sum_le_sum single
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact_mod_cast regular.card_le_univ.trans (by simp : Fintype.card (Fin m → Fin 4) ≤ 4^m)
  · intro J hJ a ha hbad
    exact mem_compl.mp hJ (mem_biUnion.mpr ⟨a, ha, hbad⟩)

end Nonadditivity.ListRecovery
