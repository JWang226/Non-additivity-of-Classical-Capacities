import CapacityGap.DeterministicCatalogue
import Mathlib.Data.Nat.Log

/-! Placement of complete catalogues in the ambient alternating matrix.
The half-dimension `H` is used so that the padding consists of complete pairs. -/
namespace Nonadditivity.DeterministicCatalogue

open Matrix

def period (p h : ℕ) : ℕ := 2*h*count p h

/-- The logarithmic search bound includes every eligible positive width for odd primes. -/
def halfWidth (p H : ℕ) : ℕ :=
  Nat.findGreatest (fun h => period p h ≤ (2*H).sqrt) (Nat.log 2 (2*H)+1)

theorem width_fits (p H : ℕ) : period p (halfWidth p H) ≤ (2*H).sqrt :=
  Nat.findGreatest_spec (P := fun h => period p h ≤ (2*H).sqrt) (m := 0) (Nat.zero_le _) (by simp [period])

theorem count_lower (p : ℕ) (hp : 3 ≤ p) (h : ℕ) : 2^h ≤ count p h := by
  induction h with
  | zero => simp [count]
  | succ h ih =>
    have hp' : p ≤ p^(2*h+1) := le_self_pow₀ (by omega) (by omega)
    have hpow : 1 ≤ p^(2*h) := Nat.one_le_pow _ _ (by omega)
    have hmul := Nat.mul_le_mul ih hpow
    rw [Nat.mul_one] at hmul
    exact (pow_succ 2 h).le.trans (Nat.mul_le_mul hmul (by omega))

theorem width_maximal {p H h : ℕ} (hp : 3 ≤ p) (hh : period p h ≤ (2*H).sqrt) :
    h ≤ halfWidth p H := by
  apply Nat.le_findGreatest (P := fun x => period p x ≤ (2*H).sqrt) _ hh
  by_cases hz : h = 0
  · simp [hz]
  · have ha : count p h ≤ period p h := by
      unfold period
      simpa using Nat.mul_le_mul_right (count p h) (show 1 ≤ 2*h by omega)
    have he := Nat.le_log_of_pow_le (b := 2) (by decide)
      ((count_lower p hp h).trans (ha.trans (hh.trans (Nat.sqrt_le_self _))))
    omega

/-- Every prescribed catalogue width eventually fits. -/
theorem width_eventually {p H h : ℕ} (hp : 3 ≤ p) (large : (period p h)^2 ≤ 2*H) :
    h ≤ halfWidth p H := width_maximal hp (Nat.le_sqrt'.2 large)

def copies (p H : ℕ) : ℕ := H / (halfWidth p H * count p (halfWidth p H))

def paddingPairs (p H : ℕ) : ℕ := H % (halfWidth p H * count p (halfWidth p H))

theorem size (p H : ℕ) :
    copies p H * count p (halfWidth p H) * (2 * halfWidth p H) + paddingPairs p H*2 = 2*H := by
  have ha := Nat.div_add_mod H (halfWidth p H * count p (halfWidth p H))
  dsimp [copies, paddingPairs]
  linear_combination 2*ha

theorem padding_lt {p H : ℕ} (h : 0 < halfWidth p H * count p (halfWidth p H)) :
    2 * paddingPairs p H < period p (halfWidth p H) := by
  have he := Nat.mod_lt H h
  unfold paddingPairs period
  nlinarith

abbrev Key (p h q f : ℕ) :=
  (Fin (2*h) × (Fin q × Fin (count p h))) ⊕ (Fin 2 × Fin f)

private def flatKey (p h q f : ℕ) :
    Key p h q f ≃ Fin (q*count p h*(2*h) + f*2) :=
  (Equiv.sumCongr ((Equiv.prodComm _ _).trans ((Equiv.prodCongr finProdFinEquiv
    (Equiv.refl _)).trans finProdFinEquiv))
    ((Equiv.prodComm _ _).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Natural coordinate order: cycle, catalogue rank, local coordinate; then padding pairs. -/
def site (p H : ℕ) : Fin (2*H) ≃ Key p (halfWidth p H) (copies p H) (paddingPairs p H) :=
  ((flatKey _ _ _ _).trans (finCongr (size p H))).symm

variable (p : ℕ) [Fact p.Prime]

private def pad : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, -1; 1, 0]

private theorem pad_alt : Alternating (pad p) := by
  constructor
  · intro i; fin_cases i <;> simp [pad]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [pad]

private theorem pad_det : (pad p).det = 1 := by simp [pad, det_fin_two_of]

/-- The two-site padding block in the orientation of the entry oracle. -/
def paddingForm : Form (ZMod p) 2 :=
  ⟨pad p, pad_alt p, by rw [pad_det]; exact one_ne_zero⟩

private def blocks (h q f : ℕ) : Matrix (Key p h q f) (Key p h q f) (ZMod p) :=
  fromBlocks (blockDiagonal fun id : Fin q × Fin (count p h) => (catalogue p h id.2).val)
    0 0 (blockDiagonal fun _ : Fin f => pad p)

private theorem diagonal_alt {K ι κ : Type*} [Field K] [DecidableEq κ]
    (M : κ → Matrix ι ι K) (hM : ∀ i, Alternating (M i)) :
    Alternating (blockDiagonal M) := by
  constructor
  · rintro ⟨i,k⟩
    exact (blockDiagonal_apply_eq _ _ _ _).trans ((hM k).1 i)
  · rintro ⟨i,k⟩ ⟨j,l⟩
    by_cases he : k = l
    · subst l; simp [(hM k).2 i j]
    · simp [blockDiagonal_apply', he, Ne.symm he]

private theorem blocks_alt (h q f : ℕ) : Alternating (blocks p h q f) := by
  have h₁ := diagonal_alt (fun i : Fin q × Fin (count p h) => (catalogue p h i.2).val)
    (fun i => (catalogue p h i.2).property.1)
  have h₂ := diagonal_alt (fun _ : Fin f => pad p) (fun _ => pad_alt p)
  constructor
  · rintro (i|i)
    · exact h₁.1 i
    · exact h₂.1 i
  · rintro (i|i) (j|j)
    · exact h₁.2 i j
    · simp [blocks]
    · simp [blocks]
    · exact h₂.2 i j

private theorem blocks_nonsingular (h q f : ℕ) : (blocks p h q f).det ≠ 0 := by
  rw [blocks, det_fromBlocks_zero₂₁, det_blockDiagonal, det_blockDiagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (catalogue p h i.2).property.2))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => by simp [pad_det]))

/-- The ambient form in dimension `2*H`. The subtype certifies its alternation
and nonsingularity, including when all sites are padding. -/
def ambient (H : ℕ) : Form (ZMod p) (2*H) :=
  let M := blocks p (halfWidth p H) (copies p H) (paddingPairs p H)
  ⟨M.submatrix (site p H) (site p H),
    ⟨fun i => (blocks_alt p _ _ _).1 (site p H i),
     fun i j => (blocks_alt p _ _ _).2 (site p H i) (site p H j)⟩,
    by rw [det_submatrix_equiv_self]; exact blocks_nonsingular p _ _ _⟩

/-- Every copy contains the exact unranked form in its natural internal order. -/
theorem ambient_block (H : ℕ) (q : Fin (copies p H)) (k : Fin (count p (halfWidth p H)))
    (i j : Fin (2*halfWidth p H)) :
    (ambient p H).val ((site p H).symm (.inl (i,q,k))) ((site p H).symm (.inl (j,q,k))) =
      (catalogue p (halfWidth p H) k).val i j := by
  simp [ambient, blocks]


theorem ambient_padding_block (H : ℕ) (r : Fin (paddingPairs p H)) (i j : Fin 2) :
    (ambient p H).val ((site p H).symm (.inr (i,r))) ((site p H).symm (.inr (j,r))) =
      (paddingForm p).val i j := by simp [ambient, blocks, paddingForm]

theorem ambient_different_blocks (H : ℕ)
    (a b : Fin (copies p H) × Fin (count p (halfWidth p H))) (hab : a ≠ b)
    (i j : Fin (2*halfWidth p H)) :
    (ambient p H).val ((site p H).symm (.inl (i,a))) ((site p H).symm (.inl (j,b))) = 0 := by
  simp [ambient, blocks, blockDiagonal_apply', hab]

theorem ambient_different_padding (H : ℕ) (a b : Fin (paddingPairs p H)) (hab : a ≠ b) (i j : Fin 2) :
    (ambient p H).val ((site p H).symm (.inr (i,a))) ((site p H).symm (.inr (j,b))) = 0 := by
  simp [ambient, blocks, blockDiagonal_apply', hab]

theorem ambient_cross_padding (H : ℕ)
    (a : Fin (copies p H) × Fin (count p (halfWidth p H))) (i : Fin (2*halfWidth p H))
    (r : Fin (paddingPairs p H)) (j : Fin 2) :
    (ambient p H).val ((site p H).symm (.inl (i,a))) ((site p H).symm (.inr (j,r))) = 0 := by
  simp [ambient, blocks]

end Nonadditivity.DeterministicCatalogue
