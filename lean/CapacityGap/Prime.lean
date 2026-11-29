import Mathlib.NumberTheory.LucasPrimality

namespace Nonadditivity

/-! The supplement's example has `p - 1 = 2^2886 · 3 · 13 · 31`. Base 5
witnesses Lucas's criterion for all four prime divisors. Modular squaring keeps
the integers in the kernel's numerical checks small. -/

set_option exponentiation.threshold 3000
set_option maxRecDepth 50000

private def modulus : ℕ := 1209 * 2 ^ 2886 + 1

/-- After `k` squarings this is the residue of `a^(2^k)` modulo `n`. -/
private def squares (n a : ℕ) : ℕ → ℕ
  | 0 => a % n
  | k + 1 => (squares n a k) ^ 2 % n

private theorem cast_squares (n a k : ℕ) :
    ((squares n a k : ℕ) : ZMod n) = (a : ZMod n) ^ (2 ^ k) := by
  induction k with
  | zero => simp [squares, ZMod.natCast_mod]
  | succ k ih =>
    rw [squares, ZMod.natCast_mod, Nat.cast_pow, ih, ← pow_mul, pow_succ]

private theorem five_pow (n c : ℕ) :
    (5 : ZMod n) ^ (c * 2 ^ 2885) =
      ((squares n (5 ^ c) 2885 : ℕ) : ZMod n) := by
  rw [cast_squares, Nat.cast_pow, Nat.cast_ofNat, pow_mul]

private theorem check_one (n e c : ℕ) (he : e = c * 2 ^ 2885)
    (hv : squares n (5 ^ c) 2885 = 1) : (5 : ZMod n) ^ e = 1 := by
  rw [he, five_pow, hv, Nat.cast_one]

private theorem check_ne_one (n e c : ℕ) [NeZero n] (hn : 1 < n)
    (he : e = c * 2 ^ 2885) (hv : squares n (5 ^ c) 2885 % n ≠ 1) :
    (5 : ZMod n) ^ e ≠ 1 := by
  rw [he, five_pow]
  intro h
  apply hv
  simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using
    congrArg ZMod.val h

private theorem prime_divisors {q : ℕ} (hq : q.Prime) (hd : q ∣ modulus - 1) :
    q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 31 := by
  change q ∣ (3 * 13 * 31) * 2 ^ 2886 at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)))
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))

/-- The explicit prime used in the quantitative capacity-gap supplement. -/
theorem examplePrime_prime : Nat.Prime (1209 * 2 ^ 2886 + 1) := by
  apply lucas_primality modulus 5
  · exact check_one modulus _ 2418 (by rfl) (by rfl)
  · intro q hq hd
    haveI : NeZero modulus := ⟨by decide⟩
    have hn : 1 < modulus := by decide
    rcases prime_divisors hq hd with rfl | rfl | rfl | rfl
    · apply check_ne_one modulus _ 1209 hn (by rfl)
      -- This is the supplement's congruence 5^((p-1)/2) ≡ -1 mod p.
      rw [show squares modulus (5 ^ 1209) 2885 = modulus - 1 from rfl]
      decide
    · exact check_ne_one modulus _ 806 hn (by rfl) (by decide)
    · exact check_ne_one modulus _ 186 hn (by rfl) (by decide)
    · exact check_ne_one modulus _ 78 hn (by rfl) (by decide)

end Nonadditivity
