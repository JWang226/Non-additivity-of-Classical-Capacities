import CapacityGap.SubsetCapacity

/-! The multiplier flags and the finite Kraus channel of the Nonadditive construction. -/

noncomputable section
namespace Nonadditivity.Dilation

open Channels
open scoped Matrix

variable {p h : ℕ} [Fact p.Prime]

/-- Each hidden index selects one of the first \(h\) multiples of its public
multiplier, starting with zero. -/
def word {ι : Type*} (A : ι → (ZMod p)ˣ) (r : ι → Fin h) : ι → ZMod p :=
  fun i => (A i : ZMod p) * ((r i).val : ZMod p)

/-- The dilation channel samples its multiplier and its hidden interval
index independently at each site. Only the multipliers appear in the output. -/
def partner {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
    [Nonempty d] (hh : 0 < h) (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → (ZMod p)ˣ) × d) ((ι → (ZMod p)ˣ) × (ι → Fin h)) := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  exact SubsetCapacity.pairChannel (fun A r => BellOutput.conjugateUnitary (U (word A r)))

/-- Distinct interval indices produce distinct field elements when \(h\le p\). -/
def symbolEmbedding (hhp : h ≤ p) (a : (ZMod p)ˣ) : Fin h ↪ ZMod p where
  toFun i := (a : ZMod p) * (i.val : ZMod p)
  inj' := by
    intro i j eq
    have hc : (i.val : ZMod p) = (j.val : ZMod p) := mul_left_cancel₀ a.ne_zero eq
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hhp),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hhp)] using congrArg ZMod.val hc

/-- The support of the hidden symbol reported by a multiplier flag. -/
def symbols (hhp : h ≤ p) (a : (ZMod p)ˣ) : Finset (ZMod p) :=
  Finset.univ.map (symbolEmbedding hhp a)

@[simp] theorem card_symbols (hhp : h ≤ p) (a : (ZMod p)ˣ) :
    (symbols hhp a).card = h := by simp [symbols]

def symbolEquiv (hhp : h ≤ p) (a : (ZMod p)ˣ) : Fin h ≃ ↥(symbols hhp a) :=
  Equiv.ofBijective
    (fun i => ⟨symbolEmbedding hhp a i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ eq => (symbolEmbedding hhp a).injective (congrArg Subtype.val eq),
      fun ⟨_, mem⟩ => by
        obtain ⟨i, _, eq⟩ := Finset.mem_map.mp mem
        exact ⟨i, Subtype.ext eq⟩⟩

@[simp] theorem symbolEquiv_val (hhp : h ≤ p) (a : (ZMod p)ˣ) (i : Fin h) :
    (symbolEquiv hhp a i).val = (a : ZMod p) * (i.val : ZMod p) := rfl

/-- Conditional Fourier coefficient at one site of the dilation channel. -/
def coefficient (h : ℕ) (a : (ZMod p)ˣ) (v : ZMod p) : ℂ :=
  (∑ r : Fin h, ZMod.stdAddChar (v * ((a : ZMod p) * (r.val : ZMod p)))) / (h : ℂ)

end Nonadditivity.Dilation
