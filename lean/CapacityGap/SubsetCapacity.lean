import CapacityGap.LocalChart
import CapacityGap.ListMoment
import CapacityGap.FlagEntropy
import CapacityGap.TensorFlags
import Nonadditivity.ConjugateChannel
import Nonadditivity.BellOutput

/-! The physical flagged list channel and its all-blocklength converse. -/
noncomputable section
namespace Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
abbrev Flag (p h : ℕ) [NeZero p] := ↥((Finset.univ : Finset (ZMod p)).powersetCard h)

theorem flag_card (L : Flag p h) : L.val.card = h := (Finset.mem_powersetCard.mp L.property).2

theorem flag_count (p h : ℕ) [NeZero p] : Fintype.card (Flag p h) = p.choose h := by
  simp [Flag,ZMod.card]

abbrev Noise {ι : Type*} (L : ι → Flag p h) := (i : ι) → ↥(L i).val

theorem noise_card {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → Flag p h) : Fintype.card (Noise L) = h^Fintype.card ι := by
  simp only [Noise,Fintype.card_pi,Fintype.card_coe,flag_card,Finset.prod_const,Finset.card_univ]

theorem noise_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : 0 < h) (L : ι → Flag p h) : Nonempty (Noise L) :=
  Fintype.card_pos_iff.mp ((noise_card L).symm ▸ pow_pos hh _)

def conditional {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : 0 < h) (L : ι → Flag p h)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) := by
  letI := noise_nonempty hh L
  exact KrausChannel.uniformUnitary (fun y : Noise L => U (fun i => (y i).val))

theorem character {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → Flag p h) (v : ι → ZMod p) :
    (∑ y : Noise L, ZMod.stdAddChar (∑ i, (y i).val * v i))/(Fintype.card (Noise L):ℂ) =
      ∏ i, ListMoment.coefficient h (L i) (v i) := by
  have addchar (s : Finset ι) (f : ι → ZMod p) : ZMod.stdAddChar (∑ i ∈ s, f i) =
      ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih => simp [his,AddChar.map_add_eq_mul,ih]
  simp_rw [addchar]
  rw [←Fintype.prod_sum (fun i (y : ↥(L i).val) => ZMod.stdAddChar (y.val*v i))]
  simp only [ListMoment.coefficient,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,noise_card,Nat.cast_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.sum_coe_sort (L i).val (fun x => ZMod.stdAddChar (x*v i))]
  simp only [mul_comm]

/-- The exact fixed-list Kraus channel has the physical Fourier coefficient
needed for random-list attenuation, including zero frequencies. -/
theorem action {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : 0<h) (L : ι → Flag p h)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) (W : (ι → ZMod p) → Matrix d d ℂ)
    (hc : ∀ y v, (U y : Matrix d d ℂ)ᴴ*W v*(U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v) (X : Matrix d d ℂ) (v : ι → ZMod p) :
    (((conditional hh L U).map X)*W v).trace =
      (∏ i, ListMoment.coefficient h (L i) (v i))*(X*W v).trace := by
  letI := noise_nonempty hh L
  have each (y : ι → ZMod p) :
      ((U y : Matrix d d ℂ)*X*(U y : Matrix d d ℂ)ᴴ*W v).trace =
        ZMod.stdAddChar (∑ i,y i*v i)*(X*W v).trace := by
    calc
      _ = (X*((U y : Matrix d d ℂ)ᴴ*W v*(U y : Matrix d d ℂ))).trace := by
        rw [show (U y : Matrix d d ℂ)*X*(U y : Matrix d d ℂ)ᴴ*W v =
          (U y : Matrix d d ℂ)*(X*((U y : Matrix d d ℂ)ᴴ*W v)) by simp only [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc]; simp
  simp only [conditional,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,each,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast]
  rw [←character L v]
  simp only [←mul_assoc,←Finset.sum_mul,←Finset.mul_sum]
  ring

/-- The averaged physical entropy deficit of a list output is bounded by
the radial logarithmic moment of the entangled input. -/
theorem conditional_deficit [Nonempty d] (hp : 1<p) (hh : 0<h) (hhp : h≤p)
    (S : PhysicalSprinkling.System p N d) (ρ : DensityMatrix d) (R : ℝ)
    (rad : let u := ((p:ℝ)-h)/((h:ℝ)*((p:ℝ)-1))
      (∑ v, u^(Finset.univ.filter (fun i => v i ≠ 0)).card*Complex.normSq (ρ.matrix*S.W v).trace) ≤ Real.exp R) :
    let C := ((p.choose h:ℕ):ℝ)^N
    (∑ L : Fin N → Flag p h, (Real.log (Fintype.card d)-((conditional hh L S.U).output ρ).vonNeumann)/C) ≤ R := by
  let C := ((p.choose h:ℕ):ℝ)^N
  let I := Fin N → Flag p h
  have hc : 0<C := pow_pos (Nat.cast_pos.mpr (Nat.choose_pos hhp)) _
  have card : (Fintype.card I:ℝ) = C := by simp [I,C]
  letI : Nonempty I := Fintype.card_pos_iff.mp (Nat.cast_pos.mp (card.trans_gt hc))
  let w (_ : I) : ℝ := 1/C
  have wt : ∑ L : I,w L=1 := by simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card]; field_simp
  let s := fun L : I => (conditional hh L S.U).output ρ
  let F := fun L : I => (Fintype.card d:ℝ)*(s L).purity
  have hd : (0:ℝ)<Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have jf := Tilt.changeOfMeasure w w F (fun _ => one_div_pos.mpr hc) (fun _ => one_div_pos.mpr hc)
    (fun L => mul_pos hd (s L).purity_pos) wt
  have self (i : I) : w i / w i = 1 := div_self (one_div_pos.mpr hc).ne'
  simp only [self,Real.log_one,mul_zero,Finset.sum_const_zero,zero_add] at jf
  have pur := ListMoment.expected_normalized_purity hp hh hhp S.W S.card S.orth ρ s
    (fun L v => action hh L S.U S.W S.conj ρ.matrix v)
  rw [Fintype.card_fin] at pur
  have fit : (∑ L, w L*F L) ≤ Real.exp R := by
    change (∑ L : I, (1/C)*((Fintype.card d:ℝ)*(s L).purity)) ≤ _
    simpa only [one_div,div_eq_inv_mul,C,mul_one] using pur.le.trans rad
  have H := jf.trans ((Real.log_le_iff_le_exp (Finset.sum_pos (fun L _ => mul_pos (one_div_pos.mpr hc)
    (mul_pos hd (s L).purity_pos)) Finset.univ_nonempty)).2 fit)
  apply le_trans (Finset.sum_le_sum (fun L _ => ?_)) H
  change (Real.log (Fintype.card d)-(s L).vonNeumann)/C ≤ (1/C)*Real.log ((Fintype.card d:ℝ)*(s L).purity)
  rw [Real.log_mul hd.ne' (s L).purity_pos.ne',one_div,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [(s L).vonNeumann_ge_neg_log_purity]) (inv_nonneg.mpr hc.le)


/-- A deterministic enumeration of each reported list. The draw r is uniform. -/
def pick (L : Flag p h) : Fin h ≃ ↥L.val :=
  (Fintype.equivFinOfCardEq (by simpa using flag_card L)).symm

def word {ι : Type*} (L : ι → Flag p h) (r : ι → Fin h) : ι → ZMod p := fun i => (pick (L i) (r i)).val

def prob (G : Type*) [Fintype G] (_ : G) : ℝ := (Fintype.card G:ℝ)⁻¹

theorem prob_sum (G : Type*) [Fintype G] [Nonempty G] : ∑ k : G, prob G k = 1 := by
  simp [prob,Fintype.card_ne_zero]

/-- A uniform classical flag F and an independent uniform hidden sample Y. -/
def pairChannel {F Y : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype Y] [Nonempty Y]
    (A : F → Y → unitary (Matrix d d ℂ)) : KrausChannel d (F × d) (F × Y) :=
  Flagged.channel (prob (F × Y)) (fun _ => by dsimp [prob]; positivity) (prob_sum _) (fun k => A k.1 k.2) Prod.fst

theorem pair_entry {F Y : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype Y] [Nonempty Y]
    (A : F → Y → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ) (a b : F) (i j : d) :
    ((pairChannel A).map X) (a,i) (b,j) = if a=b then (Fintype.card F:ℂ)⁻¹ *
      ((KrausChannel.uniformUnitary (A a)).map X) i j else 0 := by
  rw [pairChannel,Flagged.channel_entry]
  split_ifs with eq
  · subst b
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp only [prob,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_natCast,
        Fintype.card_prod,Nat.cast_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [if_true,Complex.ofReal_mul,Complex.ofReal_natCast,mul_inv_rev,one_div]
      ring
    · intro c _ hca
      simp [hca]
    · simp
  · rfl

theorem nonempty_flags (hhp : h≤p) : Nonempty (Flag p h) :=
  Fintype.card_pos_iff.mp ((flag_count p h).symm ▸ Nat.choose_pos hhp)

/-- The actual second channel on a full displacement register, with conjugate
physical Weyl matrices and independent reported lists. -/
def partner {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty d] (hh : 0<h) (hhp : h≤p)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → Flag p h) × d) ((ι → Flag p h) × (ι → Fin h)) := by
  letI := nonempty_flags hhp
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  exact pairChannel (fun L r => BellOutput.conjugateUnitary (U (word L r)))

theorem partner_entry {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty d] (hh : 0<h) (hhp : h≤p)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ) (L M : ι → Flag p h) (i j : d) :
    ((partner hh hhp U).map X) (L,i) (M,j) = if L=M then
      ((p.choose h:ℂ)^Fintype.card ι)⁻¹ * ∑ r : ι → Fin h, ((h:ℂ)^Fintype.card ι)⁻¹ *
        (((BellOutput.conjugateUnitary (U (word L r)) : Matrix d d ℂ)*X*
          (BellOutput.conjugateUnitary (U (word L r)) : Matrix d d ℂ)ᴴ) i j) else 0 := by
  letI := nonempty_flags hhp
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  rw [partner,pair_entry]
  simp [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]


theorem picked_entropy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty d] (hh : 0<h)
    (L : ι → Flag p h) (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) (ρ : DensityMatrix d) :
    letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
    ((KrausChannel.uniformUnitary (fun r => BellOutput.conjugateUnitary (U (word L r)))).output ρ).vonNeumann =
      ((conditional hh L U).output ρ.conjugate).vonNeumann := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  let E : (ι → Fin h) ≃ Noise L := Equiv.piCongrRight fun i => pick (L i)
  let S := KrausChannel.uniformUnitary (fun r => BellOutput.conjugateUnitary (U (word L r)))
  let T := (conditional hh L U).conjugate
  have same (r : ι → Fin h) : S.kraus r = T.kraus (E r) := by
    ext i j : 1
    change (Real.sqrt (1/(Fintype.card (ι → Fin h):ℝ)):ℂ) * star ((U (word L r) : Matrix d d ℂ) i j) =
      star ((Real.sqrt (1/(Fintype.card (Noise L):ℝ)):ℂ) *((U (fun k => ((E r) k).val) : Matrix d d ℂ) i j))
    rw [←Fintype.card_congr E,star_mul',Complex.star_def,Complex.conj_ofReal]
    rfl
  have eq : S.output ρ = T.output ρ := DensityMatrix.ext (KrausChannel.map_eq_of_kraus_equiv T S E.symm same ρ.matrix)
  change (S.output ρ).vonNeumann=_
  rw [eq]
  exact KrausChannel.conjugate_output_entropy_all _ _

/-- A bound on the mean conditional deficit of the listed true outputs bounds
the actual Holevo information of the channel with orthogonal list flags. -/
theorem pair_holevo {F Y : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype Y] [Nonempty Y]
    [Nonempty d] (A : F → Y → unitary (Matrix d d ℂ)) (R : ℝ)
    (bound : ∀ ρ : DensityMatrix d, (∑ f, (Real.log (Fintype.card d)-
      ((KrausChannel.uniformUnitary (A f)).output ρ).vonNeumann)/(Fintype.card F:ℝ)) ≤ R) :
    (pairChannel A).holevo ≤ R := by
  let w := prob F
  let T := pairChannel A
  let s := fun f ρ => (KrausChannel.uniformUnitary (A f)).output ρ
  have hw (f : F) : 0 ≤ w f := inv_nonneg.mpr (Nat.cast_nonneg _)
  have entropy (ρ : DensityMatrix d) : (T.output ρ).vonNeumann =
      shannon w+∑ f, w f*(s f ρ).vonNeumann := by
    apply FlagEntropy.entropy_of_flags w hw (prob_sum _) (fun f => s f ρ) (T.output ρ)
    · intro f i j
      simp only [T,s,KrausChannel.output_matrix,pair_entry,if_true,w,prob,Complex.ofReal_inv,Complex.ofReal_natCast]
    · intro f f' h i j
      simp only [KrausChannel.output_matrix,T,pair_entry,if_neg h]
  let hi := shannon w+Real.log (Fintype.card d)
  have avg (t : ℝ) : (∑ f : F, w f*t) = t := by rw [←Finset.sum_mul,prob_sum,one_mul]
  have raw := FlagEntropy.range_holevo T (hi-R) hi (fun ρ => by
    rw [entropy ρ]
    have lo : (∑ f,w f*(Real.log (Fintype.card d)-(s f ρ).vonNeumann)) ≤ R := by
      simpa only [w,prob,div_eq_inv_mul,s] using bound ρ
    simp only [mul_sub,Finset.sum_sub_distrib,avg] at lo
    have up := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => mul_le_mul_of_nonneg_left
      (s f ρ).vonNeumann_le_log_dim (hw f))
    rw [avg] at up
    dsimp [hi]; constructor <;> linarith only [lo,up])
  linarith only [raw]

/-- The physical one-register partner converse for arbitrary entangled input. -/
theorem partner_holevo [Nonempty d] (hp : 1<p) (hh : 0<h) (hhp : h≤p)
    (S : PhysicalSprinkling.System p N d) (R : ℝ) (rad : ∀ ρ : DensityMatrix d,
      let u := ((p:ℝ)-h)/((h:ℝ)*((p:ℝ)-1))
      (∑ v, u^(Finset.univ.filter (fun i => v i ≠ 0)).card*Complex.normSq (ρ.matrix*S.W v).trace) ≤ Real.exp R) :
    (partner hh hhp S.U).holevo ≤ R := by
  letI := nonempty_flags hhp
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  apply pair_holevo _ R
  intro ρ
  simp_rw [picked_entropy hh]
  simpa only [Fintype.card_fun, Fintype.card_fin, flag_count, Nat.cast_pow] using
    conditional_deficit hp hh hhp S ρ.conjugate R (rad ρ.conjugate)


end Nonadditivity.SubsetCapacity
