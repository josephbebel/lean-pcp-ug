import UniqueGames.KhotODonnell.Computable.Graph
import Hardness.IndependentSetEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible

namespace UniqueGames.KhotODonnell.RamBlowup

open scoped BigOperators
open KhotODonnell.ComputableBlowup KhotODonnell.ComputableField
open Boolean.QuasirandomField KhotODonnell.Blowup

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- The rounding level, field exponent and unary field size for a fixed error budget. -/
theorem koFieldParameters_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {n : A → ℕ} (hn : ComputableInPolyTime n input encUnary) (t : ℚ) :
    ComputableInPolyTime (fun a => koLQ (n a) t) input encUnary ∧
    ComputableInPolyTime (fun a => koKQ (n a) t) input encUnary ∧
    ComputableInPolyTime (fun a => 2 ^ koKQ (n a) t) input encUnary := by
  let c := ⌈1 / t⌉₊
  have hn2 := (unary_pow 2).comp hn
  have hlevelInput := unary_add'
    (unary_mul' (unary_mul' (const 16) hn2) (const c)) (const 2)
  have hlevel : ComputableInPolyTime (fun a => koLQ (n a) t) input encUnary :=
    unary_add' (unary_log_two.comp hlevelInput) (const 1)
  have hlevelPower := binary_to_unary_bounded (binary_two_pow.comp hlevel)
    (unary_mul' (const 2) hlevelInput) (fun a => pow_logScale_le (n a) c)
  have hscaled := unary_mul' (unary_mul' (unary_mul' (const 64) hn2) hlevelPower) (const c)
  have hshiftInput := unary_add' ((unary_pow 2).comp hscaled) (const 1)
  have hfield : ComputableInPolyTime (fun a => koKQ (n a) t) input encUnary :=
    unary_add' hlevel (unary_add' (unary_log_two.comp hshiftInput) (const 1))
  have hwidth := binary_to_unary_bounded (binary_two_pow.comp hfield)
    (unary_mul' hlevelPower (unary_mul' (const 2) hshiftInput))
    (fun a => pow_fieldExp_le (n a) c)
  exact ⟨hlevel, hfield, hwidth⟩

/-! ## §0  The blow-up's edge predicate, as natural-number arithmetic

Everything in this section is about the *Lean* construction; no RAM appears.  The output is
`adjBitNat`, a function of naturals alone, together with `adjBitNat_eq_edgeBit` identifying it
with the adjacency bit of `koGraphAt` at the computable kernel.  §4's loop is proved to compute
`adjBitNat`, and this section is what makes that a statement about the blow-up. -/

/-! ### The index of a bit pattern -/

/-- **The index of a bit pattern** in `ComputableBlowup.natToBits`'s enumeration: the natural
number whose low `L` bits are `f`. -/
def patIdx (L : ℕ) (f : Fin L → Bool) : ℕ :=
  ∑ j : Fin L, (if f j then 1 else 0) * 2 ^ (j : ℕ)

/-- A `Bool` as an element of `Fin 2`, for the passage through `finFunctionFinEquiv`. -/
private def bitFin (b : Bool) : Fin 2 := if b then 1 else 0

lemma patIdx_eq_equiv (L : ℕ) (f : Fin L → Bool) :
    patIdx L f = (finFunctionFinEquiv (fun j => bitFin (f j)) : ℕ) := by
  rw [finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bitFin]
  by_cases h : f j <;> simp [h]

/-- The pattern index of an `L`-bit pattern is an `L`-bit number. -/
lemma patIdx_lt (L : ℕ) (f : Fin L → Bool) : patIdx L f < 2 ^ L := by
  rw [patIdx_eq_equiv]
  exact (finFunctionFinEquiv (fun j => bitFin (f j))).isLt

lemma div_mod_patIdx (L : ℕ) (f : Fin L → Bool) (j : Fin L) :
    patIdx L f / 2 ^ (j : ℕ) % 2 = (if f j then 1 else 0) := by
  have h2 := congrArg (Fin.val) (congrFun
    (finFunctionFinEquiv.symm_apply_apply (fun j => bitFin (f j))) j)
  rw [finFunctionFinEquiv_symm_apply_val, ← patIdx_eq_equiv] at h2
  rw [h2]
  simp only [bitFin]
  by_cases h : f j <;> simp [h]

lemma testBit_patIdx (L : ℕ) (f : Fin L → Bool) (j : Fin L) :
    (patIdx L f).testBit (j : ℕ) = f j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, div_mod_patIdx]
  by_cases h : f j <;> simp [h]

lemma natToBits_patIdx (L : ℕ) (f : Fin L → Bool) : natToBits L (patIdx L f) = f := by
  funext j
  exact testBit_patIdx L f j

lemma patIdx_natToBits {L i : ℕ} (hi : i < 2 ^ L) : patIdx L (natToBits L i) = i := by
  refine natToBits_injOn L ?_ ?_ ?_
  · simpa using patIdx_lt L (natToBits L i)
  · simpa using hi
  · exact natToBits_patIdx L (natToBits L i)

/-- **The pattern test is an inequality on the pattern index.**  This is what lets §3 avoid
materialising the pattern set: `patternsOfCard L m` is the first `m` patterns, so membership is
`patIdx < m`. -/
theorem mem_patternsOfCard_iff {L m : ℕ} (hm : m ≤ 2 ^ L) (f : Fin L → Bool) :
    f ∈ patternsOfCard L m ↔ patIdx L f < m := by
  constructor
  · intro hf
    rw [patternsOfCard, Finset.mem_image] at hf
    obtain ⟨i, hi, hif⟩ := hf
    rw [Finset.mem_range] at hi
    rw [← hif, patIdx_natToBits (lt_of_lt_of_le hi hm)]
    exact hi
  · intro hf
    rw [patternsOfCard, Finset.mem_image]
    exact ⟨patIdx L f, Finset.mem_range.mpr hf, natToBits_patIdx L f⟩

/-! ### The level bits of the computable field, as natural-number arithmetic

`QuasirandomField.bits κ a b j` is `κ.phi (a * κ.alpha j * b)`.  At
`κ = ComputableField.koFieldKernel L k` the functional `phi` is the constant coefficient
(`phiF x = x.val.testBit 0`) and the level `alpha j` is the monomial `X ^ j` (bit pattern
`2 ^ j`), so the whole thing is two `ComputableField.mulN`s and a parity test. -/

/-- **One level bit**, as arithmetic on naturals: the constant coefficient of
`a · X ^ j · b` in `ZMod 2[X] / (M)`. -/
def fieldBit (k M av bv j : ℕ) : ℕ := mulN k M (mulN k M av (2 ^ j)) bv % 2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- A shift followed by conditional reduction of a binary coefficient word. -/
theorem xtimes_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => xtimes p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encNat encNat)) encNat := by
  let words := encPair encNat encNat
  have hk := fst encUnary words
  have hwords := snd encUnary words
  have hshift := binary_add' hwords.snd' hwords.snd'
  have hpower := binary_two_pow.comp hk
  apply ((binary_lt' hshift hpower).ite' hshift (binary_xor' hshift hwords.fst')).of_enc_eq
  intro p
  simp [xtimes, two_mul]

/-- Consume one coefficient of the multiplier and update the accumulated field product. -/
def mulLoopStep (k m : ℕ) (state : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (a, b, acc) := state
  (a / 2, xtimes k m b, acc ^^^ (if a.testBit 0 then b else 0))

theorem mulLoopStep_iterate (k m steps a b acc : ℕ) :
    ((mulLoopStep k m)^[steps] (a, b, acc)).2.2 = acc ^^^ mulAux k m steps a b := by
  induction steps generalizing a b acc with
  | zero => simp [mulAux]
  | succ steps ih =>
    rw [Function.iterate_succ_apply, mulLoopStep, ih, mulAux, Nat.xor_assoc]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem mulLoopStep_computableInPolyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      mulLoopStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) (encPair encNat (encPair encNat encNat)))
      (encPair encNat (encPair encNat encNat)) := by
  let params := encPair encUnary encNat
  let state := encPair encNat (encPair encNat encNat)
  have hp := fst params state
  have hs := snd params state
  have ha := hs.fst'
  have hb := hs.snd'.fst'
  have hacc := hs.snd'.snd'
  have hshift := xtimes_computableInPolyTime.comp (hp.fst'.prod (hp.snd'.prod hb))
  have hpart := (binary_testBit ha (const 0)).ite' hb (const 0)
  exact (binary_div' ha (const 2)).prod (hshift.prod (binary_xor' hacc hpart))

theorem mulLoopStep_fits {k m width : ℕ} {state : ℕ × ℕ × ℕ}
    (hm : m < 2 ^ width) (ha : state.1 < 2 ^ width)
    (hb : state.2.1 < 2 ^ width) (hacc : state.2.2 < 2 ^ width) :
    (mulLoopStep k m state).1 < 2 ^ (width + 1) ∧
      (mulLoopStep k m state).2.1 < 2 ^ (width + 1) ∧
      (mulLoopStep k m state).2.2 < 2 ^ (width + 1) := by
  obtain ⟨a, b, acc⟩ := state
  change b < 2 ^ width at hb
  change acc < 2 ^ width at hacc
  simp only [mulLoopStep]
  have hle : 2 ^ width ≤ 2 ^ (width + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hdouble : 2 * b < 2 ^ (width + 1) := by rw [pow_succ]; omega
  refine ⟨(Nat.div_le_self _ _).trans_lt (ha.trans_le hle), ?_, ?_⟩
  · unfold xtimes
    split
    · exact hdouble
    · exact Nat.xor_lt_two_pow hdouble (hm.trans_le hle)
  · apply Nat.xor_lt_two_pow (hacc.trans_le hle)
    split
    · exact hb.trans_le hle
    · exact Nat.two_pow_pos _

open Turing.MultiTapeTM in
theorem mulLoopState_length_le (v : ℕ × ℕ × ℕ) (width : ℕ)
    (ha : v.1 < 2 ^ width) (hb : v.2.1 < 2 ^ width) (hc : v.2.2 < 2 ^ width) :
    (encPair encNat (encPair encNat encNat) v).length ≤ 5 * width + 2 := by
  have ha' := Nat.size_le.mpr ha
  have hb' := Nat.size_le.mpr hb
  have hc' := Nat.size_le.mpr hc
  simp only [length_encPair, length_encNat_eq_size]
  omega

open Turing.MultiTapeTM in
theorem mulLoop_iterate_length (k m a b steps : ℕ) :
    (encPair encNat (encPair encNat encNat) ((mulLoopStep k m)^[steps] (a, b, 0))).length ≤
      5 * (m.size + a.size + b.size + steps) + 2 := by
  let width := m.size + a.size + b.size
  have hm : m.size ≤ width :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hfits (i : ℕ) :
      let state := (mulLoopStep k m)^[i] (a, b, 0)
      state.1 < 2 ^ (width + i) ∧ state.2.1 < 2 ^ (width + i) ∧
        state.2.2 < 2 ^ (width + i) := by
    induction i with
    | zero =>
      change a < 2 ^ (width + 0) ∧ b < 2 ^ (width + 0) ∧ 0 < 2 ^ (width + 0)
      rw [Nat.add_zero]
      exact ⟨Nat.size_le.mp ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
        Nat.size_le.mp (Nat.le_add_left _ _), Nat.two_pow_pos _⟩
    | succ i ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      exact mulLoopStep_fits (Nat.size_le.mp (hm.trans (Nat.le_add_right _ _)))
        ih.1 ih.2.1 ih.2.2
  exact mulLoopState_length_le _ _ (hfits steps).1 (hfits steps).2.1 (hfits steps).2.2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem mulLoop_computableInPolyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      (mulLoopStep p.1.1 p.1.2)^[p.1.1] (p.2.1, p.2.2, 0))
      (encPair (encPair encUnary encNat) (encPair encNat encNat))
      (encPair encNat (encPair encNat encNat)) := by
  let params := encPair encUnary encNat
  let words := encPair encNat encNat
  let state := encPair encNat (encPair encNat encNat)
  let base (p : (ℕ × ℕ) × (ℕ × ℕ)) := p.1.2.size + p.2.1.size + p.2.2.size
  have hp := fst params words
  have hw := snd params words
  have hk := hp.fst'
  have hinit := hw.fst'.prod (hw.snd'.prod (const (encOut := encNat) 0))
  have hbase : ComputableInPolyTime base (encPair params words) encUnary :=
    unary_add' (unary_add' (binary_size.comp hp.snd') (binary_size.comp hw.fst'))
      (binary_size.comp hw.snd')
  have hsize := unary_add' (unary_mul' (const 5) (unary_add' hbase hk)) (const 2)
  exact iterateWith (encIn := encPair params words) (encPar := params) (encState := state)
    (par := Prod.fst) (count := fun p => p.1.1) (init := fun p => (p.2.1, p.2.2, 0))
    (step := fun p => mulLoopStep p.1 p.2) (bound := fun p => 5 * (base p + p.1.1) + 2)
    hp hk hinit mulLoopStep_computableInPolyTime hsize.polyBounded
    (fun p i hi => (mulLoop_iterate_length p.1.1 p.1.2 p.2.1 p.2.2 i).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hi _)) _))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Field multiplication runs for a unary number of steps on binary coefficient words. -/
theorem mulN_computableInPolyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => mulN p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encNat) (encPair encNat encNat)) encNat := by
  apply ((snd encNat encNat).comp
    ((snd encNat (encPair encNat encNat)).comp mulLoop_computableInPolyTime)).of_enc_eq
  intro p
  simp [mulN, mulLoopStep_iterate]

/-- Test the no-zero-divisor condition over the supplied field range. -/
def noZeroDivCheck (k m width : ℕ) : Bool :=
  (List.range width).all fun a => (List.range width).all fun b =>
    (mulN k m a b != 0) || ((a == 0) || (b == 0))

theorem noZeroDivCheck_eq_true (k m : ℕ) :
    noZeroDivCheck k m (2 ^ k) = true ↔ NoZeroDiv k m := by
  simp only [noZeroDivCheck, List.all_eq_true, List.mem_range, NoZeroDiv]
  constructor
  · intro h a ha b hb hz
    have hab := h a ha b hb
    simpa [hz] using hab
  · intro h a ha b hb
    by_cases hz : mulN k m a b = 0
    · simp [hz, h a ha b hb hz]
    · simp [hz]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem noZeroDivCheck_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {k m width : A → ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hm : ComputableInPolyTime m input encNat)
    (hwidth : ComputableInPolyTime width input encUnary) :
    ComputableInPolyTime (fun p => noZeroDivCheck (k p) (m p) (width p)) input encBool := by
  let first := encPair input encUnary
  have hp := fst first encUnary
  have hx := (fst input encUnary).comp hp
  have ha := (snd input encUnary).comp hp
  have hb := snd first encUnary
  have hu := (id' (encIn := encUnary)).polyBounded
  have hbin := ComputableInO.unaryToNat.computableInPolyTime hu hu
  have hmuls := mulN_computableInPolyTime.comp
    (((hk.comp hx).prod (hm.comp hx)).prod ((hbin.comp ha).prod (hbin.comp hb)))
  have htest := bool_or' (bool_not.comp (hmuls.beq (const 0)))
    (bool_or' (unary_beq' ha (const 0)) (unary_beq' hb (const 0)))
  have hrow := allWith htest (id' (encIn := first))
    (range.comp (hwidth.comp (fst input encUnary)))
  exact allWith hrow id' (range.comp hwidth)

/-- Search for the first modulus passing the finite multiplication test. -/
def koModSearch (k width : ℕ) : ℕ :=
  width + (((List.range (width + 1)).find? fun i =>
    noZeroDivCheck k (width + i) width || decide (width ≤ i)).getD width)

theorem koModSearch_eq (k : ℕ) : koModSearch k (2 ^ k) = koMod k := by
  have htest (i : ℕ) :
      (noZeroDivCheck k (2 ^ k + i) (2 ^ k) || decide (2 ^ k ≤ i)) = true ↔
        NoZeroDiv k (2 ^ k + i) ∨ 2 ^ k ≤ i := by
    simp only [Bool.or_eq_true, noZeroDivCheck_eq_true, decide_eq_true_eq]
  have hfind : ((List.range (2 ^ k + 1)).find? fun i =>
      noZeroDivCheck k (2 ^ k + i) (2 ^ k) || decide (2 ^ k ≤ i)) = some (koIdx k) := by
    rw [List.find?_range_eq_some]
    refine ⟨(htest _).2 (koIdx_spec k), List.mem_range.mpr (Nat.lt_succ_of_le (koIdx_le k)), ?_⟩
    intro j hj
    have hmin : ¬ (NoZeroDiv k (2 ^ k + j) ∨ 2 ^ k ≤ j) :=
      Nat.find_min (H := ⟨2 ^ k, Or.inr le_rfl⟩) hj
    cases h : (noZeroDivCheck k (2 ^ k + j) (2 ^ k) || decide (2 ^ k ≤ j))
    · rfl
    · exact (hmin ((htest j).1 h)).elim
  simp [koModSearch, koMod, hfind]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- The exhaustive modulus search is polynomial in the unary field cardinality. -/
theorem koMod_computableInPolyTime {A : Type} {input : A ↪ List Bool} {k : A → ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hwidth : ComputableInPolyTime (fun a => 2 ^ k a) input encUnary) :
    ComputableInPolyTime (fun a => koMod (k a)) input encNat := by
  have hp := fst input encUnary
  have hi := snd input encUnary
  have hu := (id' (encIn := encUnary)).polyBounded
  have hbin := ComputableInO.unaryToNat.computableInPolyTime hu hu
  have hsize := hwidth.comp hp
  have hcheck := noZeroDivCheck_computableInPolyTime (hk.comp hp)
    (binary_add' (hbin.comp hsize) (hbin.comp hi)) hsize
  have htest := bool_or' hcheck (unary_le' hsize hi)
  have hfind := findWith htest id' (range.comp (unary_add' hwidth (const 1)))
  have hoffset := optionGetDWithInput hfind hwidth
  apply (binary_add' (hbin.comp hwidth) (hbin.comp hoffset)).of_enc_eq
  intro a
  rw [← koModSearch_eq]
  simp [koModSearch]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem fieldBit_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {k m a b j : A → ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hm : ComputableInPolyTime m input encNat)
    (ha : ComputableInPolyTime a input encNat)
    (hb : ComputableInPolyTime b input encNat)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun p => fieldBit (k p) (m p) (a p) (b p) (j p))
      input encNat := by
  have hparams := hk.prod hm
  have hleft := mulN_computableInPolyTime.comp (hparams.prod (ha.prod (binary_two_pow.comp hj)))
  have hprod := mulN_computableInPolyTime.comp (hparams.prod (hleft.prod hb))
  exact binary_mod' hprod (const 2)

lemma fieldBit_le_one (k M av bv j : ℕ) : fieldBit k M av bv j ≤ 1 := by
  simp only [fieldBit]
  omega

/-- **The pattern index of `bits κ a b`**, as arithmetic on naturals.  This is the quantity §3's
program computes and §4's loop compares against the multiplicity. -/
def patNat (k M L av bv : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, fieldBit k M av bv j * 2 ^ j

@[simp] lemma patNat_zero (k M av bv : ℕ) : patNat k M 0 av bv = 0 := by
  simp [patNat]

/-- One step of the ascending accumulation the RAM loop performs. -/
lemma patNat_succ (k M L av bv : ℕ) :
    patNat k M (L + 1) av bv = patNat k M L av bv + fieldBit k M av bv L * 2 ^ L := by
  rw [patNat, patNat, Finset.sum_range_succ]

open Turing.MultiTapeTM in
theorem ofBits_append_bit (w : List Bool) (b : Bool) :
    ofBits (w ++ [b]) = ofBits w + (if b then 1 else 0) * 2 ^ w.length := by
  induction w with
  | nil => cases b <;> simp [ofBits, Nat.bit_false, Nat.bit_true]
  | cons a w ih =>
    cases a <;>
      simp only [List.cons_append, ofBits, List.foldr_cons, List.length_cons, Nat.bit_false,
        Nat.bit_true] at ih ⊢ <;> rw [ih, pow_succ] <;> ring

open Turing.MultiTapeTM in
theorem patNat_eq_ofBits (k M L a b : ℕ) :
    patNat k M L a b =
      ofBits ((List.range L).map fun j => decide (fieldBit k M a b j = 1)) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [patNat_succ, ih, List.range_succ, List.map_append, List.map_singleton,
      ofBits_append_bit, List.length_map, List.length_range]
    have hb : (if decide (fieldBit k M a b L = 1) then 1 else 0) =
        fieldBit k M a b L := by
      have h := fieldBit_le_one k M a b L
      by_cases he : fieldBit k M a b L = 1
      · simp [he]
      · have hz : fieldBit k M a b L = 0 := by omega
        simp [hz]
    rw [hb]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Produce the pattern bits in order and decode them as a little-endian word. -/
theorem patNat_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {k m L a b : A → ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hm : ComputableInPolyTime m input encNat)
    (hL : ComputableInPolyTime L input encUnary)
    (ha : ComputableInPolyTime a input encNat)
    (hb : ComputableInPolyTime b input encNat) :
    ComputableInPolyTime (fun p => patNat (k p) (m p) (L p) (a p) (b p)) input encNat := by
  have hp := fst input encUnary
  have hfield := fieldBit_computableInPolyTime (hk.comp hp) (hm.comp hp)
    (ha.comp hp) (hb.comp hp) (snd input encUnary)
  have hbit := binary_testBit hfield (const 0)
  refine (bitsToNat.comp (mapToBitsWithInput (f := fun p j =>
    (fieldBit (k p) (m p) (a p) (b p) j).testBit 0) (range.comp hL) hbit)).of_enc_eq ?_
  intro p
  rw [patNat_eq_ofBits]
  apply congrArg encNat
  apply congrArg ofBits
  apply congrArg ((List.range (L p)).map)
  funext j
  rw [Nat.testBit_zero]
  have h := fieldBit_le_one (k p) (m p) (a p) (b p) j
  interval_cases (fieldBit (k p) (m p) (a p) (b p) j) <;> rfl

/-- The pattern index is an `L`-bit number. -/
lemma patNat_lt (k M L av bv : ℕ) : patNat k M L av bv < 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hb := fieldBit_le_one k M av bv L
      have hpow : (0 : ℕ) < 2 ^ L := Nat.two_pow_pos L
      rw [patNat_succ, pow_succ]
      nlinarith [ih, hb, hpow]

/-- `phiF` of a triple product, in terms of `mulN`. -/
lemma phiF_mul_mul (k : ℕ) [NeZero k] (x y z : KoF k) :
    phiF (x * y * z)
      = decide (mulN k (koMod k) (mulN k (koMod k) x.val y.val) z.val % 2 = 1) := by
  rw [phiF, KoF.val_mul, KoF.val_mul, Nat.testBit_zero]

/-- **The level bits of the computable kernel are `fieldBit`.** -/
lemma bits_koFieldKernel (L k : ℕ) (hLk : L ≤ k) (hk : 0 < k) (a b : KoF k) (j : Fin L) :
    (if bits (koFieldKernel L k hLk hk) a b j then 1 else 0)
      = fieldBit k (koMod k) (KoF.val a) (KoF.val b) (j : ℕ) := by
  have : NeZero k := ⟨hk.ne'⟩
  have h := phiF_mul_mul k a (alphaF hLk j) b
  rw [val_alphaF] at h
  have hb : bits (koFieldKernel L k hLk hk) a b j
      = decide (mulN k (koMod k) (mulN k (koMod k) (KoF.val a) (2 ^ (j : ℕ)))
          (KoF.val b) % 2 = 1) := h
  rw [hb, fieldBit]
  have hlt : mulN k (koMod k) (mulN k (koMod k) (KoF.val a) (2 ^ (j : ℕ))) (KoF.val b) % 2 ≤ 1 := by
    omega
  by_cases hx : mulN k (koMod k) (mulN k (koMod k) (KoF.val a) (2 ^ (j : ℕ))) (KoF.val b) % 2 = 1
  · simp [hx]
  · have : mulN k (koMod k) (mulN k (koMod k) (KoF.val a) (2 ^ (j : ℕ))) (KoF.val b) % 2 = 0 := by
      omega
    simp [this]

/-- **`patNat` is `patIdx ∘ bits` at the computable kernel**: it connects the field-kernel
statement of the blow-up to the arithmetic the machine performs. -/
theorem patNat_eq_patIdx (L k : ℕ) (hLk : L ≤ k) (hk : 0 < k) (a b : KoF k) :
    patNat k (koMod k) L (KoF.val a) (KoF.val b)
      = patIdx L (bits (koFieldKernel L k hLk hk) a b) := by
  rw [patIdx]
  have hpt : ∀ j : Fin L,
      (if bits (koFieldKernel L k hLk hk) a b j then 1 else 0) * 2 ^ (j : ℕ)
        = fieldBit k (koMod k) (KoF.val a) (KoF.val b) (j : ℕ) * 2 ^ (j : ℕ) := by
    intro j; rw [bits_koFieldKernel]
  rw [Finset.sum_congr rfl (fun j _ => hpt j)]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => fieldBit k (koMod k) (KoF.val a) (KoF.val b) j * 2 ^ j) L]
  rfl

/-! ### The blow-up's edge set, read off index by index -/

/-- Membership in `koEdgesAt`, with the pattern set replaced by the index inequality. -/
theorem mem_koEdgesAt_iff {n L : ℕ} (κ : FieldKernel L) (mult : Fin n × Fin n → ℕ)
    (hmle : ∀ p, mult p ≤ 2 ^ L) (q : Vtx n κ × Vtx n κ) :
    q ∈ koEdgesAt κ mult
      ↔ (q.1.1 ≠ q.2.1 ∧ patIdx L (bits κ q.1.2 q.2.2) < mult (q.1.1, q.2.1)) := by
  classical
  rw [koEdgesAt, edgeSet, Finset.mem_filter]
  constructor
  · rintro ⟨-, hne, hmem⟩
    exact ⟨hne, (mem_patternsOfCard_iff (hmle _) _).mp hmem⟩
  · rintro ⟨hne, hlt⟩
    exact ⟨Finset.mem_univ _, hne, (mem_patternsOfCard_iff (hmle _) _).mpr hlt⟩

/-- Membership in a transported edge set. -/
lemma mem_image_transportEmbedOf {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) (E : Finset (α × α))
    (p : Fin (Fintype.card α) × Fin (Fintype.card α)) :
    p ∈ E.image (transportEmbedOf e) ↔ (e.symm p.1, e.symm p.2) ∈ E := by
  classical
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have h1 : e q.1 = p.1 := congrArg Prod.fst hqp
    have h2 : e q.2 = p.2 := congrArg Prod.snd hqp
    rw [← h1, ← h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hq
  · intro h
    exact ⟨(e.symm p.1, e.symm p.2), h, by simp [transportEmbedOf]⟩

/-- **The adjacency table of a bundled graph, entry by entry.**  `Hardness.BundledGraph.edgeBits` is
laid out along `finProdFinEquiv`, so the entry for the ordered pair `(p₁, p₂)` sits at offset
`p₂ + n · p₁` — row-major with `p₁` the row.  That is exactly the order §4's nested loop
walks. -/
theorem edgeBits_getD (G : DKKMS.BundledGraph) (p₁ p₂ : Fin G.n) :
    (Hardness.BundledGraph.edgeBits G).getD ((p₂ : ℕ) + G.n * (p₁ : ℕ)) false
      = decide ((p₁, p₂) ∈ G.edges) := by
  have hlen : (Hardness.BundledGraph.edgeBits G).length = G.n * G.n := by
    simp [Hardness.BundledGraph.edgeBits]
  have hlt : (p₂ : ℕ) + G.n * (p₁ : ℕ) < (Hardness.BundledGraph.edgeBits G).length := by
    rw [hlen]; exact (finProdFinEquiv (p₁, p₂)).isLt
  rw [List.getD_eq_getElem _ _ hlt]
  have hof : (Hardness.BundledGraph.edgeBits G)
      = List.ofFn (fun i : Fin (G.n * G.n) => decide (finProdFinEquiv.symm i ∈ G.edges)) := rfl
  simp only [hof, List.getElem_ofFn]
  congr 1
  have hfin : (⟨(p₂ : ℕ) + G.n * (p₁ : ℕ), by rw [← hlen]; exact hlt⟩ : Fin (G.n * G.n))
      = finProdFinEquiv (p₁, p₂) := rfl
  rw [hfin, Equiv.symm_apply_apply]

/-! ### The vertex transport, coordinate by coordinate -/

lemma vtxEquivFin_val {n : ℕ} {C : Type*} [Fintype C] (eC : C ≃ Fin (Fintype.card C))
    (v : Fin n) (a : C) :
    ((vtxEquivFin (n := n) eC (v, a) : Fin (Fintype.card (Fin n × C))) : ℕ)
      = (eC a : ℕ) + Fintype.card C * (v : ℕ) := rfl

/-- **The blow-up's vertex index splits by division.**  A vertex index `p` names the pair whose
outer coordinate is `p / |C|` and whose blob coordinate is indexed by `p % |C|`. -/
lemma vtxEquivFin_symm_eq {n : ℕ} {C : Type*} [Fintype C] (eC : C ≃ Fin (Fintype.card C))
    (p : Fin (Fintype.card (Fin n × C))) (v : Fin n) (a : C)
    (hv : (v : ℕ) = (p : ℕ) / Fintype.card C)
    (ha : (eC a : ℕ) = (p : ℕ) % Fintype.card C) :
    (vtxEquivFin eC).symm p = (v, a) := by
  rw [Equiv.symm_apply_eq]
  refine Fin.ext ?_
  rw [vtxEquivFin_val, ha, hv, Nat.mod_add_div]

/-! ### The adjacency bit as a function of two natural numbers

`koFEquivFin` is the carrier indexing of the computable field — the identity, since the carrier
*is* `Fin (2 ^ k)`.  It is the same equivalence as `koKernelC_eC`, stated at an arbitrary pair
`(L, k)`. -/

/-- The computable field's carrier indexing. -/
def koFEquivFin (L k : ℕ) (hLk : L ≤ k) (hk : 0 < k) :
    (koFieldKernel L k hLk hk).Carrier
      ≃ Fin (Fintype.card (koFieldKernel L k hLk hk).Carrier) :=
  finCongr (card_koFieldKernel L k hLk hk).symm

@[simp] lemma koFEquivFin_val (L k : ℕ) (hLk : L ≤ k) (hk : 0 < k) (a : KoF k) :
    ((koFEquivFin L k hLk hk a : Fin (Fintype.card (koFieldKernel L k hLk hk).Carrier)) : ℕ)
      = KoF.val a := rfl

/-- The blow-up's vertex count at the computable kernel: `n · 2 ^ k`. -/
lemma card_Vtx_koF (n L k : ℕ) (hLk : L ≤ k) (hk : 0 < k) :
    Fintype.card (Vtx n (koFieldKernel L k hLk hk)) = n * 2 ^ k := by
  rw [Fintype.card_prod, Fintype.card_fin, card_koFieldKernel]

/-- **The blow-up's adjacency bit, as arithmetic on two natural numbers.**  A blow-up vertex index
`p` splits as an outer vertex `p / 2 ^ k` and a blob element `p % 2 ^ k`; the bit is set when the
outer vertices differ and the level pattern's index falls below the pair's multiplicity.

This is the function §4's emission loop computes. -/
def adjBitNat (k M L : ℕ) (multN : ℕ → ℕ → ℕ) (p₁ p₂ : ℕ) : ℕ :=
  if p₁ / 2 ^ k = p₂ / 2 ^ k then 0
  else if patNat k M L (p₁ % 2 ^ k) (p₂ % 2 ^ k) < multN (p₁ / 2 ^ k) (p₂ / 2 ^ k) then 1 else 0

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Compute adjacency from the field parameters, the two vertex indices and the multiplicity
lookup on outer vertices. -/
theorem adjBitNat_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {k m levels p₁ p₂ : A → ℕ} {mult : A → ℕ → ℕ → ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hm : ComputableInPolyTime m input encNat)
    (hlevels : ComputableInPolyTime levels input encUnary)
    (h₁ : ComputableInPolyTime p₁ input encNat)
    (h₂ : ComputableInPolyTime p₂ input encNat)
    (hmult : ComputableInPolyTime (fun p : A × (ℕ × ℕ) => mult p.1 p.2.1 p.2.2)
      (encPair input (encPair encNat encNat)) encNat) :
    ComputableInPolyTime
      (fun p => decide (adjBitNat (k p) (m p) (levels p) (mult p) (p₁ p) (p₂ p) = 1))
      input encBool := by
  have hpower := binary_two_pow.comp hk
  have hleft := binary_div' h₁ hpower
  have hright := binary_div' h₂ hpower
  have hpattern := patNat_computableInPolyTime hk hm hlevels
    (binary_mod' h₁ hpower) (binary_mod' h₂ hpower)
  have hvalue := hmult.comp (id'.prod (hleft.prod hright))
  apply (bool_and' (bool_not.comp (hleft.beq hright)) (binary_lt' hpattern hvalue)).of_enc_eq
  intro p
  by_cases he : p₁ p / 2 ^ k p = p₂ p / 2 ^ k p
  · simp [adjBitNat, he]
  · by_cases hl : patNat (k p) (m p) (levels p) (p₁ p % 2 ^ k p) (p₂ p % 2 ^ k p) <
        mult p (p₁ p / 2 ^ k p) (p₂ p / 2 ^ k p)
    · simp [adjBitNat, he, hl]
    · simp [adjBitNat, he, hl]

lemma adjBitNat_le_one (k M L : ℕ) (multN : ℕ → ℕ → ℕ) (p₁ p₂ : ℕ) :
    adjBitNat k M L multN p₁ p₂ ≤ 1 := by
  unfold adjBitNat
  split
  · omega
  · split <;> omega

/-- **The blow-up's adjacency table, at an arbitrary kernel.**  The entry at offset
`p₂ + N · p₁` records that the two vertex indices name different outer vertices and that the level
pattern's index falls below the pair's multiplicity. -/
theorem edgeBit_koGraphAt {n L : ℕ} (κ : FieldKernel L) (mult : Fin n × Fin n → ℕ)
    (hmle : ∀ p, mult p ≤ 2 ^ L) (hne : (koEdgesAt κ mult).Nonempty)
    (eC : κ.Carrier ≃ Fin (Fintype.card κ.Carrier))
    (p₁ p₂ : Fin (Fintype.card (Vtx n κ))) :
    ((Hardness.BundledGraph.edgeBits (koGraphAt κ mult hne eC)).getD
        ((p₂ : ℕ) + Fintype.card (Vtx n κ) * (p₁ : ℕ)) false)
      = decide (((vtxEquivFin eC).symm p₁).1 ≠ ((vtxEquivFin eC).symm p₂).1
          ∧ patIdx L (bits κ ((vtxEquivFin eC).symm p₁).2 ((vtxEquivFin eC).symm p₂).2)
              < mult (((vtxEquivFin eC).symm p₁).1, ((vtxEquivFin eC).symm p₂).1)) := by
  classical
  refine Eq.trans (edgeBits_getD (koGraphAt κ mult hne eC) p₁ p₂) (decide_eq_decide.mpr ?_)
  exact Iff.trans
    (mem_image_transportEmbedOf (vtxEquivFin eC) (koEdgesAt κ mult) (p₁, p₂))
    (mem_koEdgesAt_iff κ mult hmle _)

/-- **`adjBitNat` is the blow-up's adjacency bit.**  The left-hand side is the bit
`GraphEncode.graphEncodeCmd` reads at table offset `p₂ + N · p₁`; the right-hand side is
arithmetic on naturals alone: the field kernel, the pattern sets and the vertex transport of the
blow-up are reduced to `patNat` and two divisions. -/
theorem adjBitNat_eq_edgeBit {n L k : ℕ} (hLk : L ≤ k) (hk : 0 < k)
    (mult : Fin n × Fin n → ℕ) (multN : ℕ → ℕ → ℕ)
    (hmult : ∀ u v : Fin n, mult (u, v) = multN (u : ℕ) (v : ℕ))
    (hmle : ∀ p, mult p ≤ 2 ^ L)
    (hne : (koEdgesAt (koFieldKernel L k hLk hk) mult).Nonempty)
    (p₁ p₂ : Fin (Fintype.card (Vtx n (koFieldKernel L k hLk hk)))) :
    (if (Hardness.BundledGraph.edgeBits
        (koGraphAt (koFieldKernel L k hLk hk) mult hne (koFEquivFin L k hLk hk))).getD
        ((p₂ : ℕ) + Fintype.card (Vtx n (koFieldKernel L k hLk hk)) * (p₁ : ℕ)) false then 1 else 0)
      = adjBitNat k (koMod k) L multN (p₁ : ℕ) (p₂ : ℕ) := by
  classical
  have hcard : Fintype.card (koFieldKernel L k hLk hk).Carrier = 2 ^ k :=
    card_koFieldKernel L k hLk hk
  have hN : Fintype.card (Vtx n (koFieldKernel L k hLk hk)) = n * 2 ^ k :=
    card_Vtx_koF n L k hLk hk
  -- a vertex index splits into an outer vertex and a blob element
  have hsplit : ∀ p : Fin (Fintype.card (Vtx n (koFieldKernel L k hLk hk))),
      (vtxEquivFin (koFEquivFin L k hLk hk)).symm p
        = (⟨(p : ℕ) / 2 ^ k, Nat.div_lt_of_lt_mul
              (by have h := lt_of_lt_of_le p.isLt hN.le; rw [Nat.mul_comm] at h; exact h)⟩,
           KoF.mk ((p : ℕ) % 2 ^ k) (Nat.mod_lt _ (Nat.two_pow_pos k))) := by
    intro p
    refine vtxEquivFin_symm_eq (koFEquivFin L k hLk hk) p _ _ (by rw [hcard]) ?_
    rw [koFEquivFin_val, hcard]
    rfl
  rw [edgeBit_koGraphAt _ mult hmle hne (koFEquivFin L k hLk hk) p₁ p₂,
    hsplit p₁, hsplit p₂]
  simp only [hmult, ← patNat_eq_patIdx L k hLk hk, KoF.val_mk, ne_eq, Fin.mk.injEq]
  unfold adjBitNat
  by_cases hv : (p₁ : ℕ) / 2 ^ k = (p₂ : ℕ) / 2 ^ k
  · rw [ite_eq_left hv]
    simp [hv]
  · rw [ite_eq_right hv]
    by_cases hlt : patNat k (koMod k) L ((p₁ : ℕ) % 2 ^ k) ((p₂ : ℕ) % 2 ^ k)
        < multN ((p₁ : ℕ) / 2 ^ k) ((p₂ : ℕ) / 2 ^ k)
    · rw [ite_eq_left hlt]
      simp [hv, hlt]
    · rw [ite_eq_right hlt]
      simp [hlt]

theorem adjBitNat_decide_eq_edge {n L k : ℕ} (hLk : L ≤ k) (hk : 0 < k)
    (mult : Fin n × Fin n → ℕ) (multN : ℕ → ℕ → ℕ)
    (hmult : ∀ u v : Fin n, mult (u, v) = multN (u : ℕ) (v : ℕ))
    (hmle : ∀ p, mult p ≤ 2 ^ L)
    (hne : (koEdgesAt (koFieldKernel L k hLk hk) mult).Nonempty)
    (p₁ p₂ : Fin (Fintype.card (Vtx n (koFieldKernel L k hLk hk)))) :
    decide (adjBitNat k (koMod k) L multN p₁ p₂ = 1) =
      decide ((p₁, p₂) ∈
        (koGraphAt (koFieldKernel L k hLk hk) mult hne (koFEquivFin L k hLk hk)).edges) := by
  let G := koGraphAt (koFieldKernel L k hLk hk) mult hne (koFEquivFin L k hLk hk)
  have hbits := edgeBits_getD G p₁ p₂
  change (Hardness.BundledGraph.edgeBits G).getD
    (p₂.val + Fintype.card (Vtx n (koFieldKernel L k hLk hk)) * p₁.val) false = _ at hbits
  rw [← adjBitNat_eq_edgeBit hLk hk mult multN hmult hmle hne p₁ p₂, hbits]
  have hbool (b : Bool) : decide ((if b then 1 else 0 : ℕ) = 1) = b := by
    cases b <;> rfl
  rw [hbool]
  exact decide_eq_decide.mpr Iff.rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Assemble the encoded blow-up from the field parameters and the outer multiplicity table. -/
theorem koGraphAt_encode_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {n L k : A → ℕ} (hLk : ∀ a, L a ≤ k a) (hkpos : ∀ a, 0 < k a)
    (mult : (a : A) → Fin (n a) × Fin (n a) → ℕ) (multN : A → ℕ → ℕ → ℕ)
    (hmult : ∀ (a : A) (u v : Fin (n a)), mult a (u, v) = multN a u v)
    (hmle : ∀ a p, mult a p ≤ 2 ^ L a)
    (hne : ∀ a, (koEdgesAt (koFieldKernel (L a) (k a) (hLk a) (hkpos a)) (mult a)).Nonempty)
    (hk : ComputableInPolyTime k input encUnary)
    (hL : ComputableInPolyTime L input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hwidth : ComputableInPolyTime (fun a => 2 ^ k a) input encUnary)
    (htable : ComputableInPolyTime (fun p : A × (ℕ × ℕ) => multN p.1 p.2.1 p.2.2)
      (encPair input (encPair encNat encNat)) encNat) :
    ComputableInPolyTime (fun a => Hardness.BundledGraph.encode
      (koGraphAt (koFieldKernel (L a) (k a) (hLk a) (hkpos a)) (mult a) (hne a)
        (koFEquivFin (L a) (k a) (hLk a) (hkpos a)))) input encBits := by
  let vertices := encPair encUnary encUnary
  let data := encPair input vertices
  let indices := encPair encNat encNat
  have ha := fst input vertices
  have hvertices := snd input vertices
  have hbound := (id' (encIn := encUnary)).polyBounded
  have hbinary := ComputableInO.unaryToNat.computableInPolyTime hbound hbound
  have hlookup := htable.comp ((ha.comp (fst data indices)).prod (snd data indices))
  have hcount := unary_mul' hn hwidth
  have hmod := koMod_computableInPolyTime hk hwidth
  refine Hardness.BundledGraph.encode_computableInPolyTime_of_adjacency
    (adj := fun a u v => decide (adjBitNat (k a) (koMod (k a)) (L a) (multN a) u v = 1))
    (hcount.of_enc_eq fun a => by rw [koGraphAt_n, card_Vtx_koF])
    (adjBitNat_computableInPolyTime (mult := fun (p : A × (ℕ × ℕ)) => multN p.1)
      (hk.comp ha) (hmod.comp ha) (hL.comp ha)
      (hbinary.comp hvertices.fst') (hbinary.comp hvertices.snd') hlookup) ?_
  intro a u v
  have h := adjBitNat_decide_eq_edge (hLk a) (hkpos a) (mult a) (multN a) (hmult a)
    (hmle a) (hne a) u v
  refine h.trans ?_
  exact decide_eq_decide.mpr Iff.rfl

/-! ### Checks that the model computes

`#print axioms` does not show that a definition computes; a `#guard` that passes when the file is
compiled does.  These run the whole §0 model over `GF(16) = ZMod 2[X]/(X⁴+X+1)` — `koMod 4 = 19`
is found by the search — with three levels. -/

-- The modulus search, and the level pattern of `(X+1, X²+1)`: the three products
-- `X³+X²+X+1`, `X³+X²+1`, `X³+1` all have constant coefficient `1`, so the pattern is `111`.
#guard koMod 4 = 19
#guard patNat 4 (koMod 4) 3 3 5 = 7
-- `1 · X^j · 1 = X^j` has constant coefficient `1` only at `j = 0`.
#guard patNat 4 (koMod 4) 3 1 1 = 1
-- Zero annihilates.
#guard patNat 4 (koMod 4) 3 0 7 = 0
-- The diagonal of the pattern matrix on the first eight blob elements.
#guard (List.range 8).map (fun i => patNat 4 (koMod 4) 3 i i) = [0, 1, 4, 5, 1, 0, 5, 4]
-- **The adjacency bit itself.**  Vertices `i` and `i + 16` sit over *different* outer vertices
-- (`2 ^ k = 16`), so the bit is the pattern test against the multiplicity `4`.
#guard (List.range 4).map (fun i => adjBitNat 4 (koMod 4) 3 (fun _ _ => 4) i (i + 16))
    = [1, 1, 0, 0]
-- Vertices over the *same* outer vertex are never adjacent: the blow-up has no self-loops.
#guard (List.range 4).map (fun i => adjBitNat 4 (koMod 4) 3 (fun _ _ => 4) i (i + 1))
    = [0, 0, 0, 0]

end UniqueGames.KhotODonnell.RamBlowup

namespace UniqueGames.KhotODonnell.RamMiddle

open ComputableLeaves (isUniqueGameB)
open RamBlowup

/-- **The blow-up multiplicity never exceeds the rounding scale**, diagonal included. -/
theorem koMult_le_pow_all {P : BundledNegProbOp} {eta : ℝ} (hdiag : ∀ a, P.op.A a a = 0)
    (p : Fin P.n × Fin P.n) : Blowup.koMult P eta p ≤ 2 ^ Blowup.koL P eta := by
  by_cases h : p.1 = p.2
  · have hw : P.op.w p.1 p.2 = 0 := by rw [h, NegProbOp.w, hdiag]; ring
    simp [Blowup.koMult, hw]
  · exact Blowup.koMult_le_pow P eta hdiag p (by simp [Blowup.Pairs, h])

/-- The main graph's multiplicity table fits its rounding level. -/
theorem multMainC_le_pow (Q : DKKMS.MultWeightedGame) (q etaq : ℚ) (c m : ℕ)
    (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2) (hb : isUniqueGameB Q = true)
    (p : Fin (nMainC Q c m hb) × Fin (nMainC Q c m hb)) :
    multMainC Q q etaq c m hb p ≤ 2 ^ koLQ (nMainC Q c m hb) etaq := by
  rw [multMainC_eq Q q etaq c m hq0 hq1 hb p,
    show koLQ (nMainC Q c m hb) etaq
      = Blowup.koL (bundledMainC Q q c m hq0 hq1 hb) (etaq : ℝ) from
        koLQ_eq (bundledMainC Q q c m hq0 hq1 hb) etaq]
  exact koMult_le_pow_all
    (koBundledC_diagFree (q : ℝ) hq0 hq1 (koOuterQ Q c hb) (koOuterQ_eV Q c hb)
      (two_le_dupAt m)) p

open Turing.MultiTapeTM in
/-- Write the main graph using the outer vertex count and multiplicity lookup. -/
theorem koGraphMainC_encode_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (Q : A → DKKMS.MultWeightedGame) (huniq : ∀ a, isUniqueGameB (Q a) = true)
    (q δ etaq : ℚ) (c : ℕ) (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1 / 2)
    (heta : (0 : ℝ) < (etaq : ℝ)) {table : A → ℕ → ℕ → ℕ}
    (hn : ComputableInPolyTime (fun a => nMainC (Q a) c ⌈1 / δ⌉₊ (huniq a)) input encUnary)
    (htable : ComputableInPolyTime (fun p : A × (ℕ × ℕ) => table p.1 p.2.1 p.2.2)
      (encPair input (encPair encNat encNat)) encNat)
    (hcorrect : ∀ a (u v : Fin (nMainC (Q a) c ⌈1 / δ⌉₊ (huniq a))),
      multMainC (Q a) q etaq c ⌈1 / δ⌉₊ (huniq a) (u, v) = table a u v) :
    ComputableInPolyTime (fun a => Hardness.BundledGraph.encode
      (koGraphMainC (Q a) q etaq c ⌈1 / δ⌉₊ hq0 hq1 heta (huniq a))) input encBits := by
  let n (a : A) := nMainC (Q a) c ⌈1 / δ⌉₊ (huniq a)
  obtain ⟨hL, hk, hwidth⟩ := koFieldParameters_computableInPolyTime hn etaq
  exact koGraphAt_encode_computableInPolyTime
    (fun a => Blowup.logScale_le_fieldExp (n a) ⌈1 / etaq⌉₊)
    (fun a => Blowup.fieldExp_pos (n a) ⌈1 / etaq⌉₊)
    (fun a => multMainC (Q a) q etaq c ⌈1 / δ⌉₊ (huniq a)) table hcorrect
    (fun a => multMainC_le_pow (Q a) q etaq c ⌈1 / δ⌉₊ hq0 hq1 (huniq a))
    (fun a => koEdgesMainC_ne (Q a) q etaq c ⌈1 / δ⌉₊ hq0 hq1 heta (huniq a))
    hk hL hn hwidth htable

end UniqueGames.KhotODonnell.RamMiddle
