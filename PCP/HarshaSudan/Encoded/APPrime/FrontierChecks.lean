import PCP.HarshaSudan.Encoded.FrontierField.RootTest

/-! Amplification and terminal checks for the Frontier verifier. -/

namespace PCP.HarshaSudan.BinaryPolynomial

open Cslib.AffineDisperser.Li in
/-- Update the current power and accumulated weighted answer. -/
def frontierAmplificationStep (lower base tape : List Bool)
    (state : List Bool × List Bool) (index : ℕ) : List Bool × List Bool :=
  let next := frontierGraphModularMul lower base state.1
  let term := frontierGraphModularMul lower (frontierFieldSlot lower.length tape index) state.1
  (next, polyAdd state.2 term)

/-- Evaluate the weighted sum of a row of update answers. -/
def frontierAmplification (lower base tape : List Bool) (count : ℕ) : List Bool :=
  ((List.range count).foldl (frontierAmplificationStep lower base tape) (base, [])).2

open Turing.MultiTapeTM in
abbrev frontierAmplificationInput :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encBits encUnary)

attribute [local irreducible] frontierGraphModularMul frontierFieldSlot

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierAmplificationStep_computableInPolyTime :
    ComputableInPolyTime
      (fun p : ((((List Bool × List Bool) × List Bool × ℕ) × (List Bool × List Bool)) × ℕ) =>
        frontierAmplificationStep p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.2 p.2)
      (Turing.MultiTapeTM.encPair
        (Turing.MultiTapeTM.encPair frontierAmplificationInput (Turing.MultiTapeTM.encPair encBits encBits))
        encUnary) (Turing.MultiTapeTM.encPair encBits encBits) := by
  let state := Turing.MultiTapeTM.encPair encBits encBits
  let args := Turing.MultiTapeTM.encPair frontierAmplificationInput state
  have hp := fst args encUnary
  have hi := snd args encUnary
  have hl := hp.fst'.fst'.fst'
  have hb := hp.fst'.fst'.snd'
  have ht := hp.fst'.snd'.fst'
  have hw := frontierFieldSlot_computableInPolyTime.comp ((length_bits.comp hl).prod (ht.prod hi))
  have hpow := hp.snd'.fst'
  have hn := frontierGraphModularMul_computableInPolyTime.comp (hl.prod (hb.prod hpow))
  have hm := frontierGraphModularMul_computableInPolyTime.comp (hl.prod (hw.prod hpow))
  exact hn.prod (frontierPolyAdd_computableInPolyTime.comp (hp.snd'.snd'.prod hm))

open Cslib.AffineDisperser.Li Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierAmplification_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool × ℕ => frontierAmplification p.1.1 p.1.2 p.2.1 p.2.2)
      frontierAmplificationInput encBits := by
  have hp := id' (encIn := frontierAmplificationInput)
  have hw := length_bits.comp hp.fst'.fst'
  have hg := unary_mul' (const 3) hw
  have hf := foldlWith_of_bounded_growth
    (step := fun p => frontierAmplificationStep p.1.1 p.1.2 p.2.1)
    hp (range.comp hp.snd'.snd')
    (hp.fst'.snd'.prod (const (encOut := encBits) []))
    frontierAmplificationStep_computableInPolyTime hg.polyBounded_length (fun p s i _ => by
      simp only [Turing.MultiTapeTM.length_encPair, encBits_apply, encUnary_apply,
        List.length_replicate, Function.comp_apply, frontierAmplificationStep]
      have hlen (a b : List Bool) : (frontierGraphModularMul p.1.1 a b).length ≤ p.1.1.length := by
        unfold frontierGraphModularMul
        exact frontierRemainder_length_le _ _
      have h1 := hlen p.1.2 s.1
      let term := frontierGraphModularMul p.1.1 (frontierFieldSlot p.1.1.length p.2.1 i) s.1
      have h2 : (polyAdd s.2 term).length ≤ s.2.length + p.1.1.length :=
        (length_polyAdd_le s.2 term).trans
          (max_le (Nat.le_add_right _ _) ((hlen _ _).trans (Nat.le_add_left _ _)))
      dsimp only [term] at h2
      omega)
  exact hf.snd'

open Cslib.AffineDisperser.Li in
/-- Decide whether a word represents zero in the binary quotient. -/
def frontierQuotientZero (lower value : List Bool) : Bool :=
  (polyMod value (lower ++ [true])).isEmpty

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierQuotientZero_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierQuotientZero p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBool := by
  exact bitsIsEmpty.comp (frontierPolyMod_computableInPolyTime.comp
    ((snd encBits encBits).prod (bitsAppend (fst encBits encBits) (const [true]))))

open Cslib Cslib.AffineDisperser.Li in
theorem frontierQuotientZero_reflect (lower value : List Bool) :
    frontierQuotientZero lower value = true ↔ AdjoinRoot.mk (modulus lower) (decode value) = 0 := by
  have hm : polyOfBits (lower ++ [true]) = modulus lower := by
    rw [frontierPolyOfBits_eq_decode, decode_append]
    simp [modulus, decode, bit, add_comm]
  rw [frontierQuotientZero, List.isEmpty_iff, ← polyOfBits_polyMod_dvd_iff, hm,
    frontierPolyOfBits_eq_decode, AdjoinRoot.mk_eq_zero]

open Cslib.AffineDisperser.Li in
/-- Check one amplification equation at an outer point specified by its rank. -/
def frontierAmplificationRow (lower answers : List Bool) (dim count pointRank j : ℕ) : Bool :=
  let width := lower.length
  let base := (Cslib.BitString.lowBits width (pointRank >>> (width * j))).reverse
  let row := (answers.drop ((dim + 8 + j * count) * width)).take (count * width)
  let next := frontierFieldSlot width answers (j + 2)
  frontierQuotientZero lower (polyAdd next (frontierAmplification lower base row count))

open Turing.MultiTapeTM in
abbrev frontierAmplificationCheckInput :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits encBits)
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))

attribute [local irreducible] frontierAmplification frontierQuotientZero

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierAmplificationRow_computableInPolyTime :
    ComputableInPolyTime (fun p : ((List Bool × List Bool) × ℕ × ℕ × ℕ) × ℕ =>
      frontierAmplificationRow p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (Turing.MultiTapeTM.encPair frontierAmplificationCheckInput encUnary) encBool := by
  have hp := fst frontierAmplificationCheckInput encUnary
  have hj := snd frontierAmplificationCheckInput encUnary
  have hl := hp.fst'.fst'
  have ha := hp.fst'.snd'
  have hw := length_bits.comp hl
  have hn := hp.snd'.fst'
  have hc := hp.snd'.snd'.fst'
  have hr := unary_to_binary.comp hp.snd'.snd'.snd'
  have hb := bitsReverse.comp (bitsLow hw
    (binary_shiftRight' hr (unary_to_binary.comp (unary_mul' hw hj))))
  have hoff := unary_mul' (unary_add' (unary_add' hn (const 8)) (unary_mul' hj hc)) hw
  have hrow := bitsTakeWithInput (bitsDropWithInput ha hoff) (unary_mul' hc hw)
  have hnext := frontierFieldSlot_computableInPolyTime.comp
    (hw.prod (ha.prod (unary_add' hj (const 2))))
  have hsum := frontierAmplification_computableInPolyTime.comp ((hl.prod hb).prod (hrow.prod hc))
  exact frontierQuotientZero_computableInPolyTime.comp
    (hl.prod (frontierPolyAdd_computableInPolyTime.comp (hnext.prod hsum)))

/-- Check all amplification rows for the selected point. -/
def frontierAmplificationCheck (lower answers : List Bool) (dim count pointRank : ℕ) : Bool :=
  (List.range dim).all (frontierAmplificationRow lower answers dim count pointRank)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierAmplificationCheck_computableInPolyTime :
    ComputableInPolyTime (fun p : (List Bool × List Bool) × ℕ × ℕ × ℕ =>
      frontierAmplificationCheck p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      frontierAmplificationCheckInput encBool :=
  allWithInput (range.comp (id' (encIn := frontierAmplificationCheckInput)).snd'.fst')
    frontierAmplificationRow_computableInPolyTime

open Cslib.AffineDisperser.Li in
/-- Check one amplification row using the point's stored coordinate words. -/
def frontierPointAmplificationRow (lower answers point : List Bool) (dim count j : ℕ) : Bool :=
  let width := lower.length
  let base := frontierFieldSlot width point j
  let row := (answers.drop ((dim + 8 + j * count) * width)).take (count * width)
  let next := frontierFieldSlot width answers (j + 2)
  frontierQuotientZero lower (polyAdd next (frontierAmplification lower base row count))

open Turing.MultiTapeTM in
abbrev frontierPointAmplificationInput :=
  Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits
    (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encUnary)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPointAmplificationRow_computableInPolyTime :
    ComputableInPolyTime (fun p : (List Bool × List Bool × List Bool × ℕ × ℕ) × ℕ =>
      frontierPointAmplificationRow p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (Turing.MultiTapeTM.encPair frontierPointAmplificationInput encUnary) encBool := by
  have hp := fst frontierPointAmplificationInput encUnary
  have hj := snd frontierPointAmplificationInput encUnary
  have hl := hp.fst'
  have ha := hp.snd'.fst'
  have hw := length_bits.comp hl
  have hn := hp.snd'.snd'.snd'.fst'
  have hc := hp.snd'.snd'.snd'.snd'
  have hb := frontierFieldSlot_computableInPolyTime.comp (hw.prod (hp.snd'.snd'.fst'.prod hj))
  have hoff := unary_mul' (unary_add' (unary_add' hn (const 8)) (unary_mul' hj hc)) hw
  have hrow := bitsTakeWithInput (bitsDropWithInput ha hoff) (unary_mul' hc hw)
  have hnext := frontierFieldSlot_computableInPolyTime.comp
    (hw.prod (ha.prod (unary_add' hj (const 2))))
  have hsum := frontierAmplification_computableInPolyTime.comp ((hl.prod hb).prod (hrow.prod hc))
  exact frontierQuotientZero_computableInPolyTime.comp
    (hl.prod (frontierPolyAdd_computableInPolyTime.comp (hnext.prod hsum)))

/-- Check every amplification row using the point's stored coordinate words. -/
def frontierPointAmplificationCheck (lower answers point : List Bool) (dim count : ℕ) : Bool :=
  (List.range dim).all (frontierPointAmplificationRow lower answers point dim count)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPointAmplificationCheck_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool × ℕ × ℕ =>
      frontierPointAmplificationCheck p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      frontierPointAmplificationInput encBool :=
  allWithInput (range.comp (id' (encIn := frontierPointAmplificationInput)).snd'.snd'.snd'.fst')
    frontierPointAmplificationRow_computableInPolyTime

/-- Test the last node answer for zero in the selected outer quotient. -/
def frontierTerminalCheck (lower answers : List Bool) (dim : ℕ) : Bool :=
  frontierQuotientZero lower (frontierFieldSlot lower.length answers (dim + 1))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierTerminalCheck_computableInPolyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × ℕ => frontierTerminalCheck p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encUnary)) encBool := by
  let args := Turing.MultiTapeTM.encPair encBits encUnary
  have hl := fst encBits args
  have ha := snd encBits args
  have hv := frontierFieldSlot_computableInPolyTime.comp
    ((length_bits.comp hl).prod (ha.fst'.prod (unary_add' ha.snd' (const 1))))
  exact frontierQuotientZero_computableInPolyTime.comp (hl.prod hv)

end PCP.HarshaSudan.BinaryPolynomial
