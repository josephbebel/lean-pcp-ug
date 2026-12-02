import PCP.HarshaSudan.Encoded.FrontierSourceParameters
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import PCP.HarshaSudan.Encoded.MIP.RandTape
import UniqueGames.DKKMS.WirePair

/-! Off-grid detection and bounded tail ranks for verifier tapes. -/

namespace PCP.HarshaSudan

open BinaryPolynomial

theorem frontierFieldSlot_reflect {width count : ℕ}
    (tape : RandTape (width * count)) (slot : Fin count) :
    frontierFieldSlot width (List.ofFn tape) slot.val =
      List.ofFn (mipTapeSlots width count tape slot) := by
  have hbound : width * slot.val + width ≤ width * count := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left width (Nat.succ_le_of_lt slot.isLt)
  unfold frontierFieldSlot
  rw [Nat.mul_comm width slot.val]
  rw [Nat.mul_comm width slot.val] at hbound
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i hi hi'
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rw [mipTapeSlots_apply]

open UniqueGames.DKKMS in
/-- Read the sampled plane and variety coordinates from the tape. -/
def frontierSampleCoordinates (r width m : ℕ) (tape : List Bool) : List Bool :=
  let start := 3 * m * width
  wirePair ((tape.drop start).take (2 * width))
    ((tape.drop (start + 2 * width)).take (r * width))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierSampleCoordinates_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (r : ℕ) {width m : α → ℕ} {tape : α → List Bool}
    (hw : ComputableInPolyTime width enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (ht : ComputableInPolyTime tape enc encBits) :
    ComputableInPolyTime (fun a => frontierSampleCoordinates r (width a) (m a) (tape a)) enc encBits := by
  have hstart := unary_mul' (unary_mul' (const 3) hm) hw
  have htwo := unary_mul' (const 2) hw
  have hplane := bitsTakeWithInput (bitsDropWithInput ht hstart) htwo
  have hvariety := bitsTakeWithInput (bitsDropWithInput ht (unary_add' hstart htwo))
    (unary_mul' (const r) hw)
  exact (wirePair_computableInPolyTime.comp (hplane.prod hvariety)).of_enc_eq fun _ => rfl

/-- Read consecutive field slots in the little-endian order used for tuple ranks. -/
def frontierTailReversedSlots (tape : List Bool) (width start count : ℕ) : List Bool :=
  (List.range count).flatMap fun j => (frontierFieldSlot width tape (start + j)).reverse

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierTailReversedSlots_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ × ℕ =>
      frontierTailReversedSlots p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary
        (Turing.MultiTapeTM.encPair encUnary encUnary))) encBits := by
  let rest := Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary)
  let input := Turing.MultiTapeTM.encPair encBits rest
  have hp := fst input encUnary
  have hj := snd input encUnary
  have hi := unary_add' hp.snd'.snd'.fst' hj
  have hv := frontierFieldSlot_computableInPolyTime.comp (hp.snd'.fst'.prod (hp.fst'.prod hi))
  exact flatMapToBitsWithInput
    (f := fun (p : List Bool × ℕ × ℕ × ℕ) j => (frontierFieldSlot p.2.1 p.1 (p.2.2.1 + j)).reverse)
    (range.comp (snd encBits rest |>.snd'.snd')) (bitsReverse.comp hv)

/-- The unary cap `0^(|sourceCap|^((2·scale + 4)·u))`, large enough to hold the rank of the tail
(`sourceTailRankCap_covers`). -/
def sourceTailRankCap (C scale u : ℕ) (source : List Bool) : List Bool :=
  List.replicate
    ((sourceCapProgram C scale source).length ^ ((2 * scale + 4) * u)) false

/-- Extract the sampled tail rank, capped by the source-dependent unary budget. -/
def frontierSourceMIPTailRank (C scale u : ℕ) (source tape : List Bool) : ℕ :=
  let mm := frontierSourceMM C scale (frontierTotalSourceSize source)
  let width := u * frontierSourceE C scale (frontierTotalSourceSize source)
  let code := frontierTailReversedSlots tape width (mm + 4) (mm + 2)
  min (sourceTailRankCap C scale u source).length (Cslib.BitString.binaryValue code.reverse)

attribute [local irreducible] frontierTailReversedSlots

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceMIPTailRank_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierSourceMIPTailRank C scale u p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encUnary := by
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)
  have he := (frontierSourceE_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)
  have hw := unary_mul' (const u) he
  have hc := frontierTailReversedSlots_computableInPolyTime.comp
    (ht.prod (hw.prod ((unary_add' hm (const 4)).prod (unary_add' hm (const 2)))))
  have hb := ((unary_pow ((2 * scale + 4) * u)).comp
    (sourceCapProgram_length_computableInPolyTime C scale)).comp hs
  unfold frontierSourceMIPTailRank
  simpa only [sourceTailRankCap, List.length_replicate, Function.comp_def] using
    binary_min_unary' hb (bitsBinaryValue.comp (bitsReverse.comp hc))

/-- Test whether every sampled tail coordinate lies outside the canonical grid. -/
def frontierOffGrid (width m size dimension : ℕ) (tape : List Bool) : Bool :=
  (List.range dimension).all fun i =>
    !(decide (Cslib.BitString.binaryValue (frontierFieldSlot width tape (3 * m + 2 + i)) < size))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierOffGrid_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ × ℕ × ℕ =>
      frontierOffGrid p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 p.1)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary
        (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))))
      encBool := by
  let rest := Turing.MultiTapeTM.encPair encUnary
    (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary))
  let input := Turing.MultiTapeTM.encPair encBits rest
  have hp := fst input encUnary
  have hi := snd input encUnary
  have hbase := unary_add' (unary_mul' (const 3) hp.snd'.snd'.fst') (const 2)
  have hw := frontierFieldSlot_computableInPolyTime.comp
    (hp.snd'.fst'.prod (hp.fst'.prod (unary_add' hbase hi)))
  have hv := bitsBinaryValue.comp hw
  have hs := unary_to_binary.comp hp.snd'.snd'.snd'.fst'
  exact allWithInput (range.comp (snd encBits rest |>.snd'.snd'.snd'))
    (bool_not.comp (binary_lt' hv hs))

end PCP.HarshaSudan
