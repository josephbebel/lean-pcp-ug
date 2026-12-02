import PCP.HarshaSudan.Encoded.Composition.Answers
import PCP.HarshaSudan.Encoded.Composition.FrontierPointChecks
import UniqueGames.DKKMS.WirePairReader

/-!
# The point checks of the composed verifier in polynomial time

Steps 6(b) and 6(c) of the composed verifier in the proof of Arora–Sudan Lemma 31: the field
answer of the point prover must equal the curve prover's polynomial at the curve parameter `t` and
the plane prover's polynomial at the in-plane coordinates. `primePointChecksProgram` performs both
checks in `FP` on raw answer words, read through `primeComposedAnswerDecode`
(`primePointChecksProgram_zmod`). `primePointChecksProgram_fromExact` and
`primePointChecksProgram_toExact` relate it to the default decoder `decodeComposedAnswerExact` of
`composedMIPVerifier`: on re-encodings of answers decoded by that decoder the program checks the
decoded answers, and every raw word decodes to the same answer as some fixed-width answer word.
-/

namespace PCP.HarshaSudan
open AroraSudan UniqueGames.DKKMS
open UniqueGames.DKKMS (wirePairPrefix wirePairSuffix)

/-- `[true]` if the point answer's field value equals the curve answer at `t` and the plane answer
at the coordinates `(x, y)`, and `[false]` otherwise. The input is
`wirePair (wirePair qword (wirePair dword Dword)) (wirePair (wirePair coordsBits tBits) (wirePair pointAnswer
(wirePair planeAnswer curveAnswer)))`, where `q`, `d` and `D` are the lengths of the three words. -/
def primePointChecksProgram (bits : List Bool) : List Bool :=
  let config := wirePairPrefix bits
  let q := (wirePairPrefix config).length
  let d := (wirePairPrefix (wirePairSuffix config)).length
  let D := (wirePairSuffix (wirePairSuffix config)).length
  let frame := wirePairPrefix (wirePairSuffix bits)
  let coords := wirePairPrefix frame
  let t := primeDecodeValue q (wirePairSuffix frame)
  let answers := wirePairSuffix (wirePairSuffix bits)
  let alpha := primeAnswerFieldValue q (wirePairPrefix answers)
  let plane := wirePairPrefix (wirePairSuffix answers)
  let curve := wirePairSuffix (wirePairSuffix answers)
  if alpha=primeAnswerCurveValue q D curve t ∧
      alpha=primeAnswerPlaneValue q d plane (primeCoordinateValue q coords 0) (primeCoordinateValue q coords 1)
    then [true] else [false]

attribute [local irreducible] primeAnswerFieldValue primeAnswerCurveValue primeAnswerPlaneValue

open UniqueGames.DKKMS in
theorem frontierPrimePointCheck_eq_program (a : List Bool) :
    (if frontierPrimePointCheck a then [true] else [false]) = primePointChecksProgram a := by
  simp only [frontierPrimePointCheck, primePointChecksProgram, frontierPrimeAnswerFieldValue, primeAnswerFieldValue,
    frontierPrimeAnswerCurveValue_eq, frontierPrimeAnswerPlaneValue, primeAnswerPlaneValue,
    frontierPrimePlaneValid_eq, primePlaneValid_eq_true, frontierPrimeBivariateValue_eq,
    frontierPrimeCoordinateValue_eq, frontierPrimeDecodeValue, primeDecodeValue,
    Cslib.BitString.lsbValue_eq_foldr_bit, decide_eq_true_eq]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem primePointChecksProgram_computableInPolyTime :
    ComputableInPolyTime primePointChecksProgram encBits encBits := by
  have h := ComputableInPolyTime.ite' (frontierPrimePointCheck_computableInPolyTime)
    (const (encOut := encBits) [true]) (const [false])
  exact h.of_enc_eq fun a => congrArg encBits (frontierPrimePointCheck_eq_program a).symm

theorem primePointChecksProgram_zmod {q : ℕ} [Fact q.Prime]
    (d D : ℕ) (qword dword Dword : List Bool)
    (hq : qword.length=q) (hd : dword.length=d) (hD : Dword.length=D)
    (coords : Fin 2 → ZMod q) (t : ZMod q) (point plane curve : List Bool) :
    primePointChecksProgram (wirePair (wirePair qword (wirePair dword Dword))
      (wirePair (wirePair (primeVectorBits coords) (primeEncodeValue q t.val))
        (wirePair point (wirePair plane curve)))) =
      [decide (ComposedAnswerAlphabet.field (primeComposedAnswerDecode (q := q) d D point) =
          MvPolynomial.eval (fun _ : Fin 1 => t)
            (ComposedAnswerAlphabet.curvePoly (primeComposedAnswerDecode (q := q) d D curve)) ∧
        ComposedAnswerAlphabet.field (primeComposedAnswerDecode (q := q) d D point) =
          MvPolynomial.eval coords
            (ComposedAnswerAlphabet.planePoly (primeComposedAnswerDecode (q := q) d D plane)))] := by
  simp only [primePointChecksProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, hq,hd,hD,primeDecodeValue_encode]
  rw [primeCoordinateValue_encode coords ⟨0,by decide⟩,primeCoordinateValue_encode coords ⟨1,by decide⟩]
  simp only [show (⟨0,by decide⟩ : Fin 2)=0 from by decide,
    show (⟨1,by decide⟩ : Fin 2)=1 from by decide]
  rw [primeAnswerFieldValue_zmod d D,primeAnswerCurveValue_zmod d D,
    primeAnswerPlaneValue_zmod d D]
  simp only [(ZMod.val_injective q).eq_iff]
  split_ifs with h
  · rw [decide_eq_true h]
  · rw [decide_eq_false h]

theorem primePointChecksProgram_fromExact {q : ℕ} [Fact q.Prime]
    (d D : ℕ) (qword dword Dword : List Bool)
    (hq : qword.length=q) (hd : dword.length=d) (hD : Dword.length=D)
    (coords : Fin 2 → ZMod q) (t : ZMod q)
    (point plane curve : Answer (composedAnswerBitBudget (Nat.clog 2 q) d D)) :
    let decode := decodeComposedAnswerExact (ZMod q) (Nat.clog 2 q) d D
    primePointChecksProgram (wirePair (wirePair qword (wirePair dword Dword))
      (wirePair (wirePair (primeVectorBits coords) (primeEncodeValue q t.val))
        (wirePair (primeComposedAnswerEncode (decode point))
          (wirePair (primeComposedAnswerEncode (decode plane)) (primeComposedAnswerEncode (decode curve)))))) =
      [decide (ComposedAnswerAlphabet.field (decode point) =
          MvPolynomial.eval (fun _ : Fin 1 => t) (ComposedAnswerAlphabet.curvePoly (decode curve)) ∧
        ComposedAnswerAlphabet.field (decode point) =
          MvPolynomial.eval coords (ComposedAnswerAlphabet.planePoly (decode plane)))] := by
  dsimp only
  rw [primePointChecksProgram_zmod d D qword dword Dword hq hd hD,
    primeComposedAnswerDecode_encode,primeComposedAnswerDecode_encode,primeComposedAnswerDecode_encode]

/-- For all raw answer words, including malformed and wrong-tag words, there are fixed-width
answer words whose `decodeComposedAnswerExact` decodings agree with the `primeComposedAnswerDecode`
decodings of the raw words, and on which `primePointChecksProgram` computes the two point checks. -/
theorem primePointChecksProgram_toExact {q : ℕ} [Fact q.Prime]
    (d D : ℕ) (qword dword Dword : List Bool)
    (hq : qword.length=q) (hd : dword.length=d) (hD : Dword.length=D)
    (coords : Fin 2 → ZMod q) (t : ZMod q) (point plane curve : List Bool) :
    ∃ point' plane' curve' : Answer (composedAnswerBitBudget (Nat.clog 2 q) d D),
      let decode := decodeComposedAnswerExact (ZMod q) (Nat.clog 2 q) d D
      decode point'=primeComposedAnswerDecode d D point ∧
      decode plane'=primeComposedAnswerDecode d D plane ∧
      decode curve'=primeComposedAnswerDecode d D curve ∧
      primePointChecksProgram (wirePair (wirePair qword (wirePair dword Dword))
        (wirePair (wirePair (primeVectorBits coords) (primeEncodeValue q t.val)) (wirePair point (wirePair plane curve)))) =
        [decide (ComposedAnswerAlphabet.field (decode point') =
            MvPolynomial.eval (fun _ : Fin 1 => t) (ComposedAnswerAlphabet.curvePoly (decode curve')) ∧
          ComposedAnswerAlphabet.field (decode point') =
            MvPolynomial.eval coords (ComposedAnswerAlphabet.planePoly (decode plane')))] := by
  have hcard : Fintype.card (ZMod q)≤2^(Nat.clog 2 q) := by
    rw [ZMod.card]
    exact Nat.le_pow_clog (by decide : 1<2) q
  refine ⟨encodeComposedAnswerExact hcard (primeComposedAnswerDecode d D point),
    encodeComposedAnswerExact hcard (primeComposedAnswerDecode d D plane),
    encodeComposedAnswerExact hcard (primeComposedAnswerDecode d D curve),?_⟩
  simp only [decodeComposedAnswerExact_encode,true_and]
  exact primePointChecksProgram_zmod d D qword dword Dword hq hd hD coords t point plane curve

end PCP.HarshaSudan
