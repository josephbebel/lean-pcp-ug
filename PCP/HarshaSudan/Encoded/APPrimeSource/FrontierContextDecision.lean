import PCP.HarshaSudan.Encoded.APPrime.FrontierChecks
import PCP.HarshaSudan.Encoded.Psi.FrontierCheck
import UniqueGames.DKKMS.WirePairReader
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierContext
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierAcceptance

/-! GapPCS decision from a precomputed Frontier constraint packet. -/

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- Evaluate the first GapPCS residual using the data stored in the context packet. -/
def frontierGapPCSContextResidual (context answers : List Bool) : Bool :=
  let params := wirePairPrefix context
  let outer := wirePairPrefix params
  let inner := wirePairPrefix (wirePairSuffix params)
  let beta := wirePairSuffix (wirePairSuffix params)
  let work := wirePairSuffix context
  let m := (wirePairPrefix work).length
  let data := wirePairSuffix (wirePairSuffix work)
  let point := wirePairPrefix data
  let that := wirePairSuffix data
  let slot (j : ℕ) := (answers.drop (j * outer.length)).take outer.length
  let tag := (point.drop ((m + 1) * outer.length)).take outer.length
  frontierColorPsiResidual inner outer beta
    [that, slot (m + 4), slot (m + 5), slot (m + 6), slot (m + 7), slot (m + 8), tag] (slot 1)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierGapPCSContextResidual_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierGapPCSContextResidual p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBool := by
  let input := Turing.MultiTapeTM.encPair encBits encBits
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hparams := head.comp (fst encBits encBits)
  have hout := head.comp hparams
  have hin := head.comp (tail.comp hparams)
  have hb := tail.comp (tail.comp hparams)
  have hwork := tail.comp (fst encBits encBits)
  have hm := length_bits.comp (head.comp hwork)
  have hdata := tail.comp (tail.comp hwork)
  have hpoint := head.comp hdata
  have hthat := tail.comp hdata
  have hw := length_bits.comp hout
  have slot {n : List Bool × List Bool → ℕ}
      (hn : ComputableInPolyTime n input Turing.MultiTapeTM.encUnary) :=
    bitsTakeWithInput (bitsDropWithInput (snd encBits encBits) (unary_mul' hn hw)) hw
  have htag := bitsTakeWithInput (bitsDropWithInput hpoint (unary_mul' (unary_add' hm (const 1)) hw)) hw
  let words := Turing.MultiTapeTM.encList encBits
  have prepend {a : _ → List Bool} {b : _ → List (List Bool)}
      (h₁ : ComputableInPolyTime a input encBits) (h₂ : ComputableInPolyTime b input words) :=
    (ComputableInPolyTime.cons encBits).comp (h₁.prod h₂)
  have hvalues := prepend hthat (prepend (slot (unary_add' hm (const 4)))
    (prepend (slot (unary_add' hm (const 5))) (prepend (slot (unary_add' hm (const 6)))
      (prepend (slot (unary_add' hm (const 7))) (prepend (slot (unary_add' hm (const 8)))
        (prepend htag (const (encOut := words) [])))))))
  simpa only [frontierGapPCSContextResidual, Function.comp_def] using
    frontierColorPsiResidual_computableInPolyTime.comp ((((hout.prod hb).prod hin).prod hvalues).prod
      (slot (const 1)))

/-- Decide the GapPCS constraints with the data stored in the context packet. -/
def frontierGapPCSContextDecision (context answers : List Bool) : Bool :=
  let outer := wirePairPrefix (wirePairPrefix context)
  let work := wirePairSuffix context
  let dim := (wirePairPrefix work).length + 2
  let orders := wirePairSuffix work
  let count := (wirePairPrefix orders).length
  let point := wirePairPrefix (wirePairSuffix orders)
  (frontierGapPCSContextResidual context answers &&
    frontierPointAmplificationCheck outer answers point dim count) &&
    frontierTerminalCheck outer answers dim

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierGapPCSContextDecision_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierGapPCSContextDecision p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBool := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hcontext := fst encBits encBits
  have ha := snd encBits encBits
  have hout := head.comp (head.comp hcontext)
  have hwork := tail.comp hcontext
  have hd := unary_add' (length_bits.comp (head.comp hwork)) (const 2)
  have horders := tail.comp hwork
  have hn := length_bits.comp (head.comp horders)
  have hp := head.comp (tail.comp horders)
  have hamp := frontierPointAmplificationCheck_computableInPolyTime.comp
    (hout.prod (ha.prod (hp.prod (hd.prod hn))))
  have ht := frontierTerminalCheck_computableInPolyTime.comp (hout.prod (ha.prod hd))
  simpa only [frontierGapPCSContextDecision, Function.comp_def] using
    bool_and' (bool_and' frontierGapPCSContextResidual_computableInPolyTime hamp) ht

/-- Unpack a source context and identify the tag read by the residual check. -/
theorem frontierSourceGapPCSContext_decision (C scale u : ℕ)
    (source answers : List Bool) (rank : ℕ) :
    let fields := frontierSourceGraphGeometry C scale u source
    let outer := fields.1
    let beta := fields.2.1
    let inner := fields.2.2
    let m := frontierSourceMM C scale (frontierTotalSourceSize source)
    let cap := (sourceOuterCapProgram C scale u source).length
    let order (w : List Bool) := if w.isEmpty then 1 else min cap (2 ^ w.length)
    let slot (j : ℕ) := (answers.drop (j * outer.length)).take outer.length
    let tag := frontierPointWord outer.length (rank / (order outer) ^ (m + 1) % order outer)
    frontierGapPCSContextDecision (frontierSourceGapPCSContext C scale u source rank) answers =
      ((frontierColorPsiResidual inner outer beta
        [frontierWeightedScan C scale u source rank, slot (m + 4), slot (m + 5),
          slot (m + 6), slot (m + 7), slot (m + 8), tag] (slot 1) &&
        frontierPointAmplificationCheck outer answers
          (frontierPointVector outer.length (order outer) rank (m + 2)) (m + 2) (order inner)) &&
        frontierTerminalCheck outer answers (m + 2)) := by
  dsimp only [frontierGapPCSContextDecision, frontierGapPCSContextResidual,
    frontierSourceGapPCSContext, frontierSourceGraphGeometry]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate,
    frontierPointVector_coordinate _ _ _ _ _ (Nat.lt_succ_self _)]

theorem frontierPointWord_binaryRadix (width rank i : ℕ) :
    frontierPointWord width (rank / (2 ^ width) ^ i % (2 ^ width)) =
      (Cslib.BitString.lowBits width (rank >>> (width * i))).reverse := by
  rw [frontierPointWord_eq_lowBits, Cslib.BitString.lowBits_mod_two_pow,
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem frontierPointAmplificationCheck_binaryRadix (outer answers : List Bool)
    (dim count rank : ℕ) :
    frontierPointAmplificationCheck outer answers
        (frontierPointVector outer.length (2 ^ outer.length) rank dim) dim count =
      frontierAmplificationCheck outer answers dim count rank := by
  have hrow (i : ℕ) (hi : i < dim) :
      frontierPointAmplificationRow outer answers
          (frontierPointVector outer.length (2 ^ outer.length) rank dim) dim count i =
        frontierAmplificationRow outer answers dim count rank i := by
    have hcoord := frontierPointVector_coordinate outer.length (2 ^ outer.length) rank dim i hi
    rw [Nat.mul_comm i outer.length, frontierPointWord_binaryRadix] at hcoord
    simp only [frontierPointAmplificationRow, frontierAmplificationRow, frontierFieldSlot, hcoord]
  apply Bool.eq_iff_iff.mpr
  simp only [frontierPointAmplificationCheck, frontierAmplificationCheck, List.all_eq_true,
    List.mem_range]
  exact ⟨fun h i hi => hrow i hi ▸ h i hi, fun h i hi => (hrow i hi).symm ▸ h i hi⟩

theorem frontierSourceGapPCSContext_decision_eq_direct (C scale u : ℕ)
    (source answers : List Bool) (rank : ℕ)
    (houter : 2 ^ (frontierSourceModuli C scale u source).1.length ≤
      (sourceOuterCapProgram C scale u source).length)
    (hinner : (frontierSourceModuli C scale u source).2.isEmpty = false) :
    frontierGapPCSContextDecision (frontierSourceGapPCSContext C scale u source rank) answers =
      frontierSourceGapPCSConstraint C scale u source rank answers := by
  rw [frontierSourceGapPCSContext_decision]
  dsimp only [frontierSourceGraphGeometry, frontierSourceGapPCSConstraint,
    frontierSourceFirstEvolution]
  have horder (w : List Bool)
      (hw : 2 ^ w.length ≤ (sourceOuterCapProgram C scale u source).length) :
      (if w.isEmpty then 1 else min (sourceOuterCapProgram C scale u source).length
        (2 ^ w.length)) = 2 ^ w.length := by
    by_cases h : w.isEmpty
    · have : w = [] := List.isEmpty_iff.mp h
      subst w
      rfl
    · simp [h, min_eq_right hw]
  simp only [horder _ houter, hinner, Bool.false_eq_true, ite_false,
    frontierPointWord_binaryRadix, frontierPointAmplificationCheck_binaryRadix]
  rw [Nat.mul_comm 1]
  simp only [Nat.mul_comm _ (frontierSourceModuli C scale u source).1.length]

theorem frontierSourceGapPCSContext_decision_eq_direct_of_schedule (C scale u : ℕ)
    (source answers : List Bool) (rank : ℕ)
    (he : 0 < frontierSourceE C scale (frontierTotalSourceSize source))
    (hc : 2 ^ frontierSourceE C scale (frontierTotalSourceSize source) ≤
      (sourceCapProgram C scale source).length) :
    frontierGapPCSContextDecision (frontierSourceGapPCSContext C scale u source rank) answers =
      frontierSourceGapPCSConstraint C scale u source rank answers := by
  apply frontierSourceGapPCSContext_decision_eq_direct
  · simp only [frontierSourceModuli, frontierPrimitiveModulusSearch_length, sourceOuterCapProgram,
      List.length_replicate]
    rw [Nat.mul_comm u, pow_mul]
    exact Nat.pow_le_pow_left hc u
  · have hpos : 0 < (frontierSourceModuli C scale u source).2.length := by
      simpa only [frontierSourceModuli, frontierPrimitiveModulusSearch_length] using he
    cases h : (frontierSourceModuli C scale u source).2.isEmpty
    · rfl
    · simp [List.isEmpty_iff.mp h] at hpos

end PCP.HarshaSudan.BinaryPolynomial
