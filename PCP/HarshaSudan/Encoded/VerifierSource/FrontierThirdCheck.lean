import PCP.HarshaSudan.Encoded.Verifier.FrontierNodeBatch
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierControls
import PCP.HarshaSudan.VerifierSizes
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierAcceptance
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierContextDecision

namespace PCP.HarshaSudan


namespace BinaryPolynomial

/-- Run step (c) using the Frontier raw-variety reader and GapPCS checker. -/
def frontierHSThirdCheck (C scale u : ℕ) (source : List Bool) (rank : ℕ)
    (answers : List Bool) : Bool :=
  let controls := frontierHSControl C scale source
  let outer := (frontierSourceModuli C scale u source).1
  let budget := hsAnswerBitBudget outer.length scale controls.1 controls.2.1
  let raw := frontierFieldSlot budget answers 2
  let batch := frontierHSRawVarietyNodeBatch scale outer raw
    (scale * controls.2.1 * controls.1) controls.2.1 controls.2.2
  frontierSourceGapPCSConstraint C scale u source rank batch

theorem frontierHSThirdCheck_eq_compact_of_schedule (C scale u : ℕ) (source : List Bool)
    (rank : ℕ) (answers : List Bool)
    (he : 0 < frontierSourceE C scale (frontierTotalSourceSize source))
    (hc : 2 ^ frontierSourceE C scale (frontierTotalSourceSize source) ≤
      (sourceCapProgram C scale source).length) :
    let ctrl := frontierHSControl C scale source
    let outer := (frontierSourceModuli C scale u source).1
    let batch := frontierHSRawVarietyNodeBatch scale outer
      (frontierFieldSlot (hsAnswerBitBudget outer.length scale ctrl.1 ctrl.2.1) answers 2)
      (scale * ctrl.2.1 * ctrl.1) ctrl.2.1 ctrl.2.2
    frontierHSThirdCheck C scale u source rank answers =
      frontierGapPCSContextDecision (frontierSourceGapPCSContext C scale u source rank) batch := by
  exact (frontierSourceGapPCSContext_decision_eq_direct_of_schedule
    C scale u source _ rank he hc).symm

attribute [local irreducible] frontierHSControl frontierSourceModuli
  frontierHSRawVarietyNodeBatch frontierFieldSlot frontierSourceGapPCSConstraint

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSThirdCheck_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierHSThirdCheck C scale u p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits)) encBool := by
  let args := Turing.MultiTapeTM.encPair encUnary encBits
  have hs := fst encBits args
  have hr := snd encBits args
  have hc := (frontierHSControl_computableInPolyTime C scale).comp hs
  have hl := ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).fst'
  have hw := length_bits.comp hl
  have hD := unary_mul' (unary_mul' (const scale) hc.snd'.fst') hc.fst'
  have hplane := (unary_pow 2).comp (unary_add' hc.fst' (const 1))
  have hvariety := (unary_pow scale).comp (unary_add' hD (const 1))
  have hcount := unary_add' (unary_add' (const 1) hplane) hvariety
  have hb := unary_add' (const 2) (unary_mul' hcount hw)
  have hraw := frontierFieldSlot_computableInPolyTime.comp (hb.prod (hr.snd'.prod (const 2)))
  have hbatch := (frontierHSRawVarietyNodeBatch_computableInPolyTime scale).comp
    ((hl.prod hraw).prod (hD.prod hc.snd'))
  unfold frontierHSThirdCheck hsAnswerBitBudget hsAnswerCoeffCount
  simpa only [Function.comp_def] using
    (frontierSourceGapPCSConstraint_computableInPolyTime C scale u).comp
      (hs.prod (hr.fst'.prod hbatch))

end BinaryPolynomial

end PCP.HarshaSudan
