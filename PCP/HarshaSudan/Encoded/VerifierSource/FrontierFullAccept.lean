import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import PCP.HarshaSudan.Encoded.Verifier.FrontierConsistency
import PCP.HarshaSudan.Encoded.FrontierCNFEval

/-! The complete Frontier verdict, including the bounded 3SAT fallback. -/

namespace PCP.HarshaSudan.BinaryPolynomial

/-- The three-prover verdict using Frontier algorithms for source parameters and all tape checks. -/
def frontierHSFullAccept (C scale u : ℕ) (source tape answers : List Bool) : Bool :=
  let outer := (frontierSourceModuli C scale u source).1
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  let gridSize := (frontierHSControl C scale source).2.1
  let raw := frontierHSAnswerPrefix C scale u source answers
  let rank := frontierSourceMIPTailRank C scale u source tape
  !frontierOffGrid outer.length m gridSize scale tape ||
    (frontierSourceHSConsistency C scale u source tape raw &&
      frontierHSThirdCheck C scale u source rank raw)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSFullAccept_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      frontierHSFullAccept C scale u p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits))
      encBool := by
  let args := Turing.MultiTapeTM.encPair encBits encBits
  have hs := fst encBits args
  have ht := (snd encBits args).fst'
  have ha := (snd encBits args).snd'
  have hw := length_bits.comp ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).fst'
  have hm := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 3)
  have hg := ((frontierHSControl_computableInPolyTime C scale).comp hs).snd'.fst'
  have hoff := frontierOffGrid_computableInPolyTime.comp
    (ht.prod (hw.prod (hm.prod (hg.prod (const scale)))))
  have hraw := (frontierHSAnswerPrefix_computableInPolyTime C scale u).comp (hs.prod ha)
  have hr := (frontierSourceMIPTailRank_computableInPolyTime C scale u).comp (hs.prod ht)
  have hc := (frontierSourceHSConsistency_computableInPolyTime C scale u).comp
    (hs.prod (ht.prod hraw))
  have hv := (frontierHSThirdCheck_computableInPolyTime C scale u).comp
    (hs.prod (hr.prod hraw))
  simpa only [frontierHSFullAccept, Function.comp_def] using
    bool_or.comp ((bool_not.comp hoff).prod (bool_and' hc hv))

/-- The Frontier verifier with exhaustive search below the fixed source-size threshold. -/
def frontierHSVerifierAccept (C scale u threshold : ℕ) (source tape answers : List Bool) : Bool :=
  if threshold ≤ frontierTotalSourceSize source then
    frontierHSFullAccept C scale u source tape answers
  else (boundedEncodedDecision threshold source).getD 0 false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSVerifierAccept_computableInPolyTime (C scale u threshold : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      frontierHSVerifierAccept C scale u threshold p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits))
      encBool := by
  have hs := fst encBits (Turing.MultiTapeTM.encPair encBits encBits)
  have hsize := frontierTotalSourceSize_computableInPolyTime.comp hs
  have hb : ComputableInPolyTime (boundedEncodedDecision threshold) encBits encBits :=
    boundedEncodedDecision_computableInPolyTime threshold
  have hsmall := bitsGetDWithInput (hb.comp hs) (const 0) false
  have h := ComputableInPolyTime.ite (unary_le' (const threshold) hsize)
    (frontierHSFullAccept_computableInPolyTime C scale u) hsmall
  apply h.of_enc_eq
  intro p
  by_cases hn : threshold ≤ frontierTotalSourceSize p.1 <;>
    simp [frontierHSVerifierAccept, hn]

end PCP.HarshaSudan.BinaryPolynomial
