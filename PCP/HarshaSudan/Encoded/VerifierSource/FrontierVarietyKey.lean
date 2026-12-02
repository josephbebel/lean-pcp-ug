import PCP.HarshaSudan.Encoded.MIP.FrontierVarietyMatrix
import PCP.HarshaSudan.Encoded.MIP.FrontierPlanePoint
import PCP.HarshaSudan.Encoded.Verifier.FrontierAlphaVector
import PCP.HarshaSudan.Encoded.Verifier.FrontierWeights

namespace PCP.HarshaSudan.BinaryPolynomial

/-- The third prover's matrix and anchoring vector. -/
def frontierHSVarietyKey (C scale u : ℕ) (source tape : List Bool) : List Bool × List Bool :=
  let lower := (frontierSourceModuli C scale u source).1
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  let ctrl := frontierHSControl C scale source
  let spatial := (tape.drop ((3 * m + 2) * lower.length)).take (scale * lower.length)
  let matrix := frontierMIPMatrix C scale u source tape
  let a := frontierPlanePointVector lower tape m
  let v := HSArbitraryGridProduct.frontierHSWeightedVector scale lower spatial matrix
    ctrl.2.1 ctrl.2.2 m
  let Z := HSVanishingProduct.frontierHSVanishing scale lower spatial ctrl.2.1
  (matrix, frontierHSAlphaVector lower a v Z m)

attribute [local irreducible] frontierMIPMatrix frontierHSAlphaVector frontierPlanePointVector
  HSArbitraryGridProduct.frontierHSWeightedVector HSVanishingProduct.frontierHSVanishing

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSVarietyKey_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool => frontierHSVarietyKey C scale u x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) (Turing.MultiTapeTM.encPair encBits encBits) := by
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hl := ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).fst'
  have hw := length_bits.comp hl
  have hm := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 3)
  have hc := ((frontierHSControl_computableInPolyTime C scale).comp hs).snd'
  have hoff := unary_mul' (unary_add' (unary_mul' (const 3) hm) (const 2)) hw
  have hz := bitsTakeWithInput (bitsDropWithInput ht hoff) (unary_mul' (const scale) hw)
  have hmat := frontierMIPMatrix_computableInPolyTime C scale u
  have ha := frontierPlanePointVector_computableInPolyTime.comp (hl.prod (ht.prod hm))
  have hv := (HSArbitraryGridProduct.frontierHSWeightedVector_computableInPolyTime scale).comp
    ((hl.prod (hz.prod hmat)).prod (hc.fst'.prod (hc.snd'.prod hm)))
  have hZ := (HSVanishingProduct.frontierHSVanishing_computableInPolyTime scale).comp
    (hl.prod (hz.prod hc.fst'))
  have hα := frontierHSAlphaVector_computableInPolyTime.comp
    ((hl.prod ha).prod (hv.prod (hZ.prod hm)))
  unfold frontierHSVarietyKey
  simpa only [Function.comp_def] using hmat.prod hα

end PCP.HarshaSudan.BinaryPolynomial
