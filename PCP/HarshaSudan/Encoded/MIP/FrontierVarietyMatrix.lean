import PCP.HarshaSudan.Encoded.APPrime.FrontierQueryDispatch
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierControls
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace PCP.HarshaSudan.BinaryPolynomial

/-- Pads or truncates a row to exactly `width` bits. -/
def sourceMIPMatrixNormalize (width : ℕ) (row : List Bool) : List Bool :=
  (row ++ List.replicate width false).take width

theorem sourceMIPMatrixNormalize_length (width : ℕ) (row : List Bool) :
    (sourceMIPMatrixNormalize width row).length = width := by
  simp [sourceMIPMatrixNormalize]

theorem sourceMIPMatrixNormalize_eq_of_length (width : ℕ) (row : List Bool)
    (hlen : row.length = width) :
    sourceMIPMatrixNormalize width row = row := by
  simp [sourceMIPMatrixNormalize, hlen]

/-- Tabulate the source's query rows at the constraint selected by the composed tape. -/
def frontierMIPMatrix (C scale u : ℕ) (source tape : List Bool) : List Bool :=
  let width := (frontierSourceModuli C scale u source).1.length *
    (frontierSourceMM C scale (frontierTotalSourceSize source) + 3)
  let count := (frontierHSControl C scale source).2.2
  let rank := frontierSourceMIPTailRank C scale u source tape
  ((List.range count).map (fun i => sourceMIPMatrixNormalize width
    (frontierSourceGapPCSQuery C scale u source rank i))).flatten

attribute [local irreducible] frontierSourceGapPCSQuery

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierMIPMatrix_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool => frontierMIPMatrix C scale u x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  let input := Turing.MultiTapeTM.encPair encBits encBits
  have hs := fst encBits encBits
  have hw := length_bits.comp ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).fst'
  have hm := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 3)
  have hc := ((frontierHSControl_computableInPolyTime C scale).comp hs).snd'.snd'
  have hrank := frontierSourceMIPTailRank_computableInPolyTime C scale u
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hrow := (frontierSourceGapPCSQuery_computableInPolyTime C scale u).comp
    ((hs.comp hx).prod ((hrank.comp hx).prod hi))
  have hwidth := (unary_mul' hw hm).comp hx
  have hnorm := bitsTakeWithInput (bitsAppend hrow ((bitsReplicate false).comp hwidth)) hwidth
  have h := mapWithInput (range.comp hc)
    (f := fun x i => sourceMIPMatrixNormalize
      ((frontierSourceModuli C scale u x.1).1.length *
        (frontierSourceMM C scale (frontierTotalSourceSize x.1) + 3))
      (frontierSourceGapPCSQuery C scale u x.1 (frontierSourceMIPTailRank C scale u x.1 x.2) i))
    (by simpa only [sourceMIPMatrixNormalize, Function.comp_def] using hnorm)
  unfold frontierMIPMatrix
  simpa only [Function.comp_def] using h.bitsFlatten

end PCP.HarshaSudan.BinaryPolynomial
