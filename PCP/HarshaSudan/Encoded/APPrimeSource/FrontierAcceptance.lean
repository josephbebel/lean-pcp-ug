import PCP.HarshaSudan.Encoded.APPrime.FrontierWeightedScan
import PCP.HarshaSudan.Encoded.APPrime.FrontierChecks
import PCP.HarshaSudan.Encoded.Psi.FrontierCheck

/-! Acceptance checks for the source-selected Frontier verifier. -/

namespace PCP.HarshaSudan.BinaryPolynomial

/-- Check the first evolution rule at an outer grid rank using Frontier programs. -/
def frontierSourceFirstEvolution (C scale u : ℕ)
    (source : List Bool) (pointRank : ℕ) (answers : List Bool) : Bool :=
  let fields := frontierSourceModuli C scale u source
  let outer := fields.1
  let beta := frontierRootSearch outer fields.2 (sourceOuterCapProgram C scale u source).length
  let m := frontierSourceMM C scale (frontierTotalSourceSize source)
  let slot := fun i => (answers.drop (outer.length * i)).take outer.length
  let tag := (Cslib.BitString.lowBits outer.length (pointRank >>> (outer.length * (m + 1)))).reverse
  let that := frontierWeightedScan C scale u source pointRank
  frontierColorPsiResidual fields.2 outer beta
    [that, slot (m + 4), slot (m + 5), slot (m + 6), slot (m + 7), slot (m + 8), tag] (slot 1)

attribute [local irreducible] frontierSourceModuli frontierWeightedScan frontierRootSearch
  frontierColorPsiResidual

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceFirstEvolution_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceFirstEvolution C scale u p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits))
      encBool := by
  let args := Turing.MultiTapeTM.encPair encUnary encBits
  let input := Turing.MultiTapeTM.encPair encBits args
  let words := encList encBits
  have hs := fst encBits args
  have hp := (snd encBits args).fst'
  have ha := (snd encBits args).snd'
  have hf := (frontierSourceModuli_computableInPolyTime C scale u).comp hs
  have hw := length_bits.comp hf.fst'
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)
  have hc := (sourceOuterCapProgram_length_computableInPolyTime C scale u).comp hs
  have hb := frontierRootSearch_computableInPolyTime.comp (hf.prod hc)
  have slot {n : List Bool × ℕ × List Bool → ℕ}
      (hn : ComputableInPolyTime n input encUnary) :=
    bitsTakeWithInput (bitsDropWithInput ha (unary_mul' hw hn)) hw
  have ht := bitsReverse.comp (bitsLow hw (binary_shiftRight' (unary_to_binary.comp hp)
    (unary_to_binary.comp (unary_mul' hw (unary_add' hm (const 1))))))
  have hthat := (frontierWeightedScan_computableInPolyTime C scale u).comp (hs.prod hp)
  have prepend {a : _ → List Bool} {b : _ → List (List Bool)}
      (h₁ : ComputableInPolyTime a input encBits) (h₂ : ComputableInPolyTime b input words) :=
    (ComputableInPolyTime.cons encBits).comp (h₁.prod h₂)
  have hvalues := prepend hthat (prepend (slot (unary_add' hm (const 4)))
    (prepend (slot (unary_add' hm (const 5))) (prepend (slot (unary_add' hm (const 6)))
      (prepend (slot (unary_add' hm (const 7))) (prepend (slot (unary_add' hm (const 8)))
        (prepend ht (const (encOut := words) [])))))))
  unfold frontierSourceFirstEvolution
  simpa only [Function.comp_def] using frontierColorPsiResidual_computableInPolyTime.comp
    ((((hf.fst'.prod hb).prod hf.snd').prod hvalues).prod (slot (const 1)))

/-- Evaluate all GapPCS constraints at an outer point with the Frontier machine programs. -/
def frontierSourceGapPCSConstraint (C scale u : ℕ)
    (source : List Bool) (pointRank : ℕ) (answers : List Bool) : Bool :=
  let fields := frontierSourceModuli C scale u source
  let dim := frontierSourceMM C scale (frontierTotalSourceSize source) + 2
  let count := min (sourceOuterCapProgram C scale u source).length (2 ^ fields.2.length)
  (frontierSourceFirstEvolution C scale u source pointRank answers &&
    frontierAmplificationCheck fields.1 answers dim count pointRank) &&
    frontierTerminalCheck fields.1 answers dim

attribute [local irreducible] frontierSourceFirstEvolution frontierAmplificationCheck frontierTerminalCheck

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceGapPCSConstraint_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool =>
      frontierSourceGapPCSConstraint C scale u p.1 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary encBits))
      encBool := by
  let args := Turing.MultiTapeTM.encPair encUnary encBits
  have hs := fst encBits args
  have hr := snd encBits args
  have hf := (frontierSourceModuli_computableInPolyTime C scale u).comp hs
  have hd := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 2)
  have hc := (sourceOuterCapProgram_length_computableInPolyTime C scale u).comp hs
  have hn := binary_min_unary' hc (binary_pow' (const 2) (length_bits.comp hf.snd'))
  have ha := frontierAmplificationCheck_computableInPolyTime.comp
    ((hf.fst'.prod hr.snd').prod (hd.prod (hn.prod hr.fst')))
  have ht := frontierTerminalCheck_computableInPolyTime.comp (hf.fst'.prod (hr.snd'.prod hd))
  unfold frontierSourceGapPCSConstraint
  simpa only [Function.comp_def] using
    bool_and' (bool_and' (frontierSourceFirstEvolution_computableInPolyTime C scale u) ha) ht

end PCP.HarshaSudan.BinaryPolynomial
