import PCP.HarshaSudan.Encoded.VerifierSource.FrontierAnswerPrefix
import PCP.HarshaSudan.Encoded.APPrimeSource.FrontierContext
import PCP.HarshaSudan.Encoded.MIP.FrontierTape

/-! Build the context consumed by the compact Frontier verifier. -/

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS

/-- Compute the compact context using Frontier geometry and constraint scans. -/
def frontierHSContext (C scale u : ℕ) (source tape : List Bool) : List Bool :=
  let outer := (frontierSourceGraphGeometry C scale u source).1
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  let N := frontierHSGridSize C source
  let offGrid := frontierOffGrid outer.length m N scale tape
  let controls := frontierHSControlPacket C scale source
  let exactWidth := List.replicate (frontierHSExactAnswerWidth C scale u source) false
  let paddedWidth := List.replicate (frontierHSPaddedAnswerWidth C scale u source) false
  let coords := frontierSampleCoordinates scale outer.length m tape
  let rank := frontierSourceMIPTailRank C scale u source tape
  let constraint := frontierSourceGapPCSContext C scale u source rank
  wirePair [offGrid] (wirePair (wirePair outer controls)
    (wirePair (wirePair exactWidth paddedWidth) (wirePair coords constraint)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierHSContext_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierHSContext C scale u p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hout := ((frontierSourceGraphGeometry_computableInPolyTime C scale u).comp hs).fst'
  have hwidth := length_bits.comp hout
  have hm := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 3)
  have hN := (frontierHSGridSize_computableInPolyTime C).comp hs
  have hflag := frontierOffGrid_computableInPolyTime.comp
    (ht.prod (hwidth.prod (hm.prod (hN.prod (const scale)))))
  have hoff := ComputableInPolyTime.ite' hflag (const (encOut := encBits) [true]) (const [false])
  have hctrl := (frontierHSControlPacket_computableInPolyTime C scale).comp hs
  have he := (bitsReplicate false).comp ((frontierHSExactAnswerWidth_computableInPolyTime C scale u).comp hs)
  have hp := (bitsReplicate false).comp ((frontierHSPaddedAnswerWidth_computableInPolyTime C scale u).comp hs)
  have hcoord := frontierSampleCoordinates_computableInPolyTime scale hwidth hm ht
  have hr := frontierSourceMIPTailRank_computableInPolyTime C scale u
  have hc := (frontierSourceGapPCSContext_computableInPolyTime C scale u).comp (hs.prod hr)
  have pack := wirePair_computableInPolyTime
  have hgeometry := pack.comp (hout.prod hctrl)
  have hwidths := pack.comp (he.prod hp)
  have hmore := pack.comp (hcoord.prod hc)
  have h := pack.comp (hoff.prod (pack.comp (hgeometry.prod (pack.comp (hwidths.prod hmore)))))
  apply h.of_enc_eq
  rintro ⟨source, tape⟩
  simp only [frontierHSContext, Function.comp_def]
  have hb (b : Bool) : [b] = (if b then [true] else [false]) := by cases b <;> rfl
  rw [hb (frontierOffGrid (frontierSourceGraphGeometry C scale u source).1.length
    (frontierSourceMM C scale (frontierTotalSourceSize source) + 3)
    (frontierHSGridSize C source) scale tape)]

end PCP.HarshaSudan.BinaryPolynomial
