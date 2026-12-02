import PCP.HarshaSudan.Encoded.APPrime.FrontierWeightedScan
import PCP.HarshaSudan.Encoded.MIP.FrontierPointVector

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS in
/-- Build the source-selected constraint packet with the capped field cardinalities. -/
def frontierSourceGapPCSContext (C scale u : ℕ) (source : List Bool) (rank : ℕ) : List Bool :=
  let (outer, beta, inner) := frontierSourceGraphGeometry C scale u source
  let mm := frontierSourceMM C scale (frontierTotalSourceSize source)
  let cap := (sourceOuterCapProgram C scale u source).length
  let order (w : List Bool) := if w.isEmpty then 1 else min cap (2 ^ w.length)
  let point := frontierPointVector outer.length (order outer) rank (mm + 2)
  wirePair (wirePair outer (wirePair inner beta))
    (wirePair (List.replicate mm false)
      (wirePair (List.replicate (order inner) false)
        (wirePair point (frontierWeightedScan C scale u source rank))))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierSourceGapPCSContext_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierSourceGapPCSContext C scale u p.1 p.2)
      (encPair encBits encUnary) encBits := by
  have hs := fst encBits encUnary
  have hr := snd encBits encUnary
  have hf := (frontierSourceGraphGeometry_computableInPolyTime C scale u).comp hs
  have hout := hf.fst'
  have hbeta := hf.snd'.fst'
  have hin := hf.snd'.snd'
  have hmm := (frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)
  have hcap := (sourceOuterCapProgram_length_computableInPolyTime C scale u).comp hs
  have order {g : List Bool × ℕ → List Bool}
      (hg : ComputableInPolyTime g (encPair encBits encUnary) encBits) :=
    ComputableInPolyTime.ite' (bitsIsEmpty.comp hg) (const 1)
      (binary_min_unary' hcap (binary_pow' (const 2) (length_bits.comp hg)))
  have hpoint := frontierPointVector_computableInPolyTime (length_bits.comp hout) (order hout)
    hr (unary_add' hmm (const 2))
  have hscan := frontierWeightedScan_computableInPolyTime C scale u
  have pack := wirePair_computableInPolyTime
  have h := pack.comp ((pack.comp (hout.prod (pack.comp (hin.prod hbeta)))).prod
    (pack.comp (((bitsReplicate false).comp hmm).prod
      (pack.comp (((bitsReplicate false).comp (order hin)).prod (pack.comp (hpoint.prod hscan)))))))
  exact h.of_enc_eq fun _ => rfl

/-- Bound the context by the lengths of its fields and its fixed-width point coordinates. -/
theorem frontierSourceGapPCSContext_length_le (C scale u : ℕ)
    (source : List Bool) (rank : ℕ) :
    let fields := frontierSourceGraphGeometry C scale u source
    let outer := fields.1
    let beta := fields.2.1
    let inner := fields.2.2
    let mm := frontierSourceMM C scale (frontierTotalSourceSize source)
    let qInner := if inner.isEmpty then 1
      else min (sourceOuterCapProgram C scale u source).length (2 ^ inner.length)
    (frontierSourceGapPCSContext C scale u source rank).length ≤
      4 * outer.length + 4 * inner.length + 2 * beta.length +
        2 * mm + 2 * qInner + 2 * ((mm + 2) * outer.length) + outer.length + 16 := by
  dsimp only [frontierSourceGapPCSContext]
  simp only [UniqueGames.DKKMS.wirePair_length, List.length_replicate, frontierPointVector_length]
  have hscan := frontierWeightedScan_length_le C scale u source rank
  change (frontierWeightedScan C scale u source rank).length ≤
    (frontierSourceGraphGeometry C scale u source).1.length at hscan
  dsimp only [frontierSourceGraphGeometry] at hscan ⊢
  omega

end PCP.HarshaSudan.BinaryPolynomial
