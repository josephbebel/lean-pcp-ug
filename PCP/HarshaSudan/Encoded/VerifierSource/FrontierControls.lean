import PCP.HarshaSudan.Encoded.FrontierSourceParameters
import PCP.HarshaSudan.VerifierSizes
import UniqueGames.DKKMS.WirePair

/-! Control packet for the compact Frontier verifier. -/

namespace PCP.HarshaSudan

/-- The degree, grid size and query count of the source-selected verifier. -/
def frontierHSControl (C scale : ℕ) (source : List Bool) : ℕ × ℕ × ℕ :=
  let size := frontierTotalSourceSize source
  let m := frontierSourceMM C scale size
  let e := frontierSourceE C scale size
  let h := min (sourceCapProgram C scale source).length (2 ^ e)
  (2067 * (m + 2) * h + (m + 3), (Nat.clog 2 (C * size)) ^ 3, gapPCSQueryCount (m + 2) h)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSControl_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (frontierHSControl C scale) encBits
      (Turing.MultiTapeTM.encPair encUnary (Turing.MultiTapeTM.encPair encUnary encUnary)) := by
  have hs := frontierTotalSourceSize_computableInPolyTime
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp hs
  have he := (frontierSourceE_computableInPolyTime C scale).comp hs
  have hh := binary_min_unary' (sourceCapProgram_length_computableInPolyTime C scale)
    (binary_pow' (const 2) he)
  have hd := unary_add' hm (const 2)
  have hprod := unary_mul' hd hh
  have hdegree := unary_add' (unary_mul' (unary_mul' (const 2067) hd) hh) (unary_add' hm (const 3))
  have hlog := binary_clog_two.comp (unary_to_binary.comp (unary_mul' (const C) hs))
  have hgrid := (unary_pow 3).comp hlog
  have hquery := unary_add' (unary_add' (unary_add' (unary_add' hd (const 2)) (const 6)) hprod) (const 1)
  unfold frontierHSControl
  simpa only [gapPCSQueryCount, Function.comp_def] using
    hdegree.prod (hgrid.prod hquery)

/-- The order ruler starts at one and applies the cap only on a doubling step. -/
def frontierHSInnerOrder (C scale : ℕ) (source : List Bool) : ℕ :=
  let e := frontierSourceE C scale (frontierTotalSourceSize source)
  if e = 0 then 1 else min (sourceCapProgram C scale source).length (2 ^ e)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSInnerOrder_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (frontierHSInnerOrder C scale) encBits encUnary := by
  have he := (frontierSourceE_computableInPolyTime C scale).comp frontierTotalSourceSize_computableInPolyTime
  have hc := sourceCapProgram_length_computableInPolyTime C scale
  exact (ComputableInPolyTime.ite' (unary_eq' he (const 0)) (const 1)
    (binary_min_unary' hc (binary_pow' (const 2) he))).of_enc_eq fun _ => by
      simp [frontierHSInnerOrder, Function.comp_def]

def frontierHSGridSize (C : ℕ) (source : List Bool) : ℕ :=
  (Nat.clog 2 (C * frontierTotalSourceSize source)) ^ 3

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSGridSize_computableInPolyTime (C : ℕ) :
    ComputableInPolyTime (frontierHSGridSize C) encBits encUnary :=
  (unary_pow 3).comp (binary_clog_two.comp (unary_to_binary.comp
    (unary_mul' (const C) frontierTotalSourceSize_computableInPolyTime)))

def frontierHSExactDegree (C scale : ℕ) (source : List Bool) : ℕ :=
  let m := frontierSourceMM C scale (frontierTotalSourceSize source)
  2067 * (m + 2) * frontierHSInnerOrder C scale source + (m + 3)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSExactDegree_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (frontierHSExactDegree C scale) encBits encUnary := by
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp frontierTotalSourceSize_computableInPolyTime
  exact unary_add' (unary_mul' (unary_mul' (const 2067) (unary_add' hm (const 2)))
    (frontierHSInnerOrder_computableInPolyTime C scale)) (unary_add' hm (const 3))

open UniqueGames.DKKMS in
/-- Serialize the exact degree, grid size, and number of queries. -/
def frontierHSControlPacket (C scale : ℕ) (source : List Bool) : List Bool :=
  let m := frontierSourceMM C scale (frontierTotalSourceSize source)
  let q := gapPCSQueryCount (m + 2) (frontierHSInnerOrder C scale source)
  wirePair (List.replicate (frontierHSExactDegree C scale source) false)
    (wirePair (List.replicate (frontierHSGridSize C source) false) (List.replicate q false))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierHSControlPacket_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (frontierHSControlPacket C scale) encBits encBits := by
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp frontierTotalSourceSize_computableInPolyTime
  have hd := unary_add' hm (const 2)
  have hh := frontierHSInnerOrder_computableInPolyTime C scale
  have hq := unary_add' (unary_add' (unary_add' (unary_add' hd (const 2)) (const 6))
    (unary_mul' hd hh)) (const 1)
  have ruler := bitsReplicate false
  have pack := wirePair_computableInPolyTime
  exact (pack.comp ((ruler.comp (frontierHSExactDegree_computableInPolyTime C scale)).prod
    (pack.comp ((ruler.comp (frontierHSGridSize_computableInPolyTime C)).prod (ruler.comp hq))))).of_enc_eq
      fun _ => rfl

end PCP.HarshaSudan
