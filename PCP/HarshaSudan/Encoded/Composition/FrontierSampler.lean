import PCP.HarshaSudan.Encoded.PrimeField.FrontierSampler
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Foundations.Data.Nat.Bits

namespace PCP.HarshaSudan

/-- The number of composed samples, `2^r · 2^r₂ · (q^m)^(p+3) · q² · (q - (a₂+p))`, computed with
every power truncated at `cap` and the result clamped to `[1, cap]`. It equals
`primeComposedSampleCount` when that count is at most `cap` (`primeComposedCountValue_eq`). -/
def primeComposedCountValue (p a₂ q m r r₂ cap : ℕ) : ℕ :=
  let Q := max 2 q
  let qm := min (Q^m) cap
  max 1 (min (min (2^r) cap * min (2^r₂) cap * qm^(p+3) * Q^2 * max 1 (Q-(a₂+p))) cap)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeComposedCountValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (p a₂ : ℕ) {q m r r₂ cap : α → ℕ}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hr : ComputableInPolyTime r enc Turing.MultiTapeTM.encUnary)
    (hr₂ : ComputableInPolyTime r₂ enc Turing.MultiTapeTM.encUnary)
    (hc : ComputableInPolyTime cap enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun x => primeComposedCountValue p a₂ (q x) (m x) (r x) (r₂ x) (cap x))
      enc Turing.MultiTapeTM.encUnary := by
  have hQ := unary_max' (const 2) hq
  have hqm := binary_min_unary' hc (binary_pow' (unary_to_binary.comp hQ) hm)
  have houter := binary_min_unary' hc (binary_pow' (const 2) hr)
  have hinner := binary_min_unary' hc (binary_pow' (const 2) hr₂)
  have hnf := unary_max' (const 1) (unary_sub' hQ (const (a₂ + p)))
  simpa only [primeComposedCountValue, Function.comp_def, min_comm] using unary_max' (const 1)
    (unary_min' (unary_mul' (unary_mul' (unary_mul'
      (unary_mul' houter hinner) ((unary_pow (p + 3)).comp hqm))
        ((unary_pow 2).comp hQ)) hnf) hc)

/-- The sample rank read from a tape: the tape's little-endian value, truncated at
`2^t · 2^⌈log₂ n⌉`, modulo the capped sample count `n = primeComposedCountValue …`. -/
def primeComposedRankValue (p a₂ t q m r r₂ cap : ℕ) (tape : List Bool) : ℕ :=
  let n := primeComposedCountValue p a₂ q m r r₂ cap
  min (tape.foldr Nat.bit 0) (2^t*2^(Nat.clog 2 n))%n

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeComposedRankValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (p a₂ t : ℕ) {q m r r₂ cap : α → ℕ} {tape : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hr : ComputableInPolyTime r enc Turing.MultiTapeTM.encUnary)
    (hr₂ : ComputableInPolyTime r₂ enc Turing.MultiTapeTM.encUnary)
    (hc : ComputableInPolyTime cap enc Turing.MultiTapeTM.encUnary)
    (ht : ComputableInPolyTime tape enc encBits) :
    ComputableInPolyTime
      (fun x => primeComposedRankValue p a₂ t (q x) (m x) (r x) (r₂ x) (cap x) (tape x))
      enc Turing.MultiTapeTM.encUnary := by
  have hn := primeComposedCountValue_computableInPolyTime p a₂ hq hm hr hr₂ hc
  have hnBinary := unary_to_binary.comp hn
  have hcap := binary_mul' (const (2 ^ t))
    (binary_pow' (const 2) (binary_clog_two.comp hnBinary))
  have hrem := binary_mod' (binary_min' (bitsToNat.comp ht) hcap) hnBinary
  have h := binary_to_unary_bounded hrem hn (by
    intro x
    apply (Nat.mod_lt _ _).le
    exact Nat.zero_lt_of_lt (show 0 < 1 by decide) |>.trans_le (le_max_left _ _))
  simpa only [primeComposedRankValue, Function.comp_def,
    Turing.MultiTapeTM.ofBits] using h

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeComposedRandomnessWidth_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (p a₂ t : ℕ) {q m r r₂ cap : α → ℕ}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hr : ComputableInPolyTime r enc Turing.MultiTapeTM.encUnary)
    (hr₂ : ComputableInPolyTime r₂ enc Turing.MultiTapeTM.encUnary)
    (hc : ComputableInPolyTime cap enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime
      (fun x => Nat.clog 2 (primeComposedCountValue p a₂ (q x) (m x) (r x) (r₂ x) (cap x)) + t)
      enc Turing.MultiTapeTM.encUnary := by
  have hcount := primeComposedCountValue_computableInPolyTime p a₂ hq hm hr hr₂ hc
  exact unary_add' (binary_clog_two.comp (unary_to_binary.comp hcount)) (const t)

open UniqueGames.DKKMS

/-- Compute the tape length from the encoded sampler configuration. -/
def frontierComposedRandomnessWidth (p a₂ t : ℕ) (config : List Bool) : ℕ :=
  let dimensions := wirePairSuffix config
  let outer := wirePairSuffix dimensions
  let inner := wirePairSuffix outer
  let count := primeComposedCountValue p a₂ (wirePairPrefix config).length
    (wirePairPrefix dimensions).length (wirePairPrefix outer).length
    (wirePairPrefix inner).length (wirePairSuffix inner).length
  Nat.clog 2 count + t

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedRandomnessWidth_computableInPolyTime (p a₂ t : ℕ) :
    ComputableInPolyTime (frontierComposedRandomnessWidth p a₂ t) encBits encUnary := by
  have head := length_bits.comp wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have outer := tail.comp tail
  have inner := tail.comp outer
  exact (primeComposedRandomnessWidth_computableInPolyTime p a₂ t head
    (head.comp tail) (head.comp outer) (head.comp inner)
    (length_bits.comp (tail.comp inner))).of_enc_eq fun _ => by
    simp only [frontierComposedRandomnessWidth, Function.comp_def]

/-- The code of the composed sample of rank `rank`, by mixed-radix unpacking with every power
truncated at `cap`. Its six components have the layout of `primeComposedSampleBits`, and the two
agree when `cap` bounds the sample count. -/
def frontierComposedDecode (p a₂ q m r r₂ cap rank : ℕ) : List Bool :=
  let Q := max 2 q
  let qm := min (Q^m) cap
  let nf := max 1 (Q-(a₂+p))
  let tailCount := Q^2*nf
  let planeCount := qm*(qm*qm)*tailCount
  let bodyCount := qm^p*planeCount
  let innerCount := min (2^r₂) cap*bodyCount
  let bodyRank := rank%innerCount%bodyCount
  let anchorRank := bodyRank/planeCount
  let planeRank := bodyRank%planeCount/tailCount
  let tailRank := bodyRank%planeCount%tailCount
  let nfRank := tailRank%nf
  wirePair (Cslib.BitString.lowBits r (rank/innerCount))
    (wirePair (Cslib.BitString.lowBits r₂ (rank%innerCount/bodyCount))
      (wirePair ((List.range p).flatMap fun j =>
          frontierPrimeRankVectorBits q m (primeQuotientValue qm anchorRank j%qm))
        (wirePair (wirePair (frontierPrimeRankVectorBits q m (planeRank/(qm*qm)))
            (wirePair (frontierPrimeRankVectorBits q m (planeRank%(qm*qm)/qm))
              (frontierPrimeRankVectorBits q m (planeRank%(qm*qm)%qm))))
          (wirePair (frontierPrimeRankVectorBits q 2 (tailRank/nf))
            (frontierPrimeEncodeValue q (if nfRank = 0 then 0 else nfRank+(a₂+p)))))))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierComposedDecode_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (p a₂ : ℕ) {q m r r₂ cap rank : α → ℕ}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hm : ComputableInPolyTime m enc Turing.MultiTapeTM.encUnary)
    (hr : ComputableInPolyTime r enc Turing.MultiTapeTM.encUnary)
    (hr₂ : ComputableInPolyTime r₂ enc Turing.MultiTapeTM.encUnary)
    (hc : ComputableInPolyTime cap enc Turing.MultiTapeTM.encUnary)
    (hrank : ComputableInPolyTime rank enc encNat) :
    ComputableInPolyTime
      (fun x => frontierComposedDecode p a₂ (q x) (m x) (r x) (r₂ x) (cap x) (rank x))
      enc encBits := by
  have hQ := unary_max' (const 2) hq
  have hqm := binary_min_unary' hc (binary_pow' (unary_to_binary.comp hQ) hm)
  have hn := unary_max' (const 1) (unary_sub' hQ (const (a₂ + p)))
  have htail := unary_mul' ((unary_pow 2).comp hQ) hn
  have hqm₂ := unary_mul' hqm hqm
  have hplane := unary_mul' (unary_mul' hqm hqm₂) htail
  have hbody := unary_mul' ((unary_pow p).comp hqm) hplane
  have hinner := unary_mul' (binary_min_unary' hc (binary_pow' (const 2) hr₂)) hbody
  have hrem := binary_mod' hrank (unary_to_binary.comp hinner)
  have hbr := binary_mod' hrem (unary_to_binary.comp hbody)
  have hanchor := binary_div' hbr (unary_to_binary.comp hplane)
  have hpr := binary_mod' hbr (unary_to_binary.comp hplane)
  have hplaneRank := binary_div' hpr (unary_to_binary.comp htail)
  have htailRank := binary_mod' hpr (unary_to_binary.comp htail)
  have hout := frontierLowBits_computableInPolyTime hr (binary_div' hrank (unary_to_binary.comp hinner))
  have hin := frontierLowBits_computableInPolyTime hr₂ (binary_div' hrem (unary_to_binary.comp hbody))
  have hanchors := bitsFlatten (mapConst (List.range p) (fun i _ => by
    exact frontierPrimeRankVectorBits_computableInPolyTime hq hm
      (binary_mod' (binary_div' hanchor (binary_pow' (unary_to_binary.comp hqm) (const i)))
        (unary_to_binary.comp hqm))))
  have hp₀ := frontierPrimeRankVectorBits_computableInPolyTime hq hm
    (binary_div' hplaneRank (unary_to_binary.comp hqm₂))
  have hpr₂ := binary_mod' hplaneRank (unary_to_binary.comp hqm₂)
  have hp₁ := frontierPrimeRankVectorBits_computableInPolyTime hq hm (binary_div' hpr₂ (unary_to_binary.comp hqm))
  have hp₂ := frontierPrimeRankVectorBits_computableInPolyTime hq hm (binary_mod' hpr₂ (unary_to_binary.comp hqm))
  have ht := frontierPrimeRankVectorBits_computableInPolyTime hq (const 2)
    (binary_div' htailRank (unary_to_binary.comp hn))
  have hnf := binary_mod' htailRank (unary_to_binary.comp hn)
  have hlast := frontierPrimeEncodeValue_computableInPolyTime hq
    (ComputableInPolyTime.ite' (decide_eq' hnf (const 0)) (const 0)
      (binary_add' hnf (const (a₂ + p))))
  have pack {f g : α → List Bool}
      (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :=
    UniqueGames.DKKMS.wirePair_computableInPolyTime.comp (hf.prod hg)
  have h := pack hout (pack hin (pack hanchors (pack (pack hp₀ (pack hp₁ hp₂)) (pack ht hlast))))
  simpa only [frontierComposedDecode, primeQuotientValue_eq, Function.comp_def, min_comm,
    List.flatten_eq_flatMap, List.flatMap_map, id_eq,
    decide_eq_true_eq] using h

/-- Decode the sample selected by the tape under the given configuration. -/
def frontierComposedSampler (p a₂ t : ℕ) (config tape : List Bool) : List Bool :=
  let q := (wirePairPrefix config).length
  let m := (wirePairPrefix (wirePairSuffix config)).length
  let r := (wirePairPrefix (wirePairSuffix (wirePairSuffix config))).length
  let r₂ := (wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix config)))).length
  let cap := (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix config)))).length
  let rank := primeComposedRankValue p a₂ t q m r r₂ cap tape
  frontierComposedDecode p a₂ q m r r₂ cap rank


open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierComposedSampler_computableInPolyTime (p a₂ t : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierComposedSampler p a₂ t x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hconfig := fst encBits encBits
  have htape := snd encBits encBits
  have hhead := length_bits.comp wirePairPrefix_computableInPolyTime
  have htail₁ := wirePairSuffix_computableInPolyTime.comp hconfig
  have htail₂ := wirePairSuffix_computableInPolyTime.comp htail₁
  have htail₃ := wirePairSuffix_computableInPolyTime.comp htail₂
  have htail₄ := wirePairSuffix_computableInPolyTime.comp htail₃
  have hq := hhead.comp hconfig
  have hm := hhead.comp htail₁
  have hr := hhead.comp htail₂
  have hr₂ := hhead.comp htail₃
  have hc := length_bits.comp htail₄
  have hrank := primeComposedRankValue_computableInPolyTime p a₂ t hq hm hr hr₂ hc htape
  exact (frontierComposedDecode_computableInPolyTime p a₂ hq hm hr hr₂ hc
    (unary_to_binary.comp hrank)).of_enc_eq fun _ => by
    simp only [frontierComposedSampler, Function.comp_def]

end PCP.HarshaSudan
