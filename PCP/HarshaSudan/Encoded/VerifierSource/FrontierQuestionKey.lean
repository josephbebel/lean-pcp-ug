import PCP.HarshaSudan.Encoded.VerifierSource.FrontierVarietyKey
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import UniqueGames.DKKMS.WirePairReader

namespace PCP.HarshaSudan.BinaryPolynomial

/-- The point sent to the first prover, or the fixed zero point when the tape is on-grid. -/
def frontierHSPointQuestion (C scale u : ℕ) (source tape : List Bool) : List Bool :=
  let lower := (frontierSourceModuli C scale u source).1
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  let size := (frontierHSControl C scale source).2.1
  if frontierOffGrid lower.length m size scale tape then
    frontierPlanePointVector lower tape m
  else List.replicate (lower.length * m) false

attribute [local irreducible] frontierSourceModuli frontierHSControl frontierPlanePointVector

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSPointQuestion_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierHSPointQuestion C scale u x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hl := ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).fst'
  have hw := length_bits.comp hl
  have hm := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 3)
  have hg := ((frontierHSControl_computableInPolyTime C scale).comp hs).snd'.fst'
  have hoff := frontierOffGrid_computableInPolyTime.comp
    (ht.prod (hw.prod (hm.prod (hg.prod (const scale)))))
  have hp := frontierPlanePointVector_computableInPolyTime.comp (hl.prod (ht.prod hm))
  have hz := (bitsReplicate false).comp (unary_mul' hw hm)
  simpa only [frontierHSPointQuestion, Function.comp_def] using
    ComputableInPolyTime.ite hoff hp hz

/-- The second prover's plane, with a distinct tag for the on-grid point fallback. -/
def frontierHSPlaneQuestion (C scale u : ℕ) (source tape : List Bool) : List Bool :=
  let width := (frontierSourceModuli C scale u source).1.length
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  let size := (frontierHSControl C scale source).2.1
  if frontierOffGrid width m size scale tape then
    true :: tape.take (3 * m * width)
  else false :: List.replicate (width * m) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSPlaneQuestion_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierHSPlaneQuestion C scale u x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hw := length_bits.comp ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).fst'
  have hm := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 3)
  have hg := ((frontierHSControl_computableInPolyTime C scale).comp hs).snd'.fst'
  have hoff := frontierOffGrid_computableInPolyTime.comp
    (ht.prod (hw.prod (hm.prod (hg.prod (const scale)))))
  have hp := bitsCons (const true) (bitsTakeWithInput ht (unary_mul' (unary_mul' (const 3) hm) hw))
  have hz := bitsCons (const false) ((bitsReplicate false).comp (unary_mul' hw hm))
  simpa only [frontierHSPlaneQuestion, Function.comp_def] using
    ComputableInPolyTime.ite hoff hp hz

/-- The third prover's tagged variety question, with the matrix followed by its correction. -/
def frontierHSVarietyQuestion (C scale u : ℕ) (source tape : List Bool) : List Bool :=
  let width := (frontierSourceModuli C scale u source).1.length
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  let size := (frontierHSControl C scale source).2.1
  if frontierOffGrid width m size scale tape then
    let key := frontierHSVarietyKey C scale u source tape
    true :: (key.1 ++ key.2)
  else false :: List.replicate (width * m) false

attribute [local irreducible] frontierHSVarietyKey

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSVarietyQuestion_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierHSVarietyQuestion C scale u x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hw := length_bits.comp ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).fst'
  have hm := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 3)
  have hg := ((frontierHSControl_computableInPolyTime C scale).comp hs).snd'.fst'
  have hoff := frontierOffGrid_computableInPolyTime.comp
    (ht.prod (hw.prod (hm.prod (hg.prod (const scale)))))
  have hk := frontierHSVarietyKey_computableInPolyTime C scale u
  have hv := bitsCons (const true) (bitsAppend hk.fst' hk.snd')
  have hz := bitsCons (const false) ((bitsReplicate false).comp (unary_mul' hw hm))
  simpa only [frontierHSVarietyQuestion, Function.comp_def] using
    ComputableInPolyTime.ite hoff hv hz

/-- Encode the Frontier point, plane, or variety question as a tagged key. -/
def frontierHSOuterQuestionKey (C scale u : ℕ) (slot : Fin 3) (source tape : List Bool) : List Bool :=
  let pack := UniqueGames.DKKMS.wirePair
  if slot = 0 then pack [] (frontierHSPointQuestion C scale u source tape)
  else if slot = 1 then
    let q := frontierHSPlaneQuestion C scale u source tape
    pack (if q.headD false then [false] else []) (q.drop 1)
  else
    let width := (frontierSourceModuli C scale u source).1.length
    let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
    let size := (frontierHSControl C scale source).2.1
    if frontierOffGrid width m size scale tape then
      let key := frontierHSVarietyKey C scale u source tape
      pack [true] (pack key.1 key.2)
    else pack [] (List.replicate (width * m) false)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierHSOuterQuestionKey_computableInPolyTime (C scale u : ℕ) (slot : Fin 3) :
    ComputableInPolyTime (fun x : List Bool × List Bool =>
      frontierHSOuterQuestionKey C scale u slot x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  let input := Turing.MultiTapeTM.encPair encBits encBits
  have pack {f g : List Bool × List Bool → List Bool}
      (hf : ComputableInPolyTime f input encBits) (hg : ComputableInPolyTime g input encBits) :=
    UniqueGames.DKKMS.wirePair_computableInPolyTime.comp (hf.prod hg)
  by_cases h0 : slot = 0
  · simpa only [frontierHSOuterQuestionKey, ite_eq_left h0, Function.comp_def] using
      pack (const []) (frontierHSPointQuestion_computableInPolyTime C scale u)
  by_cases h1 : slot = 1
  · have hp := frontierHSPlaneQuestion_computableInPolyTime C scale u
    have htag := ComputableInPolyTime.ite' ((bitsGetD false).comp (hp.prod (const 0)))
      (const (encOut := encBits) [false]) (const [])
    simpa only [frontierHSOuterQuestionKey, ite_eq_right h0, ite_eq_left h1, Function.comp_def,
      List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, List.headD_eq_head?_getD] using
      pack htag (bitsDropWithInput hp (const 1))
  have hs := fst encBits encBits
  have ht := snd encBits encBits
  have hw := length_bits.comp ((frontierSourceModuli_computableInPolyTime C scale u).comp hs).fst'
  have hm := unary_add' ((frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)) (const 3)
  have hg := ((frontierHSControl_computableInPolyTime C scale).comp hs).snd'.fst'
  have hoff := frontierOffGrid_computableInPolyTime.comp
    (ht.prod (hw.prod (hm.prod (hg.prod (const scale)))))
  have hk := frontierHSVarietyKey_computableInPolyTime C scale u
  have hz := (bitsReplicate false).comp (unary_mul' hw hm)
  simpa only [frontierHSOuterQuestionKey, ite_eq_right h0, ite_eq_right h1, Function.comp_def] using
    ComputableInPolyTime.ite' hoff (pack (const [true]) (pack hk.fst' hk.snd')) (pack (const []) hz)

end PCP.HarshaSudan.BinaryPolynomial
