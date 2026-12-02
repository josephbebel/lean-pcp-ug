import PCP.HarshaSudan.Encoded.Graph.FrontierSearch
import PCP.HarshaSudan.Encoded.Graph.FrontierFuel
import PCP.HarshaSudan.Encoded.Graph.FrontierGeometry

/-! Frontier graph search on encoded source formulas. -/

namespace PCP.HarshaSudan

open BinaryPolynomial

/-- Run the source graph scan with the selected coefficient words and embedding root. -/
def frontierSourceGraphSearch (C scale : ℕ)
    (source query outer beta inner : List Bool) : List Bool :=
  let m := frontierSourceMM C scale (frontierTotalSourceSize source)
  let limit := 5 * (m * inner.length)
  frontierGraphScanPacket
    (frontierGraphSearch ((outer, beta), inner, m, query, limit) (graphSourceFuelProgram C source).length)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceGraphSearch_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool × List Bool × List Bool =>
      frontierSourceGraphSearch C scale p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits
        (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)))) encBits := by
  let fields := Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)
  let rest := Turing.MultiTapeTM.encPair encBits fields
  have hs := fst encBits rest
  have hr := snd encBits rest
  have hq := hr.fst'
  have ho := hr.snd'.fst'
  have hb := hr.snd'.snd'.fst'
  have hi := hr.snd'.snd'.snd'
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp (frontierTotalSourceSize_computableInPolyTime.comp hs)
  have hl := unary_mul' (const 5) (unary_mul' hm (length_bits.comp hi))
  have hf := (graphSourceFuelProgram_length_computableInPolyTime C).comp hs
  have hcontrol : ComputableInPolyTime _ (Turing.MultiTapeTM.encPair encBits rest)
      frontierGraphScanControlEncoding :=
    (ho.prod hb).prod (hi.prod (hm.prod (hq.prod hl)))
  exact (frontierGraphSearchPacket_computableInPolyTime.comp (hcontrol.prod hf)).of_enc_eq fun _ => rfl

/-- Assemble a source search using the selected moduli and a Frontier-computed embedding root. -/
def frontierSourceGraphSearchWithModuli (C scale u : ℕ)
    (source query outer inner : List Bool) : List Bool :=
  let beta := frontierRootSearch outer inner (sourceOuterCapProgram C scale u source).length
  frontierSourceGraphSearch C scale source query outer beta inner

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceGraphSearchWithModuli_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool × List Bool =>
      frontierSourceGraphSearchWithModuli C scale u p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits
        (Turing.MultiTapeTM.encPair encBits encBits))) encBits := by
  let rest := Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)
  have hs := fst encBits rest
  have hr := snd encBits rest
  have ho := hr.snd'.fst'
  have hi := hr.snd'.snd'
  have hc := (sourceOuterCapProgram_length_computableInPolyTime C scale u).comp hs
  have hb := frontierRootSearch_computableInPolyTime.comp ((ho.prod hi).prod hc)
  exact ((frontierSourceGraphSearch_computableInPolyTime C scale).comp
    (hs.prod (hr.fst'.prod (ho.prod (hb.prod hi))))).of_enc_eq fun _ => rfl

/-- Run the complete Frontier source search on an encoded formula and a target vector. -/
def frontierSourceGraphSearchProgram (C scale u : ℕ) (source query : List Bool) : List Bool :=
  let fields := frontierSourceModuli C scale u source
  frontierSourceGraphSearchWithModuli C scale u source query fields.1 fields.2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceGraphSearchProgram_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
      frontierSourceGraphSearchProgram C scale u p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hs := fst encBits encBits
  have hf := (frontierSourceModuli_computableInPolyTime C scale u).comp hs
  exact ((frontierSourceGraphSearchWithModuli_computableInPolyTime C scale u).comp
    (hs.prod ((snd encBits encBits).prod hf))).of_enc_eq fun _ => rfl

end PCP.HarshaSudan
