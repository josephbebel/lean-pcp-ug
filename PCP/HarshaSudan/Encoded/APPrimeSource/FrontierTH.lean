import PCP.HarshaSudan.Encoded.Graph.FrontierTheoremColor
import PCP.HarshaSudan.Encoded.APPrime.FrontierTuple
import PCP.HarshaSudan.Encoded.Graph.FrontierSourceSearch

/-! Theorem colors for Frontier source queries. -/

namespace PCP.HarshaSudan

open BinaryPolynomial

/-- Evaluate the graph packet's theorem color in the outer field and emit a fixed-width word. -/
def frontierGraphTheoremOuterWord (C scale : ℕ)
    (source lower packet outer beta : List Bool) : List Bool :=
  let color := frontierGraphTheoremColorWord C scale source lower packet
  let value := frontierEval outer beta color
  value ++ List.replicate (outer.length - value.length) false

theorem frontierGraphTheoremOuterWord_reflect (C scale : ℕ)
    (source lower packet outer beta : List Bool)
    (hroot : Polynomial.aeval (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus lower) = 0) :
    AdjoinRoot.mk (modulus outer)
        (decode (frontierGraphTheoremOuterWord C scale source lower packet outer beta)) =
      AdjoinRoot.liftAlgHom (modulus lower)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot
        (AdjoinRoot.mk (modulus lower)
          (decode (frontierGraphTheoremColorWord C scale source lower packet))) := by
  rw [frontierGraphTheoremOuterWord, decode_append_false, frontierEval_reflect]
  rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierGraphTheoremOuterWord_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : (List Bool × List Bool × List Bool) × (List Bool × List Bool) =>
      frontierGraphTheoremOuterWord C scale p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encBits
        (Turing.MultiTapeTM.encPair encBits encBits)) (Turing.MultiTapeTM.encPair encBits encBits))
      encBits := by
  let graph := Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)
  let field := Turing.MultiTapeTM.encPair encBits encBits
  have hcolor := (frontierGraphTheoremColorWord_computableInPolyTime C scale).comp (fst graph field)
  exact (frontierEvalPadded_computableInPolyTime.comp
    ((snd graph field).prod hcolor)).of_enc_eq fun _ => rfl

/-- Compute the outer theorem color from an encoded source and its graph query tuple. -/
def frontierSourceTHWord (C scale u : ℕ) (source query : List Bool) : List Bool :=
  let (outer, beta, inner) := frontierSourceGraphGeometry C scale u source
  let packet := frontierSourceGraphSearch C scale source query outer beta inner
  frontierGraphTheoremOuterWord C scale source inner packet outer beta

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceTHWord_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => frontierSourceTHWord C scale u p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encBits) encBits := by
  have hs := fst encBits encBits
  have hq := snd encBits encBits
  have hg := (frontierSourceGraphGeometry_computableInPolyTime C scale u).comp hs
  have ho := hg.fst'
  have hb := hg.snd'.fst'
  have hi := hg.snd'.snd'
  have hp := (frontierSourceGraphSearch_computableInPolyTime C scale).comp
    (hs.prod (hq.prod (ho.prod (hb.prod hi))))
  exact ((frontierGraphTheoremOuterWord_computableInPolyTime C scale).comp
    ((hs.prod (hi.prod hp)).prod (ho.prod hb))).of_enc_eq fun _ => rfl

/-- Compute the outer theorem color of the source grid point with the given rank. -/
def frontierSourceTHWordAtRank (C scale u : ℕ) (source : List Bool) (rank : ℕ) : List Bool :=
  let (outer, beta, inner) := frontierSourceGraphGeometry C scale u source
  let m := frontierSourceMM C scale (frontierTotalSourceSize source)
  let query := frontierEmbeddedGridTuple outer beta inner.length m rank
  frontierSourceTHWord C scale u source query

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceTHWordAtRank_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierSourceTHWordAtRank C scale u p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encBits := by
  have hs := fst encBits encUnary
  have hr := snd encBits encUnary
  have hg := (frontierSourceGraphGeometry_computableInPolyTime C scale u).comp hs
  have ho := hg.fst'
  have hb := hg.snd'.fst'
  have hi := hg.snd'.snd'
  have hm := (frontierSourceMM_computableInPolyTime C scale).comp
    (frontierTotalSourceSize_computableInPolyTime.comp hs)
  have hq := frontierEmbeddedGridTuple_computableInPolyTime.comp
    ((ho.prod hb).prod ((length_bits.comp hi).prod (hm.prod hr)))
  exact ((frontierSourceTHWord_computableInPolyTime C scale u).comp
    (hs.prod hq)).of_enc_eq fun _ => rfl

end PCP.HarshaSudan
