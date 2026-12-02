import PCP.HarshaSudan.Encoded.FrontierSourceParameters
import PCP.HarshaSudan.Encoded.FrontierField.RootSearch

/-! The field words and embedding root used by the source graph. -/

namespace PCP.HarshaSudan

open BinaryPolynomial

/-- The moduli and embedding root used to assemble the source-selected verifier. -/
def frontierSourceGraphGeometry (C scale u : ℕ) (source : List Bool) :
    List Bool × List Bool × List Bool :=
  let fields := frontierSourceModuli C scale u source
  (fields.1, frontierRootSearch fields.1 fields.2 (sourceOuterCapProgram C scale u source).length,
    fields.2)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceGraphGeometry_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (frontierSourceGraphGeometry C scale u) encBits
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits)) := by
  have hf := frontierSourceModuli_computableInPolyTime C scale u
  have hc := sourceOuterCapProgram_length_computableInPolyTime C scale u
  have hb := frontierRootSearch_computableInPolyTime.comp (hf.prod hc)
  change ComputableInPolyTime (fun source => frontierSourceGraphGeometry C scale u source) _ _
  simpa only [frontierSourceGraphGeometry, Function.comp_def] using
    hf.fst'.prod (hb.prod hf.snd')

/-- The source-selected embedding word is a root of the selected inner modulus. -/
theorem frontierSourceGraphGeometry_isRoot (C scale u : ℕ) (source : List Bool)
    (he : 0 < frontierSourceE C scale (frontierTotalSourceSize source)) (hu : 0 < u)
    (hc : 2 ^ frontierSourceE C scale (frontierTotalSourceSize source) ≤
      (sourceCapProgram C scale source).length) :
    let geometry := frontierSourceGraphGeometry C scale u source
    Polynomial.aeval (AdjoinRoot.mk (modulus geometry.1) (decode geometry.2.1))
      (modulus geometry.2.2) = 0 := by
  let e := frontierSourceE C scale (frontierTotalSourceSize source)
  have hcap : 2 ^ (u * e) ≤ (sourceOuterCapProgram C scale u source).length := by
    rw [Nat.mul_comm u, pow_mul]
    simpa only [sourceOuterCapProgram, List.length_replicate] using Nat.pow_le_pow_left hc u
  have hi := frontierPrimitiveModulusSearch_irreducible e _ he hc
  have ho := frontierPrimitiveModulusSearch_irreducible (u * e) _ (Nat.mul_pos hu he) hcap
  apply frontierRootSearch_isRoot _ _ _ hi ho
  · simp only [frontierSourceModuli, frontierPrimitiveModulusSearch_length]
    exact dvd_mul_left _ _
  · simpa only [frontierSourceModuli, frontierPrimitiveModulusSearch_length] using hcap

end PCP.HarshaSudan
