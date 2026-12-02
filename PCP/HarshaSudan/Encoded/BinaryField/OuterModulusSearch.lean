import PCP.HarshaSudan.Encoded.BinaryField.ModulusSearch
import PCP.HarshaSudan.Encoded.FrontierSourceParameters
import PCP.HarshaSudan.Encoded.BinaryField.ModulusSource
import PCP.HarshaSudan.Encoded.ThreeSATSourceCap

/-!
# Selecting the outer primitive modulus from the source

The outer field of the construction has degree `e * u` over `𝔽₂`, where `e` is the inner degree
computed from the encoded 3SAT source. `encodedOuterPrimitiveModulusSearch` finds the first
primitive modulus of that degree (`encodedPrimitiveModulusSearch`), using the length of
`sourceOuterCapProgram` (the `u`-th power of the length of `sourceCapProgram`) as the bound on
the number of candidates tried. All programs are in `FP`; `encodedOuterPrimitiveModulusInput_covers`
shows the bound covers all `2 ^ (e * u)` candidates, and
`encodedOuterPrimitiveModulusSearch_reflect` identifies the output with
`primitiveModulusSearch (e * u)`.
-/

namespace PCP.HarshaSudan
section

open Polynomial
open UniqueGames.DKKMS (wirePair wirePairPrefix wirePairSuffix
  wirePairPrefix_wirePair wirePairSuffix_wirePair)

/-- The all-`false` word of length `u * e`, where `e` is the length of the inner degree word
`sourceEProgram`. -/
def sourceOuterDegreeProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  List.replicate (u * (sourceEProgram C scale (sourceSizeRuler z)).length) false

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem sourceOuterDegreeProgram_length_computableInPolyTime (C scale u : ℕ) :
    ComputableInPolyTime (fun z => (sourceOuterDegreeProgram C scale u z).length) encBits encUnary := by
  have he := (frontierSourceE_computableInPolyTime C scale).comp frontierTotalSourceSize_computableInPolyTime
  exact (unary_mul' (const u) he).of_enc_eq fun z => by
    simp [sourceOuterDegreeProgram, Function.comp_def, frontierTotalSourceSize_eq_decode,
      frontierSourceE, frontierSourceMM, sourceEProgram_length]

theorem frontierSourceModuli_outer_length (C scale u : ℕ) (source : List Bool) :
    (frontierSourceModuli C scale u source).1.length =
      u * (sourceEProgram C scale (sourceSizeRuler source)).length := by
  simp [frontierSourceModuli, frontierPrimitiveModulusSearch_length, frontierSourceE,
    frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceEProgram_length,
    sourceSizeRuler_length]

theorem frontierSourceModuli_outer_irreducible (C scale u : ℕ) (source : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    Irreducible (BinaryPolynomial.modulus (frontierSourceModuli C scale u source).1) := by
  let degree := u * (sourceEProgram C scale (sourceSizeRuler source)).length
  let cap := (sourceOuterCapProgram C scale u source).length
  have hp : 0 < degree := Nat.mul_pos hu he
  have hcap : 2 ^ degree ≤ cap := by
    rw [show degree = _ from Nat.mul_comm u _, pow_mul]
    simpa [cap, sourceOuterCapProgram] using Nat.pow_le_pow_left hc u
  have heq : frontierSourceE C scale (frontierTotalSourceSize source) =
      (sourceEProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode,
      sourceEProgram_length, sourceSizeRuler_length]
  rw [frontierSourceModuli, heq]
  exact frontierPrimitiveModulusSearch_irreducible degree cap hp hcap

/-- The input `wirePair degree cap` of the outer modulus search. -/
def encodedOuterPrimitiveModulusInput (C scale u : ℕ) (z : List Bool) : List Bool :=
  wirePair (sourceOuterDegreeProgram C scale u z) (sourceOuterCapProgram C scale u z)

/-- The first primitive monic modulus of degree `e * u` found by `encodedPrimitiveModulusSearch`,
as a coefficient word. -/
def encodedOuterPrimitiveModulusSearch (C scale u : ℕ) (z : List Bool) : List Bool :=
  encodedPrimitiveModulusSearch (UniqueGames.DKKMS.wirePair
    (sourceOuterDegreeProgram C scale u z) (sourceOuterCapProgram C scale u z))

theorem frontierSourceModuli_eq_legacy (C scale u : ℕ) (source : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    frontierSourceModuli C scale u source =
      ((encodedOuterPrimitiveModulusSearch C scale u source).take
        (sourceOuterDegreeProgram C scale u source).length,
        (encodedPrimitiveModulusSourceSearch C scale source).take
          (sourceEProgram C scale (sourceSizeRuler source)).length) := by
  let degree := sourceEProgram C scale (sourceSizeRuler source)
  let outer := sourceOuterDegreeProgram C scale u source
  have hd : outer.length = u * degree.length := by simp [outer, degree, sourceOuterDegreeProgram]
  have hf : frontierSourceE C scale (frontierTotalSourceSize source) = degree.length := by
    simp [degree, frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode,
      sourceEProgram_length]
  have takeWord (d c : ℕ) :
      (frontierPrimitiveModulusSearch d c ++ [true]).take d =
        frontierPrimitiveModulusSearch d c := by
    simp [List.take_append, frontierPrimitiveModulusSearch_length]
  change _ =
    ((encodedPrimitiveModulusSearch (UniqueGames.DKKMS.wirePair outer _)).take outer.length,
      (encodedPrimitiveModulusSearch (UniqueGames.DKKMS.wirePair degree _)).take degree.length)
  rw [encodedPrimitiveModulusSearch_wirePair, encodedPrimitiveModulusSearch_wirePair,
    takeWord, takeWord]
  simp [frontierSourceModuli, hf, hd]

theorem sourceOuterDegreeProgram_length (C scale u : ℕ) (z : List Bool) :
    (sourceOuterDegreeProgram C scale u z).length =
      u * (sourceEProgram C scale (sourceSizeRuler z)).length := by
  simp [sourceOuterDegreeProgram]

theorem sourceOuterCapProgram_length (C scale u : ℕ) (z : List Bool) :
    (sourceOuterCapProgram C scale u z).length = (sourceCapProgram C scale z).length ^ u := by
  simp [sourceOuterCapProgram]

/-- With `mm` and `e` given by the source parameter formulas, the outer degree word has length
`e * u`. -/
theorem encodedOuterPrimitiveModulusInput_degree (C scale u : ℕ) (z : List Bool)
    (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) + (mm - 1)) / mm) :
    (wirePairPrefix (encodedOuterPrimitiveModulusInput C scale u z)).length = e * u := by
  have hinner := encodedPrimitiveModulusSourceInput_degree C scale z mm e hmm he
  have hlen : (sourceEProgram C scale (sourceSizeRuler z)).length = e := by
    simpa [encodedPrimitiveModulusSourceInput] using hinner
  simp only [encodedOuterPrimitiveModulusInput, wirePairPrefix_wirePair,
    sourceOuterDegreeProgram_length, hlen, Nat.mul_comm]

/-- If `2 ^ e ≤ 2 ^ (scale + 1) * L ^ scale`, where `L = ⌈log₂ (C · n)⌉` for the 3SAT size `n`,
the outer candidate bound is at least `2 ^ (e * u)`. -/
theorem encodedOuterPrimitiveModulusInput_covers (C scale u e : ℕ) (z : List Bool)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode z))) ^ scale) :
    2 ^ (e * u) ≤ (wirePairSuffix (encodedOuterPrimitiveModulusInput C scale u z)).length := by
  have hinner := sourceCapProgram_covers C scale e z hroute
  have hpow : (2 ^ e) ^ u ≤ (sourceCapProgram C scale z).length ^ u :=
    Nat.pow_le_pow_left hinner u
  have houter : 2 ^ (e * u) ≤ (sourceCapProgram C scale z).length ^ u := by
    rw [pow_mul]
    exact hpow
  simpa [encodedOuterPrimitiveModulusInput, wirePairSuffix_wirePair,
    sourceOuterCapProgram_length] using houter

/-- Under the source parameter equations, with `0 < e` and `0 < u`, the outer search returns the
first primitive modulus of degree `e * u` (`primitiveModulusSearch (e * u)`). -/
theorem encodedOuterPrimitiveModulusSearch_reflect (C scale u : ℕ) (z : List Bool)
    (mm e : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode z)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode z))) ^ scale) :
    encodedOuterPrimitiveModulusSearch C scale u z =
      (primitiveModulusSearch (e * u)).getD [] := by
  have hdegree := encodedOuterPrimitiveModulusInput_degree C scale u z mm e hmm he
  have hcap := encodedOuterPrimitiveModulusInput_covers C scale u e z hroute
  have hdegree' : (sourceOuterDegreeProgram C scale u z).length = e * u := by
    simpa [encodedOuterPrimitiveModulusInput] using hdegree
  have hcap' : 2 ^ (sourceOuterDegreeProgram C scale u z).length ≤
      (sourceOuterCapProgram C scale u z).length := by
    rw [hdegree']
    simpa [encodedOuterPrimitiveModulusInput] using hcap
  have hpos : 0 < (sourceOuterDegreeProgram C scale u z).length := by
    rw [hdegree']
    exact Nat.mul_pos hepos hupos
  change encodedPrimitiveModulusSearch
    (UniqueGames.DKKMS.wirePair
      (sourceOuterDegreeProgram C scale u z) (sourceOuterCapProgram C scale u z)) = _
  rw [encodedPrimitiveModulusSearch_reflect
    (sourceOuterDegreeProgram C scale u z) (sourceOuterCapProgram C scale u z) hpos hcap']
  simp [hdegree']

end
end PCP.HarshaSudan
