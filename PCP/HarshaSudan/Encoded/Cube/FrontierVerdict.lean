import PCP.HarshaSudan.Encoded.Cube.FrontierCoefficients

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- The factor `χ̂ⱼ(x) (ŝⱼ(x) - yⱼ)` of the cube acceptance product, computed in `ZMod q` from the
evaluation packet and the encoded answers. -/
def frontierCubeVerdictFactor (j : Fin 3) (packet answers : List Bool) : ℕ :=
  let q := (wirePairPrefix (wirePairSuffix packet)).length
  let chi := frontierPrimeDecodeValue q (frontierCubeExtension true j packet)
  let pol := frontierPrimeDecodeValue q (frontierCubeExtension false j packet)
  primeRingValue .mul q chi
    (primeRingValue .sub q pol (frontierPrimeCoordinateValue q answers j.val))

attribute [local irreducible] frontierCubeExtension

/-- `[true]` if answer `3` is zero and answer `4` equals the product of the three factors
`frontierCubeVerdictFactor j`, and `[false]` otherwise. The input is `pair packet answers`, with the
three assignment answers in slots `0, 1, 2`. -/
def frontierCubeVerdict (z : List Bool) : List Bool :=
  let packet := wirePairPrefix z
  let answers := wirePairSuffix z
  let q := (wirePairPrefix (wirePairSuffix packet)).length
  let prod := (frontierCubeVerdictFactor 0 packet answers * frontierCubeVerdictFactor 1 packet answers *
    frontierCubeVerdictFactor 2 packet answers)%(max 2 q)
  if frontierPrimeCoordinateValue q answers 3 = 0 ∧ frontierPrimeCoordinateValue q answers 4 = prod
    then [true] else [false]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierCubeVerdict_computableInPolyTime :
    ComputableInPolyTime frontierCubeVerdict encBits encBits := by
  have packet := wirePairPrefix_computableInPolyTime
  have answers := wirePairSuffix_computableInPolyTime
  have hq := length_bits.comp (packet.comp (answers.comp packet))
  have hqBin := unary_to_binary.comp hq
  have hfield (i : ℕ) := frontierPrimeCoordinateValue_computableInPolyTime hq (const i) answers
  have hfactor (j : Fin 3) :
      ComputableInPolyTime (fun a => frontierCubeVerdictFactor j (wirePairPrefix a) (wirePairSuffix a))
        encBits encNat := by
    have hchi := frontierPrimeDecodeValue_computableInPolyTime hq
      ((frontierCubeExtension_computableInPolyTime true j).comp packet)
    have hpol := frontierPrimeDecodeValue_computableInPolyTime hq
      ((frontierCubeExtension_computableInPolyTime false j).comp packet)
    have h := primeRingValue_computableInPolyTime .mul hqBin hchi
      (primeRingValue_computableInPolyTime .sub hqBin hpol (hfield j.val))
    simpa only [frontierCubeVerdictFactor, Function.comp_def] using h
  have hprod := binary_mod' (binary_mul' (binary_mul' (hfactor 0) (hfactor 1)) (hfactor 2))
    (binary_max' (const 2) hqBin)
  have h := ComputableInPolyTime.ite'
    (bool_and' (decide_eq' (hfield 3) (const 0)) (decide_eq' (hfield 4) hprod))
    (const (encOut := encBits) [true]) (const [false])
  exact h.of_enc_eq fun _ => by
    simp [frontierCubeVerdict, Function.comp_def]

end PCP.HarshaSudan
