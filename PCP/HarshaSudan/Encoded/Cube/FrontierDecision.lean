import PCP.HarshaSudan.Encoded.PrimeField.FrontierPolynomial
import UniqueGames.DKKMS.WirePairReader

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

def frontierPrimeCubeDecisionFactorValue (j : Fin 3) (context answers : List Bool) : ℕ :=
  let q := (wirePairPrefix context).length
  let chi := frontierPrimeCoordinateValue q (wirePairPrefix (wirePairSuffix context)) j.val
  let pol := frontierPrimeCoordinateValue q (wirePairSuffix (wirePairSuffix context)) j.val
  primeRingValue .mul q chi (primeRingValue .sub q pol (frontierPrimeCoordinateValue q answers j.val))

def frontierPrimeCubeDecision (bits : List Bool) : Bool :=
  let context := wirePairPrefix bits
  let answers := wirePairSuffix bits
  let q := (wirePairPrefix context).length
  let prod := (frontierPrimeCubeDecisionFactorValue 0 context answers * frontierPrimeCubeDecisionFactorValue 1 context answers *
    frontierPrimeCubeDecisionFactorValue 2 context answers)%(max 2 q)
  decide (frontierPrimeCoordinateValue q answers 3=0 ∧ frontierPrimeCoordinateValue q answers 4=prod)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierPrimeCubeDecision_computableInPolyTime :
    ComputableInPolyTime frontierPrimeCubeDecision encBits encBool := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hq := length_bits.comp (head.comp head)
  have hqBin := unary_to_binary.comp hq
  have hvalues := tail.comp head
  have hfield (i : ℕ) := frontierPrimeCoordinateValue_computableInPolyTime hq (const i) tail
  have hfactor (j : Fin 3) :
      ComputableInPolyTime (fun a => frontierPrimeCubeDecisionFactorValue j (wirePairPrefix a) (wirePairSuffix a))
        encBits encNat := by
    have hchi := frontierPrimeCoordinateValue_computableInPolyTime hq (const j.val) (head.comp hvalues)
    have hpol := frontierPrimeCoordinateValue_computableInPolyTime hq (const j.val) (tail.comp hvalues)
    have h := primeRingValue_computableInPolyTime .mul hqBin hchi
      (primeRingValue_computableInPolyTime .sub hqBin hpol (hfield j.val))
    simpa only [frontierPrimeCubeDecisionFactorValue, Function.comp_def] using h
  have hprod := binary_mod' (binary_mul' (binary_mul' (hfactor 0) (hfactor 1)) (hfactor 2))
    (binary_max' (const 2) hqBin)
  exact (bool_and' (decide_eq' (hfield 3) (const 0)) (decide_eq' (hfield 4) hprod)).of_enc_eq
    fun _ => by simp [frontierPrimeCubeDecision, Function.comp_def]

end PCP.HarshaSudan
