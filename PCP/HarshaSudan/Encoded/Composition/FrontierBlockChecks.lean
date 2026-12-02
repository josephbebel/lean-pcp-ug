import PCP.HarshaSudan.Encoded.Composition.FrontierCurveValues
import PCP.HarshaSudan.Encoded.Composition.FrontierAnswerSlots

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- Check every block answer against the curve sampled at its designated node. -/
def frontierPrimeBlockCheck (p : ℕ) (a : List Bool) : Bool :=
  (List.range p).all (fun i =>
      let config := wirePairPrefix a
      let qword := wirePairPrefix config
      let d := (wirePairPrefix (wirePairSuffix config)).length
      let Dword := wirePairSuffix (wirePairSuffix config)
      let answers := wirePairSuffix a
      let curve := primeAnswerAt qword.length d Dword.length answers (p + 2)
      let values := frontierPrimeForcedCurveValuesProgram p 5 (wirePair qword (wirePair Dword curve))
      decide (frontierPrimeAnswerFieldValue qword.length
        (primeAnswerAt qword.length d Dword.length answers i) =
          frontierPrimeCoordinateValue qword.length values i))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierPrimeBlockCheck_computableInPolyTime (p : ℕ) :
    ComputableInPolyTime (frontierPrimeBlockCheck p) encBits encBool := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hqword := head.comp head
  have hDword := tail.comp (tail.comp head)
  have hq := length_bits.comp hqword
  have hd := length_bits.comp (head.comp (tail.comp head))
  have hD := length_bits.comp hDword
  have hcurve := primeAnswerAt_computableInPolyTime hq hd hD (const (p + 2)) tail
  have hvalues := (frontierPrimeForcedCurveValuesProgram_computableInPolyTime p 5).comp
    (wirePair_computableInPolyTime.comp (hqword.prod
      (wirePair_computableInPolyTime.comp (hDword.prod hcurve))))
  have arg := fst encBits Turing.MultiTapeTM.encUnary
  have hi := snd encBits Turing.MultiTapeTM.encUnary
  have hblock := primeAnswerAt_computableInPolyTime (hq.comp arg) (hd.comp arg)
    (hD.comp arg) hi (tail.comp arg)
  have hleft := frontierPrimeAnswerFieldValue_computableInPolyTime (hq.comp arg) hblock
  have hright := frontierPrimeCoordinateValue_computableInPolyTime (hq.comp arg) hi (hvalues.comp arg)
  unfold frontierPrimeBlockCheck
  refine allWithInput
    (const (encIn := encBits) (encOut := Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary)
      (List.range p))
    (by simpa only [Function.comp_def] using decide_eq' hleft hright)

end PCP.HarshaSudan
