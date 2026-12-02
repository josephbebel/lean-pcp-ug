import PCP.HarshaSudan.Encoded.PrimeField.FrontierSampler
import PCP.HarshaSudan.Encoded.PrimeField.FrontierAffine
import PCP.HarshaSudan.Encoded.Cube.FrontierQueries

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- Select a point on the composed verifier's interpolation curve. -/
def frontierComposedGeometry (p t : ℕ) (slot : Fin (5+p+1)) (config kword mvword sample : List Bool) : List Bool :=
  let qword := wirePairPrefix config
  let mword := wirePairPrefix (wirePairSuffix config)
  let cap := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix config)))
  if hs : slot.val < 5 then
    let Nword := List.replicate (4*mvword.length) false
    let inner := wirePairPrefix (wirePairSuffix sample)
    let point := frontierPrimePointSampler t qword Nword cap inner
    frontierCubeQuery ⟨slot.val,hs⟩ qword kword mvword point
  else if slot.val < 5+p then
    let width := mword.length*Nat.clog 2 (max 2 qword.length)
    let anchors := wirePairPrefix (wirePairSuffix (wirePairSuffix sample))
    let point := (anchors.drop ((slot.val-5)*width)).take width
    frontierBlockProjection (slot.val-5) qword mword point
  else
    let plane := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample)))
    let coords := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix sample))))
    frontierPlanePoint qword mword plane coords

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierComposedGeometry_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (p t : ℕ) (slot : Fin (5 + p + 1)) {config k mv sample : α → List Bool}
    (hc : ComputableInPolyTime config enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hv : ComputableInPolyTime mv enc encBits) (hs : ComputableInPolyTime sample enc encBits) :
    ComputableInPolyTime (fun x => frontierComposedGeometry p t slot
      (config x) (k x) (mv x) (sample x)) enc encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hq := head.comp hc
  have hm := head.comp (tail.comp hc)
  simp only [frontierComposedGeometry]
  by_cases h₅ : slot.val < 5
  · simp only [dite_eq_left h₅]
    have hN := (bitsReplicate false).comp (unary_mul' (const 4) (length_bits.comp hv))
    have hcap := tail.comp (tail.comp (tail.comp (tail.comp hc)))
    have hi := head.comp (tail.comp hs)
    have hp := frontierPrimePointSampler_computableInPolyTime t hq hN hcap hi
    simpa only [Function.comp_def] using
      frontierCubeQuery_computableInPolyTime ⟨slot.val, h₅⟩ hq hk hv hp
  · simp only [dite_eq_right h₅]
    by_cases hp : slot.val < 5 + p
    · simp only [ite_eq_left hp]
      have hw := unary_mul' (length_bits.comp hm)
        (binary_clog_two.comp (unary_to_binary.comp (unary_max' (const 2) (length_bits.comp hq))))
      have ha := bitsTakeWithInput
        (bitsDropWithInput (head.comp (tail.comp (tail.comp hs)))
          (unary_mul' (const (slot.val - 5)) hw)) hw
      simpa only [Function.comp_def] using
        frontierBlockProjection_computableInPolyTime (slot.val - 5) hq hm ha
    · simp only [ite_eq_right hp]
      have hrest := tail.comp (tail.comp (tail.comp hs))
      simpa only [Function.comp_def] using
        frontierPlanePoint_computableInPolyTime hq hm (head.comp hrest) (head.comp (tail.comp hrest))

end PCP.HarshaSudan
