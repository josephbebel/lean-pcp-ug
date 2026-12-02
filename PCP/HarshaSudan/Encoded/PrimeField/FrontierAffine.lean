import PCP.HarshaSudan.Encoded.PrimeField.FrontierPolynomial
import UniqueGames.DKKMS.WirePairReader

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

def frontierPlanePointValue (q : ℕ) (plane coords : List Bool) (i : ℕ) : ℕ :=
  (frontierPrimeCoordinateValue q (wirePairPrefix plane) i +
    frontierPrimeCoordinateValue q coords 0 * frontierPrimeCoordinateValue q (wirePairPrefix (wirePairSuffix plane)) i +
    frontierPrimeCoordinateValue q coords 1 * frontierPrimeCoordinateValue q (wirePairSuffix (wirePairSuffix plane)) i)%(max 2 q)

/-- Encode the affine plane point at the two supplied coordinates. -/
def frontierPlanePoint (q m plane coords : List Bool) : List Bool :=
  (List.range m.length).flatMap fun i =>
    frontierPrimeEncodeValue q.length (frontierPlanePointValue q.length plane coords i)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierPlanePoint_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q m : α → List Bool} {plane coords : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits) (hm : ComputableInPolyTime m enc encBits)
    (hp : ComputableInPolyTime plane enc encBits) (hc : ComputableInPolyTime coords enc encBits) :
    ComputableInPolyTime (fun x => frontierPlanePoint
      (q x) (m x) (plane x) (coords x)) enc encBits := by
  have hx := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hQ := (length_bits.comp hq).comp hx
  have hp' := hp.comp hx
  have hc' := hc.comp hx
  have htail := wirePairSuffix_computableInPolyTime.comp hp'
  have ha := frontierPrimeCoordinateValue_computableInPolyTime hQ hi
    (wirePairPrefix_computableInPolyTime.comp hp')
  have hb := frontierPrimeCoordinateValue_computableInPolyTime hQ hi
    (wirePairPrefix_computableInPolyTime.comp htail)
  have hd := frontierPrimeCoordinateValue_computableInPolyTime hQ hi
    (wirePairSuffix_computableInPolyTime.comp htail)
  have ht₀ := frontierPrimeCoordinateValue_computableInPolyTime hQ (const 0) hc'
  have ht₁ := frontierPrimeCoordinateValue_computableInPolyTime hQ (const 1) hc'
  have hval := binary_mod' (binary_add' (binary_add' ha (binary_mul' ht₀ hb))
    (binary_mul' ht₁ hd)) (unary_to_binary.comp (unary_max' (const 2) hQ))
  have hencode : ComputableInPolyTime (fun x : α × ℕ =>
      frontierPrimeEncodeValue (q x.1).length (frontierPlanePointValue (q x.1).length (plane x.1) (coords x.1) x.2))
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encBits := by
    simpa only [frontierPlanePointValue, Function.comp_def] using
      frontierPrimeEncodeValue_computableInPolyTime hQ hval
  have h := flatMapToBitsWithInput (f := fun x i =>
    frontierPrimeEncodeValue (q x).length (frontierPlanePointValue (q x).length (plane x) (coords x) i))
    (unary_range' (length_bits.comp hm)) hencode
  simpa only [frontierPlanePoint, Function.comp_def] using h

def frontierBlockProjectionValue (q m tag : ℕ) (point : List Bool) (i : ℕ) : ℕ :=
  if i = 0 then tag else if i + 1 = m then 0 else frontierPrimeCoordinateValue q point i

/-- Set the prover tag and clear the final coordinate of the anchor. -/
def frontierBlockProjection (tag : ℕ) (q m point : List Bool) : List Bool :=
  (List.range m.length).flatMap fun i =>
    frontierPrimeEncodeValue q.length (frontierBlockProjectionValue q.length m.length tag point i)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierBlockProjection_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (tag : ℕ) {q m point : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits) (hm : ComputableInPolyTime m enc encBits)
    (hp : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun x => frontierBlockProjection tag
      (q x) (m x) (point x)) enc encBits := by
  have hx := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hQ := length_bits.comp (hq.comp hx)
  have hM := length_bits.comp (hm.comp hx)
  have hval := ComputableInPolyTime.ite' (decide_eq' hi (const 0)) (const tag)
    (ComputableInPolyTime.ite' (decide_eq' (unary_add' hi (const 1)) hM) (const 0)
      (frontierPrimeCoordinateValue_computableInPolyTime hQ hi (hp.comp hx)))
  have hencode : ComputableInPolyTime (fun x : α × ℕ =>
      frontierPrimeEncodeValue (q x.1).length (frontierBlockProjectionValue (q x.1).length
        (m x.1).length tag (point x.1) x.2))
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encBits := by
    simpa only [frontierBlockProjectionValue, decide_eq_true_eq, Function.comp_def] using
      frontierPrimeEncodeValue_computableInPolyTime hQ hval
  have h := flatMapToBitsWithInput (f := fun x i => frontierPrimeEncodeValue (q x).length
    (frontierBlockProjectionValue (q x).length (m x).length tag (point x) i))
    (unary_range' (length_bits.comp hm)) hencode
  simpa only [frontierBlockProjection, Function.comp_def] using h

end PCP.HarshaSudan
