import PCP.HarshaSudan.Encoded.PrimeField.FrontierInterpolation

namespace PCP.HarshaSudan

open scoped BigOperators

/-- `∏_{j < k} (x - j)` modulo `max 2 q`: the vanishing polynomial of the grid
`{0, …, k-1} ⊆ ZMod q` evaluated at `x` (`primeVanishingValue_zmod`). -/
def primeVanishingValue (q k x : ℕ) : ℕ :=
  (∏ j ∈ Finset.range k, primeRingValue .sub q x j)%(max 2 q)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeVanishingValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q k x : α → ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hk : ComputableInPolyTime k enc Turing.MultiTapeTM.encUnary)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => primeVanishingValue (q a) (k a) (x a)) enc encNat := by
  have ha := fst enc encUnary
  have hj := unary_to_binary.comp (snd enc encUnary)
  exact primeProduct_computableInPolyTime hq hk
    (primeRingValue_computableInPolyTime .sub (hq.comp ha) (hx.comp ha) hj)

def frontierCubeQueryValue (slot : Fin 5) (q k mv : ℕ) (point : List Bool) (i : ℕ) : ℕ :=
  if slot.val < 3 then
    if i < mv then frontierPrimeCoordinateValue q point (mv*(slot.val+1)+i) else 0
  else if i < 4*mv then frontierPrimeCoordinateValue q point i
  else if i < 4*mv+4*mv then
    if slot.val = 3 then 0 else primeVanishingValue q k (frontierPrimeCoordinateValue q point (i-4*mv))
  else 1

/-- Encode the cube verifier's selected query point. -/
def frontierCubeQuery (slot : Fin 5) (q k mv point : List Bool) : List Bool :=
  (List.range (4 * mv.length + 4 * mv.length + 1)).flatMap fun i =>
    frontierPrimeEncodeValue q.length (frontierCubeQueryValue slot q.length k.length mv.length point i)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCubeQuery_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (slot : Fin 5) {q k mv point : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hm : ComputableInPolyTime mv enc encBits) (hp : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun x => frontierCubeQuery slot
      (q x) (k x) (mv x) (point x)) enc encBits := by
  have hx := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hQ := length_bits.comp (hq.comp hx)
  have hK := length_bits.comp (hk.comp hx)
  have hM := length_bits.comp (hm.comp hx)
  have hpoint := hp.comp hx
  have hfour := unary_mul' (const 4) hM
  have h8 := unary_add' hfour hfour
  have hhead := frontierPrimeCoordinateValue_computableInPolyTime hQ
    (unary_add' (unary_mul' hM (const (slot.val + 1))) hi) hpoint
  have htail := frontierPrimeCoordinateValue_computableInPolyTime hQ (unary_sub' hi hfour) hpoint
  have hv := primeVanishingValue_computableInPolyTime (unary_to_binary.comp hQ) hK htail
  have hassignment := ComputableInPolyTime.ite' (unary_lt' hi hM) hhead (const 0)
  have hcert := ComputableInPolyTime.ite' (unary_lt' hi hfour)
    (frontierPrimeCoordinateValue_computableInPolyTime hQ hi hpoint)
    (ComputableInPolyTime.ite' (unary_lt' hi h8)
      (ComputableInPolyTime.ite' (const (encOut := encBool) (decide (slot.val = 3))) (const 0) hv) (const 1))
  have hval := ComputableInPolyTime.ite'
    (const (encOut := encBool) (decide (slot.val < 3))) hassignment hcert
  have hencode : ComputableInPolyTime (fun x : α × ℕ => frontierPrimeEncodeValue (q x.1).length
      (frontierCubeQueryValue slot (q x.1).length (k x.1).length (mv x.1).length (point x.1) x.2))
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encBits := by
    simpa only [frontierCubeQueryValue, Function.comp_def, decide_eq_true_eq] using
      frontierPrimeEncodeValue_computableInPolyTime hQ hval
  have hdim := unary_mul' (const 4) (length_bits.comp hm)
  have h := flatMapToBitsWithInput (f := fun x i => frontierPrimeEncodeValue (q x).length
    (frontierCubeQueryValue slot (q x).length (k x).length (mv x).length (point x) i))
    (unary_range' (unary_add' (unary_add' hdim hdim) (const 1))) hencode
  simpa only [frontierCubeQuery, Function.comp_def] using h

end PCP.HarshaSudan
