import PCP.HarshaSudan.Encoded.PrimeField.FrontierPolynomial

/-! Decode and evaluate the three answer variants used by Frontier compression. -/

namespace PCP.HarshaSudan

def frontierPrimePlaneValid (q d : ℕ) (bits : List Bool) : Bool :=
  (List.range (d + 1)).all (fun i => (List.range (d + 1)).all (fun j =>
    !(decide (d < i + j) && !decide (frontierPrimeCoordinateValue q bits (i * (d + 1) + j) = 0))))

/-- The field component of the decoded answer, as a natural number below `q`
(`frontierPrimeAnswerFieldValue_zmod`). -/
def frontierPrimeAnswerFieldValue (q : ℕ) (bits : List Bool) : ℕ :=
  if bits[0]?.getD false then 0 else if bits[1]?.getD false then 0
  else frontierPrimeCoordinateValue q (bits.drop 2) 0

/-- The value at `x` of the curve polynomial of the decoded answer, zero for answers of another
kind (`frontierPrimeAnswerCurveValue_zmod`). -/
def frontierPrimeAnswerCurveValue (q D : ℕ) (bits : List Bool) (x : ℕ) : ℕ :=
  if bits[0]?.getD false then 0 else if bits[1]?.getD false then
    frontierPrimePolynomialValue q (D+1) (bits.drop 2) 0 x else 0

/-- The value at `(x, y)` of the plane polynomial of the decoded answer, zero for answers of
another kind or above the degree bound (`frontierPrimeAnswerPlaneValue_zmod`). -/
def frontierPrimeAnswerPlaneValue (q d : ℕ) (bits : List Bool) (x y : ℕ) : ℕ :=
  if bits[0]?.getD false=true ∧ frontierPrimePlaneValid q d (bits.drop 2)=true then
    frontierPrimeBivariateValue q (d+1) (bits.drop 2) x y else 0

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimeAnswerFieldValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => frontierPrimeAnswerFieldValue (q a) (bits a)) enc encNat := by
  have hvalue := frontierPrimeCoordinateValue_computableInPolyTime hq (const 0)
    (bitsDropWithInput hb (const 2))
  have h := ComputableInPolyTime.ite' (bitsGetDWithInput hb (const 0) false) (const 0)
    (ComputableInPolyTime.ite' (bitsGetDWithInput hb (const 1) false) (const 0) hvalue)
  apply h.of_enc_eq
  intro a
  simp [frontierPrimeAnswerFieldValue, List.getD_eq_getElem?_getD]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimeAnswerCurveValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q D x : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hD : ComputableInPolyTime D enc Turing.MultiTapeTM.encUnary)
    (hx : ComputableInPolyTime x enc encNat)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => frontierPrimeAnswerCurveValue (q a) (D a) (bits a) (x a))
      enc encNat := by
  have hvalue := frontierPrimePolynomialValue_computableInPolyTime hq (unary_add' hD (const 1))
    (const 0) hx (bitsDropWithInput hb (const 2))
  have h := ComputableInPolyTime.ite' (bitsGetDWithInput hb (const 0) false) (const 0)
    (ComputableInPolyTime.ite' (bitsGetDWithInput hb (const 1) false) hvalue (const 0))
  apply h.of_enc_eq
  intro a
  simp [frontierPrimeAnswerCurveValue, List.getD_eq_getElem?_getD]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimePlaneValid_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q d : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hd : ComputableInPolyTime d enc Turing.MultiTapeTM.encUnary)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => frontierPrimePlaneValid (q a) (d a) (bits a)) enc encBool := by
  let row := Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary
  have ha := fst row Turing.MultiTapeTM.encUnary
  have hi := ha.snd'
  have hj := snd row Turing.MultiTapeTM.encUnary
  have hn := unary_add' hd (const 1)
  have hcoeff := frontierPrimeCoordinateValue_computableInPolyTime (hq.comp ha.fst')
    (unary_add' (unary_mul' hi (hn.comp ha.fst')) hj) (hb.comp ha.fst')
  have hentry := bool_not.comp (bool_and'
    (unary_lt' (hd.comp ha.fst') (unary_add' hi hj))
    (bool_not.comp (decide_eq' hcoeff (const 0))))
  have hrow := allWithInput (unary_range' (hn.comp (fst enc Turing.MultiTapeTM.encUnary)))
    (test := fun p j => !(decide (d p.1 < p.2 + j) && !decide
      (frontierPrimeCoordinateValue (q p.1) (bits p.1) (p.2 * (d p.1 + 1) + j) = 0))) (by
        simpa only [row, Function.comp_def] using hentry)
  have hall := allWithInput (unary_range' hn)
    (test := fun a i => (List.range (d a + 1)).all (fun j =>
      !(decide (d a < i + j) && !decide
        (frontierPrimeCoordinateValue (q a) (bits a) (i * (d a + 1) + j) = 0)))) (by
          simpa only [Function.comp_def] using hrow)
  simpa only [frontierPrimePlaneValid] using hall

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrimeAnswerPlaneValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q d x y : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hd : ComputableInPolyTime d enc Turing.MultiTapeTM.encUnary)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => frontierPrimeAnswerPlaneValue (q a) (d a) (bits a) (x a) (y a))
      enc encNat := by
  have hc := bitsDropWithInput hb (const 2)
  have hvalid := frontierPrimePlaneValid_computableInPolyTime hq hd hc
  have hvalue := frontierPrimeBivariateValue_computableInPolyTime hq (unary_add' hd (const 1)) hx hy hc
  have h := ComputableInPolyTime.ite'
    (bool_and' (bitsGetDWithInput hb (const 0) false) hvalid) hvalue (const 0)
  apply h.of_enc_eq
  intro a
  simp [frontierPrimeAnswerPlaneValue, List.getD_eq_getElem?_getD]

end PCP.HarshaSudan
