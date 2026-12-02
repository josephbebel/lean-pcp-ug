import PCP.HarshaSudan.Encoded.PrimeField.Polynomial
import PCP.HarshaSudan.Encoded.Composition.FrontierAnswers

/-!
# Binary answers of the composed provers over a prime field

The provers of the composed verifier answer with an element of `ComposedAnswerAlphabet`: a field
element, a bivariate polynomial of total degree `≤ d` (plane answers), or a univariate
polynomial of degree `≤ D` (curve answers). Over `ZMod q` this file fixes a binary encoding: two
tag bits followed by the coefficient vector. `primeComposedAnswerDecode` decodes every word, so
any prover strategy on raw words is a strategy on the answer alphabet: components of the wrong
kind read as zero, and a plane answer whose coefficients exceed the total-degree bound decodes
to the zero polynomial. `primeComposedAnswerEncode` writes an answer in exactly
`composedAnswerBitBudget` bits and is inverted by the decoder
(`primeComposedAnswerDecode_encode`). The functions `primeAnswerFieldValue`,
`primeAnswerCurveValue` and `primeAnswerPlaneValue` evaluate decoded answers in polynomial time.
-/

namespace PCP.HarshaSudan
open AroraSudan
open scoped BigOperators

/-- The number of coefficients of a `(d + 1) × (d + 1)` bivariate coefficient array that lie
above total degree `d` and are nonzero; it vanishes exactly when the array describes a
polynomial of total degree `≤ d` (`primePlaneInvalidValue_zero_iff`). -/
def primePlaneInvalidValue (q d : ℕ) (coeffs : List Bool) : ℕ :=
  ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
    if d < i+j ∧ primeCoordinateValue q coeffs (i*(d+1)+j)≠0 then 1 else 0

theorem primePlaneInvalidValue_zero_iff (q d : ℕ) (coeffs : List Bool) :
    primePlaneInvalidValue q d coeffs=0 ↔
      ∀ i j : Fin (d+1), d < i.val+j.val → primeCoordinateValue q coeffs (i.val*(d+1)+j.val)=0 := by
  simp only [primePlaneInvalidValue,Finset.sum_eq_zero_iff,Finset.mem_range]
  constructor
  · intro h i j hij
    have hh := h i.val i.isLt j.val j.isLt
    by_contra hn
    rw [ite_eq_left ⟨hij,hn⟩] at hh
    exact Nat.one_ne_zero hh
  · intro h i hi j hj
    by_cases hb : d < i+j ∧ primeCoordinateValue q coeffs (i*(d+1)+j)≠0
    · exact False.elim (hb.2 (h ⟨i,hi⟩ ⟨j,hj⟩ hb.1))
    · simp only [hb,↓reduceIte]

theorem primeCoordinateValue_natCast_val {q : ℕ} [Fact q.Prime] (bits : List Bool) (i : ℕ) :
    (primeCoordinateValue q bits i : ZMod q).val=primeCoordinateValue q bits i := by
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact (primeDecodeValue_lt q _).trans_le (by rw [max_eq_right (Fact.out : q.Prime).two_le])

/-- Decoding of a binary word into an answer: tag bit `0` set gives the plane answer with
bivariate coefficients read from `bits.drop 2` (the zero polynomial if the degree bound fails),
else tag bit `1` set gives the curve answer of degree `≤ D`, and otherwise the field element
given by the first coefficient. -/
noncomputable def primeComposedAnswerDecode {q : ℕ} [Fact q.Prime] (d D : ℕ) (bits : List Bool) :
    ComposedAnswerAlphabet (ZMod q) d D :=
  if bits[0]?.getD false then
    Sum.inr (Sum.inl (boundedPoly (ZMod q) 2 d (decodeCoefficientBox
      (fun e : PolynomialCoeffBox 2 d =>
        (primeCoordinateValue q (bits.drop 2) ((e 0).val*(d+1)+(e 1).val) : ZMod q)))))
  else if bits[1]?.getD false then
    Sum.inr (Sum.inr (boundedPoly (ZMod q) 1 D (decodeCoefficientBox
      (fun e : PolynomialCoeffBox 1 D => (primeCoordinateValue q (bits.drop 2) (e 0).val : ZMod q)))))
  else Sum.inl (primeCoordinateValue q (bits.drop 2) 0 : ZMod q)

/-- The field component of the decoded answer, as a natural number below `q`
(`primeAnswerFieldValue_zmod`). -/
def primeAnswerFieldValue (q : ℕ) (bits : List Bool) : ℕ :=
  if bits[0]?.getD false then 0 else if bits[1]?.getD false then 0
  else primeCoordinateValue q (bits.drop 2) 0

/-- The value at `x` of the curve polynomial of the decoded answer, zero for answers of another
kind (`primeAnswerCurveValue_zmod`). -/
def primeAnswerCurveValue (q D : ℕ) (bits : List Bool) (x : ℕ) : ℕ :=
  if bits[0]?.getD false then 0 else if bits[1]?.getD false then
    primePolynomialValue q (D+1) (bits.drop 2) 0 x else 0

/-- The value at `(x, y)` of the plane polynomial of the decoded answer, zero for answers of
another kind or above the degree bound (`primeAnswerPlaneValue_zmod`). -/
def primeAnswerPlaneValue (q d : ℕ) (bits : List Bool) (x y : ℕ) : ℕ :=
  if bits[0]?.getD false=true ∧ primePlaneInvalidValue q d (bits.drop 2)=0 then
    primeBivariateValue q (d+1) (bits.drop 2) x y else 0

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeAnswerFieldValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => primeAnswerFieldValue (q a) (bits a)) enc encNat := by
  exact (frontierPrimeAnswerFieldValue_computableInPolyTime hq hb).of_enc_eq fun _ => by
    simp only [frontierPrimeAnswerFieldValue, primeAnswerFieldValue, frontierPrimeCoordinateValue_eq]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeAnswerCurveValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q D x : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hD : ComputableInPolyTime D enc Turing.MultiTapeTM.encUnary)
    (hx : ComputableInPolyTime x enc encNat)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => primeAnswerCurveValue (q a) (D a) (bits a) (x a))
      enc encNat := by
  exact (frontierPrimeAnswerCurveValue_computableInPolyTime hq hD hx hb).of_enc_eq fun _ => by
    simp only [frontierPrimeAnswerCurveValue, primeAnswerCurveValue, frontierPrimePolynomialValue_eq]

theorem frontierPrimeAnswerCurveValue_eq (q D : ℕ) (bits : List Bool) (x : ℕ) :
    frontierPrimeAnswerCurveValue q D bits x = primeAnswerCurveValue q D bits x := by
  simp only [frontierPrimeAnswerCurveValue, primeAnswerCurveValue, frontierPrimePolynomialValue_eq]

def primePlaneValid (q d : ℕ) (bits : List Bool) : Bool :=
  (List.range (d + 1)).all (fun i => (List.range (d + 1)).all (fun j =>
    !(decide (d < i + j) && !decide (primeCoordinateValue q bits (i * (d + 1) + j) = 0))))

theorem frontierPrimePlaneValid_eq (q d : ℕ) (bits : List Bool) :
    frontierPrimePlaneValid q d bits = primePlaneValid q d bits := by
  simp only [frontierPrimePlaneValid, primePlaneValid, frontierPrimeCoordinateValue_eq]

theorem primePlaneValid_eq_true (q d : ℕ) (bits : List Bool) :
    primePlaneValid q d bits = true ↔ primePlaneInvalidValue q d bits = 0 := by
  rw [primePlaneInvalidValue_zero_iff]
  simp only [primePlaneValid, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_true_eq, Bool.not_eq_false']
  exact ⟨fun h i j => h i i.isLt j j.isLt, fun h i hi j hj => h ⟨i, hi⟩ ⟨j, hj⟩⟩

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primePlaneValid_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q d : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hd : ComputableInPolyTime d enc Turing.MultiTapeTM.encUnary)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => primePlaneValid (q a) (d a) (bits a)) enc encBool := by
  exact (frontierPrimePlaneValid_computableInPolyTime hq hd hb).of_enc_eq fun _ => by
    simp only [frontierPrimePlaneValid, primePlaneValid, frontierPrimeCoordinateValue_eq]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeAnswerPlaneValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q d x y : α → ℕ} {bits : α → List Bool}
    (hq : ComputableInPolyTime q enc Turing.MultiTapeTM.encUnary)
    (hd : ComputableInPolyTime d enc Turing.MultiTapeTM.encUnary)
    (hx : ComputableInPolyTime x enc encNat) (hy : ComputableInPolyTime y enc encNat)
    (hb : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => primeAnswerPlaneValue (q a) (d a) (bits a) (x a) (y a))
      enc encNat := by
  exact (frontierPrimeAnswerPlaneValue_computableInPolyTime hq hd hx hy hb).of_enc_eq fun _ => by
    simp only [frontierPrimeAnswerPlaneValue, primeAnswerPlaneValue, frontierPrimeBivariateValue_eq,
      frontierPrimePlaneValid_eq, primePlaneValid_eq_true]

theorem primeAnswerFieldValue_zmod {q : ℕ} [Fact q.Prime] (d D : ℕ) (bits : List Bool) :
    primeAnswerFieldValue q bits = (ComposedAnswerAlphabet.field (primeComposedAnswerDecode (q := q) d D bits)).val := by
  simp only [primeAnswerFieldValue,primeComposedAnswerDecode]
  split_ifs <;> simp only [ComposedAnswerAlphabet.field,ZMod.val_zero,primeCoordinateValue_natCast_val]

theorem primeAnswerCurveValue_zmod {q : ℕ} [Fact q.Prime] (d D : ℕ) (bits : List Bool) (x : ZMod q) :
    primeAnswerCurveValue q D bits x.val =
      (MvPolynomial.eval (fun _ : Fin 1 => x)
        (ComposedAnswerAlphabet.curvePoly (primeComposedAnswerDecode (q := q) d D bits))).val := by
  simp only [primeAnswerCurveValue,primeComposedAnswerDecode]
  split_ifs
  · simp only [ComposedAnswerAlphabet.curvePoly,map_zero,ZMod.val_zero]
  · rw [ComposedAnswerAlphabet.curvePoly,boundedPoly_val _ (totalDegree_decodeCoefficientBox_one_le _)]
    simpa only [Nat.zero_add] using primePolynomialValue_zmod D 0 (bits.drop 2) x
  · simp only [ComposedAnswerAlphabet.curvePoly,map_zero,ZMod.val_zero]

theorem primeAnswerPlaneValue_zmod {q : ℕ} [Fact q.Prime]
    (d D : ℕ) (bits : List Bool) (coords : Fin 2 → ZMod q) :
    primeAnswerPlaneValue q d bits (coords 0).val (coords 1).val =
      (MvPolynomial.eval coords (ComposedAnswerAlphabet.planePoly (primeComposedAnswerDecode (q := q) d D bits))).val := by
  have hz (i : ℕ) : (primeCoordinateValue q (bits.drop 2) i : ZMod q)=0 ↔
      primeCoordinateValue q (bits.drop 2) i=0 := by
    constructor
    · intro h
      have hh := congrArg ZMod.val h
      simpa only [primeCoordinateValue_natCast_val,ZMod.val_zero] using hh
    · intro h
      rw [h,Nat.cast_zero]
  have hvalid :
      (decodeCoefficientBox (fun e : PolynomialCoeffBox 2 d =>
        (primeCoordinateValue q (bits.drop 2) ((e 0).val*(d+1)+(e 1).val) : ZMod q))).totalDegree≤d ↔
        primePlaneInvalidValue q d (bits.drop 2)=0 := by
    rw [totalDegree_decodeCoefficientBox_two_le_iff,primePlaneInvalidValue_zero_iff]
    constructor
    · intro h i j hij
      exact (hz _).mp (h (bivariateCoeffBox d i j) (by simpa only [bivariateCoeffBox_zero,bivariateCoeffBox_one] using hij))
    · intro h e he
      exact (hz _).mpr (h (e 0) (e 1) he)
  by_cases htag : bits[0]?.getD false=true
  · simp only [primeComposedAnswerDecode,htag,↓reduceIte,ComposedAnswerAlphabet.planePoly]
    by_cases hv : primePlaneInvalidValue q d (bits.drop 2)=0
    · rw [boundedPoly_val _ (hvalid.mpr hv)]
      simp only [primeAnswerPlaneValue,htag,hv,and_self,↓reduceIte]
      exact primeBivariateValue_zmod d (bits.drop 2) coords
    · have hn : (decodeCoefficientBox (fun e : PolynomialCoeffBox 2 d =>
          (primeCoordinateValue q (bits.drop 2) ((e 0).val*(d+1)+(e 1).val) : ZMod q))) ∉
            degreeLEPolynomialFinset (ZMod q) 2 d := by
        rw [mem_degreeLEPolynomialFinset]
        exact fun h => hv (hvalid.mp h)
      simp only [primeAnswerPlaneValue,htag,hv,and_false,↓reduceIte,boundedPoly,hn,↓reduceDIte,map_zero,ZMod.val_zero]
  · simp only [primeAnswerPlaneValue,htag,Bool.false_eq_true,false_and,↓reduceIte,primeComposedAnswerDecode]
    split_ifs <;> simp only [ComposedAnswerAlphabet.planePoly,map_zero,ZMod.val_zero]

/-- The row-major index `e₀ (d + 1) + e₁` of a bivariate coefficient position. -/
def primePlaneBoxEquiv (d : ℕ) : PolynomialCoeffBox 2 d ≃ Fin ((d+1)^2) :=
  (finTwoArrowEquiv (Fin (d+1))).trans (finProdFinEquiv.trans (finCongr (pow_two (d+1)).symm))

theorem primePlaneBoxEquiv_val (d : ℕ) (e : PolynomialCoeffBox 2 d) :
    (primePlaneBoxEquiv d e).val=(e 0).val*(d+1)+(e 1).val := by
  change (e 1).val+(d+1)*(e 0).val=(e 0).val*(d+1)+(e 1).val
  ring

/-- The binary encoding of an answer: the tag (`[false, false]` for a field element,
`[true, false]` for a plane polynomial, `[false, true]` for a curve polynomial) followed by the
`composedAnswerCoeffCount d D` coefficients, padded with zeros. -/
noncomputable def primeComposedAnswerEncode {q : ℕ} [Fact q.Prime] {d D : ℕ}
    (answer : ComposedAnswerAlphabet (ZMod q) d D) : List Bool :=
  let k := composedAnswerCoeffCount d D
  let coeffs : Fin k → ZMod q :=
    match answer with
    | Sum.inl v => fun j => if j.val=0 then v else 0
    | Sum.inr (Sum.inl P) => fun j =>
      if hj : j.val<(d+1)^2 then
        P.1.coeff (coeffBoxMonomial ((primePlaneBoxEquiv d).symm ⟨j.val,hj⟩)) else 0
    | Sum.inr (Sum.inr P) => fun j =>
      if hj : j.val<D+1 then
        P.1.coeff (coeffBoxMonomial ((univariateCoeffBoxEquiv D).symm ⟨j.val,hj⟩)) else 0
  (match answer with
    | Sum.inl _ => [false,false]
    | Sum.inr (Sum.inl _) => [true,false]
    | Sum.inr (Sum.inr _) => [false,true]) ++ primeVectorBits coeffs

theorem primeComposedAnswerEncode_length {q : ℕ} [Fact q.Prime] {d D : ℕ}
    (answer : ComposedAnswerAlphabet (ZMod q) d D) :
    (primeComposedAnswerEncode answer).length=composedAnswerBitBudget (Nat.clog 2 q) d D := by
  rcases answer with v | P | P <;>
    simp only [primeComposedAnswerEncode,List.length_append,List.length_cons,List.length_nil,
      primeVectorBits_length,composedAnswerBitBudget]

/-- Decoding inverts encoding. -/
theorem primeComposedAnswerDecode_encode {q : ℕ} [Fact q.Prime] {d D : ℕ}
    (answer : ComposedAnswerAlphabet (ZMod q) d D) :
    primeComposedAnswerDecode d D (primeComposedAnswerEncode answer)=answer := by
  rcases answer with v | P | P
  · let coeffs : Fin (composedAnswerCoeffCount d D) → ZMod q := fun j => if j.val=0 then v else 0
    change Sum.inl (primeCoordinateValue q (primeVectorBits coeffs) 0 : ZMod q)=
      (Sum.inl v : ComposedAnswerAlphabet (ZMod q) d D)
    rw [show 0=(firstComposedCoeffSlot d D).val from rfl,primeCoordinateValue_encode,ZMod.natCast_zmod_val]
    rfl
  · let coeffs : Fin (composedAnswerCoeffCount d D) → ZMod q := fun j =>
      if hj : j.val<(d+1)^2 then
        P.1.coeff (coeffBoxMonomial ((primePlaneBoxEquiv d).symm ⟨j.val,hj⟩)) else 0
    have hP := (mem_degreeLEPolynomialFinset P.1).mp P.2
    have hcoeff : (fun e : PolynomialCoeffBox 2 d =>
        (primeCoordinateValue q (primeVectorBits coeffs) ((e 0).val*(d+1)+(e 1).val) : ZMod q)) =
          encodeCoefficientBox (dd := d) P.1 := by
      funext e
      let i := Fin.castLE (planeCoeffCount_le d D) (primePlaneBoxEquiv d e)
      rw [show (e 0).val*(d+1)+(e 1).val=i.val from (primePlaneBoxEquiv_val d e).symm,
        primeCoordinateValue_encode,ZMod.natCast_zmod_val]
      simp only [coeffs,i,Fin.val_castLE,↓reduceDIte,(primePlaneBoxEquiv d e).isLt,
        Fin.eta,Equiv.symm_apply_apply,encodeCoefficientBox]
    change Sum.inr (Sum.inl (boundedPoly (ZMod q) 2 d (decodeCoefficientBox
      (fun e : PolynomialCoeffBox 2 d =>
        (primeCoordinateValue q (primeVectorBits coeffs) ((e 0).val*(d+1)+(e 1).val) : ZMod q))))) =
          (Sum.inr (Sum.inl P) : ComposedAnswerAlphabet (ZMod q) d D)
    rw [hcoeff,decodeCoefficientBox_encode P.1 hP]
    apply congrArg (fun x => (Sum.inr (Sum.inl x) : ComposedAnswerAlphabet (ZMod q) d D))
    apply Subtype.ext
    exact boundedPoly_val P.1 hP
  · let coeffs : Fin (composedAnswerCoeffCount d D) → ZMod q := fun j =>
      if hj : j.val<D+1 then
        P.1.coeff (coeffBoxMonomial ((univariateCoeffBoxEquiv D).symm ⟨j.val,hj⟩)) else 0
    have hP := (mem_degreeLEPolynomialFinset P.1).mp P.2
    have hbox : D+1≤composedAnswerCoeffCount d D := by
      simpa only [pow_one] using curveCoeffCount_le d D
    have hcoeff : (fun e : PolynomialCoeffBox 1 D =>
        (primeCoordinateValue q (primeVectorBits coeffs) (e 0).val : ZMod q)) =
          encodeCoefficientBox (dd := D) P.1 := by
      funext e
      let i := Fin.castLE hbox (univariateCoeffBoxEquiv D e)
      rw [show (e 0).val=i.val from rfl,primeCoordinateValue_encode,ZMod.natCast_zmod_val]
      simp only [coeffs,i,Fin.val_castLE,↓reduceDIte,(univariateCoeffBoxEquiv D e).isLt,
        Fin.eta,Equiv.symm_apply_apply,encodeCoefficientBox]
    change Sum.inr (Sum.inr (boundedPoly (ZMod q) 1 D (decodeCoefficientBox
      (fun e : PolynomialCoeffBox 1 D => (primeCoordinateValue q (primeVectorBits coeffs) (e 0).val : ZMod q))))) =
          (Sum.inr (Sum.inr P) : ComposedAnswerAlphabet (ZMod q) d D)
    rw [hcoeff,decodeCoefficientBox_encode P.1 hP]
    apply congrArg (fun x => (Sum.inr (Sum.inr x) : ComposedAnswerAlphabet (ZMod q) d D))
    apply Subtype.ext
    exact boundedPoly_val P.1 hP

end PCP.HarshaSudan
