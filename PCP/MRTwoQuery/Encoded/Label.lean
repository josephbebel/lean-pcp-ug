import PCP.MRTwoQuery.Encoded.Field
import PCP.MRTwoQuery.Section10.RMLPRConstruction
import PCP.HarshaSudan.Encoded.Verifier.FrontierCoefficientBoxEval

/-!
# Decoding raw left labels

Every raw left payload (a bit string) denotes a four-variate polynomial of total degree at most
`D` over the reader field: its coefficients are read from the rectangular box of exponents
`{0, …, D}⁴` in base-`(D+1)` order, and coefficients outside the simplex of total degree `≤ D`
are ignored. The Frontier evaluator reads this coefficient box, and `readerLabelEncode`
serializes a polynomial in the same format.
-/

namespace PCP.MRTwoQuery
open PCP.HarshaSudan PCP.HarshaSudan.BinaryPolynomial
attribute [local irreducible] readerLowerWord readerFieldEquiv

/-- The four-variate polynomial of total degree `≤ D` denoted by a raw payload: the field word
in block `j` of the payload is the coefficient of the `j`-th exponent of `{0, …, D}⁴` in
base-`(D+1)` order, and exponents of total degree `> D` are ignored. -/
noncomputable def readerLabelPolynomial (b D : ℕ) (payload : List Bool) :
    MvPolynomial (Fin 4) (ReaderField b) :=
  decodeHSCoefficientBox (fun a : HSCoefficientBox 4 D =>
    readerFieldDecode b (frontierReaderBlock (readerFieldDegree b) payload
      (hsCoefficientBoxFinEquiv 4 D a).val))

/-- The decoded raw payload as an element of the Section 10 left alphabet
`section10SigmaA k d D`, for every payload. -/
noncomputable def readerLabelDecoded (b k d D : ℕ) [DecidableEq (ReaderField b)]
    (hdegree : (k+1)*d ≤ D) (payload : List Bool) :
    (section10SigmaA (F := ReaderField b) k d D hdegree).Decoded :=
  reedMullerDecodedEval hdegree (readerLabelPolynomial b D payload)
    (totalDegree_decodeHSCoefficientBox_le _)

/-- Evaluate a raw coefficient box at four field coordinates, with fixed-width output. -/
def frontierReaderLabelEval (scale degree : List Bool → ℕ)
    (p : List Bool × (List Bool × List Bool)) : List Bool :=
  let lower := readerLowerWord (scale p.1)
  let width := readerFieldDegree (scale p.1)
  (frontierHSCoeffBoxEval 4 lower p.2.1 p.2.2 (degree p.1) ++ List.replicate width false).take width

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLabelEval_computableInPolyTime {scale degree : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary) :
    ComputableInPolyTime (frontierReaderLabelEval scale degree)
      (encPair encBits (encPair encBits encBits)) encBits := by
  let args := encPair encBits encBits
  have hx := fst encBits args
  have hy := snd encBits args
  have hl := readerLowerWord_computableInPolyTime (hs.comp hx)
  have hw := readerFieldDegree_computableInPolyTime (hs.comp hx)
  have hvalue := (frontierHSCoeffBoxEval_computableInPolyTime 4).comp
    ((hl.prod ((fst encBits encBits).comp hy)).prod
      (((snd encBits encBits).comp hy).prod (hd.comp hx)))
  apply (bitsTakeWithInput (bitsAppend hvalue ((bitsReplicate false).comp hw)) hw).of_enc_eq
  intro p
  rfl

/-- The raw payload of a four-variate polynomial: the field words of its coefficients at all
`(D+1)⁴` exponents of the box, including those outside the simplex. -/
noncomputable def readerLabelEncode (b D : ℕ) (P : MvPolynomial (Fin 4) (ReaderField b)) : List Bool :=
  (List.ofFn (fun j : Fin ((D+1)^4) => readerFieldEncode b
    (encodeHSCoefficientBox (dd := D) P ((hsCoefficientBoxFinEquiv 4 D).symm j)))).flatten

theorem readerLabelEncode_length (b D : ℕ) (P : MvPolynomial (Fin 4) (ReaderField b)) :
    (readerLabelEncode b D P).length=(D+1)^4*readerFieldDegree b := by
  simp only [readerLabelEncode,List.length_flatten,List.map_ofFn,Function.comp_def,
    readerFieldEncode,List.length_ofFn,List.ofFn_const,List.sum_replicate,smul_eq_mul]

theorem readerLabelPolynomial_encode (b D : ℕ) (P : MvPolynomial (Fin 4) (ReaderField b))
    (hP : P.totalDegree ≤ D) : readerLabelPolynomial b D (readerLabelEncode b D P)=P := by
  have hblock (a : HSCoefficientBox 4 D) :
      frontierReaderBlock (readerFieldDegree b) (readerLabelEncode b D P)
        (hsCoefficientBoxFinEquiv 4 D a).val =
        readerFieldEncode b (encodeHSCoefficientBox (dd := D) P a) := by
    simpa only [readerLabelEncode, Equiv.symm_apply_apply] using
      readerFieldBlock_encode b _ (fun j =>
        encodeHSCoefficientBox (dd := D) P ((hsCoefficientBoxFinEquiv 4 D).symm j))
        (hsCoefficientBoxFinEquiv 4 D a)
  unfold readerLabelPolynomial
  have hcoeff : (fun a : HSCoefficientBox 4 D => readerFieldDecode b
      (frontierReaderBlock (readerFieldDegree b) (readerLabelEncode b D P)
        (hsCoefficientBoxFinEquiv 4 D a).val)) =
      encodeHSCoefficientBox (dd := D) P := by
    funext a
    rw [hblock,readerFieldDecode_encode]
  rw [hcoeff,decodeHSCoefficientBox_encode P hP]

theorem readerLabelDecoded_represent (b k d D : ℕ) [DecidableEq (ReaderField b)]
    (hdegree : (k+1)*d ≤ D) (label : (section10SigmaA (F := ReaderField b) k d D hdegree).Decoded) :
    ∃ payload : List Bool, payload.length=(D+1)^4*readerFieldDegree b ∧
      readerLabelDecoded b k d D hdegree payload=label := by
  obtain ⟨P,hP,heq⟩ := label.2
  refine ⟨readerLabelEncode b D P,readerLabelEncode_length b D P,?_⟩
  apply Subtype.ext
  change (fun x => MvPolynomial.eval x (readerLabelPolynomial b D (readerLabelEncode b D P)))=label.1
  rw [readerLabelPolynomial_encode b D P hP]
  exact heq.symm

theorem frontierReaderLabelEval_reflect (scale degree : List Bool → ℕ) (source payload : List Bool)
    (x : Fin 4 → ReaderField (scale source)) :
    frontierReaderLabelEval scale degree
      (source,(List.ofFn (fun i => readerFieldEncode (scale source) (x i))).flatten,payload) =
      readerFieldEncode (scale source) (MvPolynomial.eval x
        (readerLabelPolynomial (scale source) (degree source) payload)) := by
  have hpoint (i : Fin 4) : frontierReaderBlock (readerFieldDegree (scale source))
      (List.ofFn (fun j => readerFieldEncode (scale source) (x j))).flatten i.val =
      readerFieldEncode (scale source) (x i) :=
    readerFieldBlock_encode (scale source) 4 x i
  let lower := readerLowerWord (scale source)
  let points := (List.ofFn (fun i => readerFieldEncode (scale source) (x i))).flatten
  let value := frontierHSCoeffBoxEval 4 lower points payload (degree source)
  have hw := (readerLowerWord_spec (scale source)).1
  change (value ++ List.replicate (readerFieldDegree (scale source)) false).take
    (readerFieldDegree (scale source)) = _
  have hpad : (value ++ List.replicate (readerFieldDegree (scale source)) false).take
      (readerFieldDegree (scale source)) = frontierReaderPad lower.length value := by
    simp only [frontierReaderPad, lower, hw]
  rw [hpad]
  calc
    _ = readerFieldEncode _ (readerFieldDecode _ _) :=
      (readerFieldEncode_decode _ _ ((frontierReaderPad_length _ _).trans hw)).symm
    _ = _ := by
      congr 1
      unfold readerFieldDecode
      rw [frontierReaderPad_decode _ _ (frontierHSCoeffBoxEval_length_le _ _ _ _ _)]
      have hvalue := frontierHSCoeffBoxEval_value 4 (degree source) lower points payload
      have hslot (bits : List Bool) (i : ℕ) :
          frontierFieldSlot lower.length bits i = frontierReaderBlock (readerFieldDegree (scale source)) bits i := by
        rw [frontierFieldSlot, frontierReaderBlock, hw,
          Nat.mul_comm (readerFieldDegree (scale source)) i]
      simp only [hslot] at hvalue
      change readerFieldDecode (scale source) value = MvPolynomial.eval
        (fun i : Fin 4 => readerFieldDecode (scale source)
          (frontierReaderBlock (readerFieldDegree (scale source)) points i.val))
        (readerLabelPolynomial (scale source) (degree source) payload) at hvalue
      simp_rw [show ∀ i : Fin 4, frontierReaderBlock (readerFieldDegree (scale source)) points i.val = _
        from hpoint,
        readerFieldDecode_encode] at hvalue
      exact hvalue

theorem readerLabelWidth_le (b D : ℕ) (hb : 2 ≤ b) (hD : D ≤ b^3) :
    (D+1)^4*readerFieldDegree b ≤ 64*b^17 := by
  have hb0 : 0<b := by omega
  have hlog : Nat.clog 2 b ≤ b := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hE : readerFieldDegree b ≤ 64*b := by
    unfold readerFieldDegree
    rw [max_eq_left hb]
    exact Nat.mul_le_mul_left 64 hlog
  have hbase : D+1 ≤ b^4 := by
    have hpow : 1 ≤ b^3 := Nat.one_le_pow _ _ hb0
    calc
      D+1 ≤ 2*b^3 := by omega
      _ ≤ b*b^3 := Nat.mul_le_mul_right _ hb
      _ = b^4 := by ring
  calc
    (D+1)^4*readerFieldDegree b ≤ (b^4)^4*(64*b) := Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) hE
    _ = 64*b^17 := by ring

end PCP.MRTwoQuery

