import PCP.MRTwoQuery.Encoded.Enumeration
import PCP.MRTwoQuery.Encoded.Label
import PCP.EncodedLabelCover.Succinct.Tables

/-!
# Raw proofs and global assignments

A raw proof of the encoded reader is a bit string: the concatenation of one payload of width
`(D+1)⁴·E` per left vertex followed by one field word of width `E` per point.  Every raw proof
induces one global left assignment and one global right assignment (`readerProofLeft`,
`readerProofRight`; a short word is read as if padded with zeros), every pair of assignments is
induced by one raw proof of the exact length (`readerProof_represent`). The Frontier readers
extract the left block and the padded right word used by the verifier.
-/

namespace PCP.MRTwoQuery
open PCP.HarshaSudan.BinaryPolynomial
open scoped BigOperators
attribute [local irreducible] readerLowerWord readerFieldEquiv


/-- The left assignment induced by a raw proof: the label of a left vertex is the decoded
payload in its block. -/
noncomputable def readerProofLeft (b m N k d D : ℕ) [DecidableEq (ReaderField b)]
    (hdegree : (k+1)*d ≤ D) (proof : List Bool) :
    Section10Left (ReaderField b) m N → (section10SigmaA (F := ReaderField b) k d D hdegree).Decoded :=
  fun a => readerLabelDecoded b k d D hdegree
    ((proof.drop (((readerLeftNumber b m N) a).val*((D+1)^4*readerFieldDegree b))).take
      ((D+1)^4*readerFieldDegree b))

/-- The right assignment induced by a raw proof: the value at a point is the field element of
its word in the right section (a short word is read as if padded with zeros). -/
noncomputable def readerProofRight (b m N D : ℕ) [DecidableEq (ReaderField b)] (proof : List Bool) :
    (Fin m → ReaderField b) → (section10Target (F := ReaderField b)).Decoded :=
  fun point => fieldValueDecoded (readerFieldDecode b ((proof.drop
    ((N*(2^(m*readerFieldDegree b)*(2^(m*readerFieldDegree b)*2^(m*readerFieldDegree b))))*
      ((D+1)^4*readerFieldDegree b)+((readerPointNumber b m) point).val*readerFieldDegree b)).take (readerFieldDegree b)))

/-- Every pair of left and right assignments is induced by one raw proof of the exact length. -/
theorem readerProof_represent (b m N k d D : ℕ) [DecidableEq (ReaderField b)]
    (hdegree : (k+1)*d ≤ D)
    (left : Section10Left (ReaderField b) m N → (section10SigmaA (F := ReaderField b) k d D hdegree).Decoded)
    (right : (Fin m → ReaderField b) → (section10Target (F := ReaderField b)).Decoded) :
    ∃ proof : List Bool,
      proof.length=(N*(2^(m*readerFieldDegree b)*(2^(m*readerFieldDegree b)*2^(m*readerFieldDegree b))))*
        ((D+1)^4*readerFieldDegree b)+2^(m*readerFieldDegree b)*readerFieldDegree b ∧
      readerProofLeft b m N k d D hdegree proof=left ∧ readerProofRight b m N D proof=right := by
  classical
  choose payload hpayload hdecode using fun a => readerLabelDecoded_represent b k d D hdegree (left a)
  let A := N*(2^(m*readerFieldDegree b)*(2^(m*readerFieldDegree b)*2^(m*readerFieldDegree b)))
  let B := 2^(m*readerFieldDegree b)
  let W := (D+1)^4*readerFieldDegree b
  let leftWords : Fin A → List Bool := fun i => payload ((readerLeftNumber b m N).symm i)
  let rightWords : Fin B → List Bool := fun i => readerFieldEncode b (fieldValueOfDecoded (right ((readerPointNumber b m).symm i)))
  let proof := (List.ofFn leftWords).flatten++(List.ofFn rightWords).flatten
  obtain ⟨hlen,hl,hr⟩ := PCP.Succinct.wordTables_reads A B W (readerFieldDegree b) leftWords rightWords
    (fun i => hpayload _) (fun _ => by simp only [rightWords,readerFieldEncode,List.length_ofFn])
  refine ⟨proof,hlen,?_,?_⟩
  · funext a
    unfold readerProofLeft
    rw [hl ((readerLeftNumber b m N) a)]
    dsimp only [leftWords]
    rw [hdecode,Equiv.symm_apply_apply]
  · funext point
    unfold readerProofRight
    rw [hr ((readerPointNumber b m) point)]
    dsimp only [rightWords]
    rw [readerFieldDecode_encode,Equiv.symm_apply_apply]
    apply (fieldValue_decoded_eq_iff_value _ _).mpr
    rfl

/-- The exact length of a raw proof for a source: left-vertex count times payload width plus
point count times field width. -/
def readerProofLength (scale count tapes degree : List Bool → ℕ) (source : List Bool) : ℕ :=
  readerLeftCount (tapes source) (scale source) (count source)*((degree source+1)^4*readerFieldDegree (scale source))+
    readerPointCount (scale source) (count source)*readerFieldDegree (scale source)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerLeftCount_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {scale count tapes : α → ℕ} (hs : ComputableInPolyTime scale input encUnary)
    (hc : ComputableInPolyTime count input encUnary) (ht : ComputableInPolyTime tapes input encUnary) :
    ComputableInPolyTime (fun p => readerLeftCount (tapes p) (scale p) (count p)) input encUnary := by
  have hp := readerPointCount_computableInPolyTime hs hc
  exact unary_mul' ht (unary_mul' hp (unary_mul' hp hp))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerLeftWidth_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {scale degree : α → ℕ} (hs : ComputableInPolyTime scale input encUnary)
    (hd : ComputableInPolyTime degree input encUnary) :
    ComputableInPolyTime (fun p => (degree p+1)^4*readerFieldDegree (scale p)) input encUnary :=
  unary_mul' ((unary_pow 4).comp (unary_add' hd (const 1)))
    (readerFieldDegree_computableInPolyTime hs)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerProofLength_computableInPolyTime {scale count tapes degree : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (ht : ComputableInPolyTime tapes encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary) :
    ComputableInPolyTime (readerProofLength scale count tapes degree) encBits encUnary :=
  unary_add' (unary_mul' (readerLeftCount_computableInPolyTime hs hc ht)
    (readerLeftWidth_computableInPolyTime hs hd))
    (unary_mul' (readerPointCount_computableInPolyTime hs hc) (readerFieldDegree_computableInPolyTime hs))

/-- Read a left coefficient block from the raw proof. -/
def frontierReaderLeftProof (scale degree : List Bool → ℕ)
    (p : List Bool × (ℕ × List Bool)) : List Bool :=
  let width := (degree p.1+1)^4*readerFieldDegree (scale p.1)
  (p.2.2.drop (p.2.1*width)).take width

/-- Read a right field word from the raw proof, padding a short suffix with zeros. -/
def frontierReaderRightProof (scale count tapes degree : List Bool → ℕ)
    (p : List Bool × (ℕ × List Bool)) : List Bool :=
  let width := readerFieldDegree (scale p.1)
  let start := readerLeftCount (tapes p.1) (scale p.1) (count p.1) * ((degree p.1+1)^4*width)
  (((p.2.2.drop (start+p.2.1*width)).take width) ++ List.replicate width false).take width

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLeftProof_computableInPolyTime {scale degree : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary) :
    ComputableInPolyTime (frontierReaderLeftProof scale degree)
      (encPair encBits (encPair encUnary encBits)) encBits := by
  have hx := fst encBits (encPair encUnary encBits)
  have ht := snd encBits (encPair encUnary encBits)
  have hw := readerLeftWidth_computableInPolyTime (hs.comp hx) (hd.comp hx)
  exact bitsTakeWithInput (bitsDropWithInput ((snd encUnary encBits).comp ht)
    (unary_mul' ((fst encUnary encBits).comp ht) hw)) hw

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderRightProof_computableInPolyTime {scale count tapes degree : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary)
    (ht : ComputableInPolyTime tapes encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary) :
    ComputableInPolyTime (frontierReaderRightProof scale count tapes degree)
      (encPair encBits (encPair encUnary encBits)) encBits := by
  have hx := fst encBits (encPair encUnary encBits)
  have hp := snd encBits (encPair encUnary encBits)
  have hw := readerFieldDegree_computableInPolyTime (hs.comp hx)
  have hstart := unary_mul' (readerLeftCount_computableInPolyTime (hs.comp hx) (hc.comp hx) (ht.comp hx))
    (readerLeftWidth_computableInPolyTime (hs.comp hx) (hd.comp hx))
  have ho := unary_add' hstart (unary_mul' ((fst encUnary encBits).comp hp) hw)
  have hread := bitsTakeWithInput (bitsDropWithInput ((snd encUnary encBits).comp hp) ho) hw
  apply (bitsTakeWithInput (bitsAppend hread ((bitsReplicate false).comp hw)) hw).of_enc_eq
  intro p
  rfl

end PCP.MRTwoQuery
