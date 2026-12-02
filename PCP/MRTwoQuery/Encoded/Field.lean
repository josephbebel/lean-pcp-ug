import PCP.EncodedLabelCover.Succinct.Tables
import PCP.MRTwoQuery.CeilingLog
import PCP.HarshaSudan.Encoded.BinaryField.FrontierModulusSearch
import PCP.HarshaSudan.Encoded.BinaryField.QuotientCoeffEquiv
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog

/-!
# The reader field

The finite field of the encoded reader at scale `b`: the binary quotient field `ReaderField b`
by the first primitive monic binary modulus of degree `readerFieldDegree b =
64 * ⌈log₂ (max b 2)⌉`, with elements numbered by their coefficient words
(`readerFieldEquiv`, `readerFieldEncode`, `readerFieldDecode`), and FP programs for the
numbered scalars and for field addition, multiplication and inversion on encoded words.
-/

namespace PCP.MRTwoQuery
open PCP.HarshaSudan PCP.HarshaSudan.BinaryPolynomial

/-- The degree `64·⌈log₂ (max b 2)⌉` of the reader field over `𝔽₂` at scale `b`; the `max`
makes it positive for every `b`. -/
def readerFieldDegree (b : ℕ) : ℕ := 64*Nat.clog 2 (max b 2)

theorem readerFieldDegree_pos (b : ℕ) : 0<readerFieldDegree b := by
  have hh : 0<Nat.clog 2 (max b 2) := Nat.clog_pos (by omega) (by omega)
  unfold readerFieldDegree
  omega

theorem readerFieldCard_le (b : ℕ) : 2^(readerFieldDegree b) ≤ (max b 2)^128 := by
  let B := max b 2
  have hB : 2 ≤ B := Nat.le_max_right _ _
  calc
    2^(readerFieldDegree b) = (2^Nat.clog 2 B)^64 := by
      simp only [readerFieldDegree,B,← pow_mul,Nat.mul_comm]
    _ ≤ (2*B)^64 := Nat.pow_le_pow_left (pow_clog_le_mul_self (by decide) (by omega)) _
    _ ≤ (B^2)^64 := by gcongr; nlinarith
    _ = B^128 := by rw [← pow_mul]

/-- The lower coefficients (all but the leading `1`) of the first monic binary modulus of
degree `readerFieldDegree b` that passes the primitivity search. -/
def readerLowerWord (b : ℕ) : List Bool :=
  ((primitiveModulusSearch (readerFieldDegree b)).getD []).take (readerFieldDegree b)

theorem readerLowerWord_spec (b : ℕ) :
    (readerLowerWord b).length=readerFieldDegree b ∧
      Irreducible (modulus (readerLowerWord b)) := by
  obtain ⟨bits,hsearch,_,hirr,_,_,_⟩ :=
    primitiveModulusSearch_spec (readerFieldDegree b) (readerFieldDegree_pos b)
  have htake : (primitiveModulusWord (readerFieldDegree b) bits).take (readerFieldDegree b)=List.ofFn bits := by
    unfold primitiveModulusWord
    have hh : (List.ofFn bits++[true]).take (List.ofFn bits).length=List.ofFn bits := List.take_left
    simpa only [List.length_ofFn] using hh
  simp only [readerLowerWord,hsearch,Option.getD_some,htake,List.length_ofFn]
  exact ⟨True.intro,by rw [modulus_ofFn_eq_candidate]; exact hirr⟩

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerFieldDegree_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {scale : α → ℕ} (hs : ComputableInPolyTime scale input encUnary) :
    ComputableInPolyTime (fun x => readerFieldDegree (scale x)) input encUnary :=
  unary_mul' (const 64) (binary_clog_two.comp
    (unary_to_binary.comp (unary_max' hs (const 2))))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerLowerWord_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {scale : α → ℕ} (hs : ComputableInPolyTime scale input encUnary) :
    ComputableInPolyTime (fun x => readerLowerWord (scale x)) input encBits := by
  have hd := readerFieldDegree_computableInPolyTime hs
  have hcap := binary_to_unary_bounded (binary_two_pow.comp hd)
    ((unary_pow 128).comp (unary_max' hs (const 2))) (fun x => readerFieldCard_le (scale x))
  apply (frontierPrimitiveModulusSearch_computableInPolyTime.comp (hd.prod hcap)).of_enc_eq
  intro x
  let d := readerFieldDegree (scale x)
  have heq := frontierPrimitiveModulusSearch_reflect d (2^d)
    (readerFieldDegree_pos (scale x)) le_rfl
  change encBits (((primitiveModulusSearch d).getD []).take d) =
    encBits (frontierPrimitiveModulusSearch d (2^d))
  rw [← heq]
  apply congrArg encBits
  simpa only [frontierPrimitiveModulusSearch_length] using
    (List.take_append_length (l₁ := frontierPrimitiveModulusSearch d (2^d)) (l₂ := [true]))

attribute [local irreducible] readerLowerWord

/-- Add two binary coefficient words and return exactly one reader-field word. -/
def frontierReaderFieldAdd (scale : List Bool → ℕ) (p : List Bool × (List Bool × List Bool)) :
    List Bool :=
  let width := readerFieldDegree (scale p.1)
  (Cslib.AffineDisperser.Li.polyAdd p.2.1 p.2.2 ++ List.replicate width false).take width

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderFieldAdd_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) :
    ComputableInPolyTime (frontierReaderFieldAdd scale)
      (encPair encBits (encPair encBits encBits)) encBits := by
  let args := encPair encBits encBits
  have hw := readerFieldDegree_computableInPolyTime (hs.comp (fst encBits args))
  exact bitsTakeWithInput (bitsAppend
    (frontierPolyAdd_computableInPolyTime.comp (snd encBits args))
    ((bitsReplicate false).comp hw)) hw

/-- Multiply and reduce modulo the reader field's primitive polynomial. -/
def frontierReaderFieldMul (scale : List Bool → ℕ) (p : List Bool × (List Bool × List Bool)) :
    List Bool :=
  let lower := readerLowerWord (scale p.1)
  let width := readerFieldDegree (scale p.1)
  (frontierGraphModularMul lower p.2.1 p.2.2 ++ List.replicate width false).take width

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderFieldMul_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) :
    ComputableInPolyTime (frontierReaderFieldMul scale)
      (encPair encBits (encPair encBits encBits)) encBits := by
  let args := encPair encBits encBits
  have hs' := hs.comp (fst encBits args)
  have hw := readerFieldDegree_computableInPolyTime hs'
  have hl := readerLowerWord_computableInPolyTime hs'
  exact bitsTakeWithInput (bitsAppend
    (frontierGraphModularMul_computableInPolyTime.comp (hl.prod (snd encBits args)))
    ((bitsReplicate false).comp hw)) hw

/-- The reader field at scale `b`: the quotient of `𝔽₂[X]` by the modulus `readerLowerWord b`,
a field with `2^(readerFieldDegree b)` elements. -/
def ReaderField (b : ℕ) := AdjoinRoot (modulus (readerLowerWord b))

instance readerField_irreducible (b : ℕ) : Fact (Irreducible (modulus (readerLowerWord b))) :=
  ⟨(readerLowerWord_spec b).2⟩

noncomputable instance readerField_field (b : ℕ) : Field (ReaderField b) :=
  inferInstanceAs (Field (AdjoinRoot (modulus (readerLowerWord b))))

instance readerField_charP (b : ℕ) : CharP (ReaderField b) 2 := by
  exact charP_of_injective_algebraMap
    (AdjoinRoot.coe_injective' (f := modulus (readerLowerWord b))) 2

/-- The bijection between coefficient words of length `readerFieldDegree b` and reader-field
elements, sending a word to its polynomial modulo the modulus. -/
noncomputable def readerFieldEquiv (b : ℕ) : (Fin (readerFieldDegree b) → Bool) ≃ ReaderField b :=
  quotientCoeffEquiv (modulus (readerLowerWord b)) (readerFieldDegree b)
    (modulus_monic _) (by
      rw [Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree _)]
      exact (readerLowerWord_spec b).1)

noncomputable instance readerField_fintype (b : ℕ) : Fintype (ReaderField b) :=
  Fintype.ofEquiv (Fin (readerFieldDegree b) → Bool) (readerFieldEquiv b)

theorem readerField_card (b : ℕ) : Fintype.card (ReaderField b)=2^(readerFieldDegree b) := by
  rw [Fintype.card_congr (readerFieldEquiv b).symm]
  simp

/-- The reader-field element represented by a coefficient word of any length. -/
noncomputable def readerFieldDecode (b : ℕ) (word : List Bool) : ReaderField b :=
  AdjoinRoot.mk (modulus (readerLowerWord b)) (decode word)

/-- The unique full-width coefficient word of a reader-field element. -/
noncomputable def readerFieldEncode (b : ℕ) (x : ReaderField b) : List Bool :=
  List.ofFn ((readerFieldEquiv b).symm x)

theorem readerFieldDecode_encode (b : ℕ) (x : ReaderField b) :
    readerFieldDecode b (readerFieldEncode b x)=x :=
  (readerFieldEquiv b).apply_symm_apply x

theorem readerFieldEncode_decode (b : ℕ) (word : List Bool)
    (hlen : word.length=readerFieldDegree b) :
    readerFieldEncode b (readerFieldDecode b word)=word := by
  let bits := Cslib.BitString.ofList (readerFieldDegree b) word
  have hword : List.ofFn bits=word := by
    rw [show List.ofFn bits = (word ++ List.replicate (readerFieldDegree b) false).take
        (readerFieldDegree b) from Cslib.BitString.ofFn_ofList_eq_take _ _,
      ← hlen, List.take_left]
  have hdecode : (readerFieldEquiv b) bits=readerFieldDecode b word := by
    change AdjoinRoot.mk _ (decode (List.ofFn bits))=AdjoinRoot.mk _ (decode word)
    rw [hword]
  unfold readerFieldEncode
  rw [← hdecode,Equiv.symm_apply_apply,hword]

/-- Read one fixed-width coefficient block from a concatenated field word. -/
def frontierReaderBlock (width : ℕ) (word : List Bool) (index : ℕ) : List Bool :=
  (word.drop (index * width)).take width

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderBlock_computableInPolyTime {α : Type} {input : α ↪ List Bool}
    {width index : α → ℕ} {word : α → List Bool}
    (hw : ComputableInPolyTime width input encUnary) (hi : ComputableInPolyTime index input encUnary)
    (hx : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun p => frontierReaderBlock (width p) (word p) (index p)) input encBits :=
  bitsTakeWithInput (bitsDropWithInput hx (unary_mul' hi hw)) hw

/-- In a concatenation of full-width field words, the `i`-th block of field width is the word
of the `i`-th value. -/
theorem readerFieldBlock_encode (b n : ℕ) (values : Fin n → ReaderField b) (i : Fin n) :
    frontierReaderBlock (readerFieldDegree b)
      (List.ofFn (fun j => readerFieldEncode b (values j))).flatten i.val =
      readerFieldEncode b (values i) := by
  have h := PCP.Succinct.take_drop_flatten_row (readerFieldDegree b)
    (List.ofFn (fun j => readerFieldEncode b (values j)))
    (by
      intro word hw
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
      simp only [readerFieldEncode,List.length_ofFn])
    i.val (by simp only [List.length_ofFn]; exact i.isLt)
  simpa only [frontierReaderBlock, List.getElem_ofFn,Fin.eta] using h

/-- Pad or truncate a word to a fixed field width. -/
def frontierReaderPad (width : ℕ) (word : List Bool) : List Bool :=
  (word ++ List.replicate width false).take width

theorem frontierReaderPad_length (width : ℕ) (word : List Bool) :
    (frontierReaderPad width word).length = width := by
  simp [frontierReaderPad, List.length_take]

theorem frontierReaderPad_decode (width : ℕ) (word : List Bool) (hlen : word.length ≤ width) :
    decode (frontierReaderPad width word) = decode word := by
  have hp : frontierReaderPad width word = word ++ List.replicate (width - word.length) false := by
    simp [frontierReaderPad, List.take_append, List.take_replicate, List.take_of_length_le hlen]
  rw [hp, decode_append, decode_zero_run, mul_zero, add_zero]

open Cslib.AffineDisperser.Li in
theorem frontierReaderFieldAdd_reflect (scale : List Bool → ℕ) (source a b : List Bool)
    (ha : a.length ≤ readerFieldDegree (scale source))
    (hb : b.length ≤ readerFieldDegree (scale source)) :
    frontierReaderFieldAdd scale (source,a,b) =
      readerFieldEncode (scale source) (readerFieldDecode (scale source) a +
        readerFieldDecode (scale source) b) := by
  let lower := readerLowerWord (scale source)
  have hw : lower.length = readerFieldDegree (scale source) := (readerLowerWord_spec _).1
  have hlen : (polyAdd a b).length ≤ lower.length :=
    (length_polyAdd_le _ _).trans (max_le (hw ▸ ha) (hw ▸ hb))
  have heq : frontierReaderFieldAdd scale (source,a,b) = frontierReaderPad lower.length (polyAdd a b) := by
    simp only [frontierReaderFieldAdd, frontierReaderPad, hw]
  rw [heq, ← readerFieldEncode_decode _ _ ((frontierReaderPad_length _ _).trans hw)]
  congr 1
  change AdjoinRoot.mk (modulus lower) (decode (frontierReaderPad lower.length (polyAdd a b))) = _
  rw [frontierReaderPad_decode lower.length _ hlen, ← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, map_add,
    frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode]
  rfl

open Cslib.AffineDisperser.Li in
theorem frontierReaderFieldMul_reflect (scale : List Bool → ℕ) (source a b : List Bool) :
    frontierReaderFieldMul scale (source,a,b) =
      readerFieldEncode (scale source) (readerFieldDecode (scale source) a *
        readerFieldDecode (scale source) b) := by
  let lower := readerLowerWord (scale source)
  have hw : lower.length = readerFieldDegree (scale source) := (readerLowerWord_spec _).1
  let value := frontierGraphModularMul lower a b
  have hlen : value.length ≤ lower.length := frontierRemainder_length_le lower (polyMul a b)
  have heq : frontierReaderFieldMul scale (source,a,b) = frontierReaderPad lower.length value := by
    simp only [frontierReaderFieldMul, frontierReaderPad, hw, value, lower]
  rw [heq, ← readerFieldEncode_decode _ _ ((frontierReaderPad_length _ _).trans hw)]
  congr 1
  change AdjoinRoot.mk (modulus lower) (decode (frontierReaderPad lower.length value)) = _
  rw [frontierReaderPad_decode lower.length _ hlen]
  unfold value frontierGraphModularMul
  rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode,
    polyOfBits_polyMul, map_mul, frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode]
  rfl

/-- Invert a reader-field word and serialize the result at the field width. -/
def frontierReaderFieldInv (scale : List Bool → ℕ) (p : List Bool × List Bool) : List Bool :=
  let width := readerFieldDegree (scale p.1)
  (frontierModularInverse (readerLowerWord (scale p.1)) p.2 ++ List.replicate width false).take width

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderFieldInv_computableInPolyTime {scale : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary) :
    ComputableInPolyTime (frontierReaderFieldInv scale) (encPair encBits encBits) encBits := by
  have hs' := hs.comp (fst encBits encBits)
  have hw := readerFieldDegree_computableInPolyTime hs'
  have hl := readerLowerWord_computableInPolyTime hs'
  have hinv := frontierModularInverse_computableInPolyTime.comp (hl.prod (snd encBits encBits))
  apply (bitsTakeWithInput (bitsAppend hinv ((bitsReplicate false).comp hw)) hw).of_enc_eq
  intro p
  rfl

open Cslib.AffineDisperser.Li in
theorem frontierReaderFieldInv_reflect (scale : List Bool → ℕ) (source x : List Bool) :
    frontierReaderFieldInv scale (source,x) =
      readerFieldEncode (scale source) (readerFieldDecode (scale source) x)⁻¹ := by
  let lower := readerLowerWord (scale source)
  let value := frontierModularInverse lower x
  have hw : lower.length = readerFieldDegree (scale source) := (readerLowerWord_spec _).1
  have hlen : value.length ≤ lower.length := by
    unfold value frontierModularInverse frontierGraphModularMul
    exact frontierRemainder_length_le _ _
  have hpad : frontierReaderFieldInv scale (source,x) = frontierReaderPad lower.length value := by
    simp only [frontierReaderFieldInv, frontierReaderPad, hw, lower, value]
  rw [hpad, ← readerFieldEncode_decode _ _ ((frontierReaderPad_length _ _).trans hw)]
  congr 1
  change AdjoinRoot.mk (modulus lower) (decode (frontierReaderPad lower.length value)) = _
  rw [frontierReaderPad_decode lower.length value hlen, frontierModularInverse_pow]
  let a := readerFieldDecode (scale source) x
  have hwidth : 2 ≤ lower.length := by
    rw [hw]
    have hp := readerFieldDegree_pos (scale source)
    unfold readerFieldDegree at hp ⊢
    omega
  have hcard : 2 < 2 ^ lower.length :=
    (show 2 < 2^2 by decide).trans_le (Nat.pow_le_pow_right (by decide) hwidth)
  have hinv : a ^ (2 ^ lower.length - 2) = a⁻¹ := by
    by_cases ha : a = 0
    · simp only [ha, zero_pow (by omega : 2^lower.length-2 ≠ 0), inv_zero]
    · apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, show 2^lower.length-2+1 = 2^lower.length-1 by omega,
        hw, ← readerField_card]
      exact FiniteField.pow_card_sub_one_eq_one a ha
  exact hinv

theorem readerFieldDecode_lowBits_injective (b n : ℕ) (hn : n ≤ 2^(readerFieldDegree b)) :
    Function.Injective (fun i : Fin n => readerFieldDecode b
      (Cslib.BitString.lowBits (readerFieldDegree b) i.val)) := by
  intro i j h
  apply Fin.ext
  have hwords := congrArg (readerFieldEncode b) h
  rw [readerFieldEncode_decode b _ (Cslib.BitString.length_lowBits _ _),
    readerFieldEncode_decode b _ (Cslib.BitString.length_lowBits _ _)] at hwords
  have hv := congrArg Cslib.BitString.lsbValue hwords
  rwa [Cslib.BitString.lsbValue_lowBits (i.isLt.trans_le hn),
    Cslib.BitString.lsbValue_lowBits (j.isLt.trans_le hn)] at hv

end PCP.MRTwoQuery

