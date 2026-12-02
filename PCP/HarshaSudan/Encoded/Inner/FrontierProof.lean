import PCP.HarshaSudan.Encoded.Inner.FrontierQueries
import PCP.HarshaSudan.Encoded.Inner.FrontierRandomness
import PCP.HarshaSudan.Encoded.PrimeField.FrontierCodec
import PCP.HarshaSudan.Encoded.Proof.Compaction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace PCP.HarshaSudan.BinaryPolynomial

open UniqueGames.DKKMS
attribute [local irreducible] composedSourceQueryProgram composedSourceRandomnessProgram

/-- The query key of occurrence number `index`, on input `wirePair source 1^index`: writing
`index = (p + 7)·R + slot`, it is the key queried in slot `slot` on the random tape whose bits are
`R`. Enumerating `index < (p + 7)·2^r` lists every (tape, slot) occurrence. -/
def composedSourceOccurrenceProgram {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let index := (wirePairSuffix bits).length
  let r := (composedSourceRandomnessProgram p width ruler source).length
  let input := wirePair source (Cslib.BitString.lowBits r (index/(p+7)))
  (List.finRange (p+7)).foldr (fun slot acc =>
    if index%(p+7)=slot.val then wirePairPrefix
      (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm slot) input)
    else acc) []
attribute [local irreducible] composedSourceOccurrenceProgram
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem composedSourceOccurrenceProgram_computableInPolyTime {p : ℕ} {width : List Bool → ℕ}
    {ruler : List Bool → List Bool} {question : Fin p → List Bool → List Bool}
    {decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hq : ∀ i, ComputableInPolyTime (question i) encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) :
    ComputableInPolyTime (composedSourceOccurrenceProgram width ruler question decision)
      encBits encBits := by
  have hs := wirePairPrefix_computableInPolyTime
  have hi := length_bits.comp wirePairSuffix_computableInPolyTime
  have hlen := length_bits.comp ((composedSourceRandomnessProgram_computableInPolyTime p hw hr).comp hs)
  have htape := frontierLowBits_computableInPolyTime hlen (unary_to_binary.comp (unary_div' hi (const (p+7))))
  have hinput := wirePair_computableInPolyTime.comp (hs.prod htape)
  have hslot := unary_mod' hi (const (p+7))
  let input := fun bits : List Bool => wirePair (wirePairPrefix bits)
    (Cslib.BitString.lowBits (composedSourceRandomnessProgram p width ruler (wirePairPrefix bits)).length
      ((wirePairSuffix bits).length/(p+7)))
  let key := fun (slot : Fin (p+7)) bits => wirePairPrefix
    (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm slot) (input bits))
  have hkey (slot : Fin (p+7)) : ComputableInPolyTime (key slot) encBits encBits :=
    hs.comp ((composedSourceQueryProgram_computableInPolyTime hw hr hq hd
      (finSumFinEquiv.symm slot)).comp hinput)
  have hfold (slots : List (Fin (p+7))) : ComputableInPolyTime (fun bits => slots.foldr
      (fun slot acc => if (wirePairSuffix bits).length%(p+7)=slot.val then key slot bits else acc)
      []) encBits encBits := by
    induction slots with
    | nil => exact const []
    | cons slot slots ih =>
      apply (ComputableInPolyTime.ite (unary_eq' hslot (const slot.val)) (hkey slot) ih).of_enc_eq
      intro bits
      simp only [List.foldr_cons, Function.comp_def, decide_eq_true_eq]
  apply (hfold (List.finRange (p+7))).of_enc_eq
  intro bits
  simp only [composedSourceOccurrenceProgram, key, input]

/-- The length of the compact proof table: the number of distinct query keys among all
`(p + 7)·2^r` occurrences. -/
def composedSourceProofCountValue {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (source : List Bool) : ℕ :=
  let r := (composedSourceRandomnessProgram p width ruler source).length
  (proofKeyRepresentatives ((p+7)*2^r) (fun i =>
    composedSourceOccurrenceProgram width ruler question decision (wirePair source (List.replicate i true)))).card
/-- The address in the compact proof table of the key queried in slot `slot` on the random tape
`wirePairSuffix bits`: the rank of its first occurrence among the first occurrences of all keys. -/
def composedSourceAddressValue {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (slot : Fin (p+7)) (bits : List Bool) : ℕ :=
  let source := wirePairPrefix bits
  let r := (composedSourceRandomnessProgram p width ruler source).length
  proofKeyAddress ((p+7)*2^r) (fun i =>
    composedSourceOccurrenceProgram width ruler question decision (wirePair source (List.replicate i true)))
    (wirePairPrefix (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm slot) bits))
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem composedSourceProofCountValue_computableInPolyTime {p : ℕ} {width : List Bool → ℕ}
    {ruler : List Bool → List Bool} {question : Fin p → List Bool → List Bool}
    {decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (houter : ComputableInPolyTime (fun source => 2^(ruler source).length) encBits encUnary)
    (hq : ∀ i, ComputableInPolyTime (question i) encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) :
    ComputableInPolyTime (composedSourceProofCountValue width ruler question decision)
      encBits encUnary := by
  have hn := unary_mul' (const (p+7)) (composedSourceTapeCount_computableInPolyTime p hw houter)
  have hk := (composedSourceOccurrenceProgram_computableInPolyTime hw hr hq hd).comp
    (wirePair_computableInPolyTime.comp ((fst encBits encUnary).prod
      ((bitsReplicate true).comp (snd encBits encUnary))))
  let key := fun (source : List Bool) i =>
    composedSourceOccurrenceProgram width ruler question decision (wirePair source (List.replicate i true))
  have hk' : ComputableInPolyTime (fun x : List Bool × ℕ => key x.1 x.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encBits := by
    apply hk.of_enc_eq
    intro x
    simp only [key, Function.comp_def]
  exact proofKeyCount_computableInPolyTime (key := key) hn hk'

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem composedSourceAddressValue_computableInPolyTime {p : ℕ} {width : List Bool → ℕ}
    {ruler : List Bool → List Bool} {question : Fin p → List Bool → List Bool}
    {decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (houter : ComputableInPolyTime (fun source => 2^(ruler source).length) encBits encUnary)
    (hq : ∀ i, ComputableInPolyTime (question i) encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) (slot : Fin (p+7)) :
    ComputableInPolyTime (composedSourceAddressValue width ruler question decision slot)
      encBits encUnary := by
  have hs := wirePairPrefix_computableInPolyTime
  have hn := (unary_mul' (const (p+7)) (composedSourceTapeCount_computableInPolyTime p hw houter)).comp hs
  have hk := (composedSourceOccurrenceProgram_computableInPolyTime hw hr hq hd).comp
    (wirePair_computableInPolyTime.comp ((hs.comp (fst encBits encUnary)).prod
      ((bitsReplicate true).comp (snd encBits encUnary))))
  have ht := hs.comp (composedSourceQueryProgram_computableInPolyTime hw hr hq hd
    (finSumFinEquiv.symm slot))
  apply (proofKeyAddress_computableInPolyTime (key := fun bits i =>
    composedSourceOccurrenceProgram width ruler question decision
      (wirePair (wirePairPrefix bits) (List.replicate i true))) hn hk ht).of_enc_eq
  intro bits
  simp only [composedSourceAddressValue, Function.comp_def]

/-- On `wirePair source (wirePair R proof)`, the `p + 7` bits read from the compact proof table at the
addresses `composedSourceAddressValue` of the slots on random tape `R`. -/
def composedSourceProofAnswersProgram {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (bits : List Bool) : List Bool :=
  let source := wirePairPrefix bits
  let tape := wirePairPrefix (wirePairSuffix bits)
  let proof := wirePairSuffix (wirePairSuffix bits)
  (List.ofFn fun slot : Fin (p+7) => proofReadBlock 1
    (composedSourceAddressValue width ruler question decision slot (wirePair source tape)) proof).flatten

attribute [local irreducible] composedSourceAddressValue

theorem composedSourceProofAnswersProgram_length {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (bits : List Bool) :
    (composedSourceProofAnswersProgram width ruler question decision bits).length = p+7 := by
  simp only [composedSourceProofAnswersProgram,List.length_flatten,List.map_ofFn,
    Function.comp_def,proofReadBlock_length,List.ofFn_const,List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_one]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem composedSourceProofAnswersProgram_computableInPolyTime {p : ℕ} {width : List Bool → ℕ}
    {ruler : List Bool → List Bool} {question : Fin p → List Bool → List Bool}
    {decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (houter : ComputableInPolyTime (fun source => 2^(ruler source).length) encBits encUnary)
    (hq : ∀ i, ComputableInPolyTime (question i) encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) :
    ComputableInPolyTime (composedSourceProofAnswersProgram width ruler question decision)
      encBits encBits := by
  have hs := wirePairPrefix_computableInPolyTime
  have ht := wirePairSuffix_computableInPolyTime
  have hinput := wirePair_computableInPolyTime.comp (hs.prod (hs.comp ht))
  have hproof := ht.comp ht
  let read := fun (slot : Fin (p+7)) bits => proofReadBlock 1
    (composedSourceAddressValue width ruler question decision slot
      (wirePair (wirePairPrefix bits) (wirePairPrefix (wirePairSuffix bits)))) (wirePairSuffix (wirePairSuffix bits))
  have hread (slot : Fin (p+7)) : ComputableInPolyTime (read slot) encBits encBits := by
    have ha := (composedSourceAddressValue_computableInPolyTime hw hr houter hq hd slot).comp hinput
    have h := bitsTakeWithInput (bitsAppend (bitsDropWithInput hproof ha) (const [false])) (const 1)
    apply h.of_enc_eq
    intro bits
    simp only [read, proofReadBlock, Function.comp_def, Nat.mul_one, List.replicate_one]
  have hcat (slots : List (Fin (p+7))) :
      ComputableInPolyTime (fun bits => (slots.map fun i => read i bits).flatten) encBits encBits := by
    induction slots with
    | nil => exact const []
    | cons slot slots ih => exact bitsAppend (hread slot) ih
  apply (hcat (List.finRange (p+7))).of_enc_eq
  intro bits
  simp only [composedSourceProofAnswersProgram, List.ofFn_eq_map, read]

/-- The decision of the composed verifier with the compact proof: it applies
`composedSourceInnerDecisionProgram` to the bits read by `composedSourceProofAnswersProgram`. -/
def composedSourceProofDecisionProgram {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (bits : List Bool) : List Bool :=
  composedSourceInnerDecisionProgram width ruler question decision
    (wirePair (wirePairPrefix bits) (wirePair (wirePairPrefix (wirePairSuffix bits))
      (composedSourceProofAnswersProgram width ruler question decision bits)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem composedSourceProofDecisionProgram_computableInPolyTime {p : ℕ} {width : List Bool → ℕ}
    {ruler : List Bool → List Bool} {question : Fin p → List Bool → List Bool}
    {decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (houter : ComputableInPolyTime (fun source => 2^(ruler source).length) encBits encUnary)
    (hq : ∀ i, ComputableInPolyTime (question i) encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) :
    ComputableInPolyTime (composedSourceProofDecisionProgram width ruler question decision)
      encBits encBits := by
  have pack := wirePair_computableInPolyTime
  have hs := wirePairPrefix_computableInPolyTime
  have ht := hs.comp wirePairSuffix_computableInPolyTime
  have ha := composedSourceProofAnswersProgram_computableInPolyTime hw hr houter hq hd
  apply ((composedSourceInnerDecisionProgram_computableInPolyTime hw hr hq hd).comp
    (pack.comp (hs.prod (pack.comp (ht.prod ha))))).of_enc_eq
  intro bits
  simp only [composedSourceProofDecisionProgram, Function.comp_def]

end PCP.HarshaSudan.BinaryPolynomial
