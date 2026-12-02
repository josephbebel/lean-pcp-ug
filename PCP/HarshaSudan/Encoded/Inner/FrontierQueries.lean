import PCP.HarshaSudan.Encoded.FrontierBRows
import PCP.HarshaSudan.Encoded.Inner.FrontierAQuery
import PCP.HarshaSudan.Encoded.InnerDecision

namespace PCP.HarshaSudan

open UniqueGames.DKKMS

/-- The query of slot `slot` of the composed verifier on input `wirePair source tape`: the wirePair of its
proof address and its one-bit folding correction. The address of an A query (`Sum.inl i`) is tagged
with `[false]` and that of a B query (`Sum.inr k`) with `[true]`, so A and B addresses never
coincide. -/
def composedSourceQueryProgram {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (slot : Fin p ⊕ Fin 7) (bits : List Bool) : List Bool :=
  match slot with
  | .inl i =>
    let packet := frontierComposedAQuery width ruler question i bits
    wirePair (wirePair [false] (wirePairPrefix packet)) (wirePairSuffix packet)
  | .inr k =>
    let packet := BinaryPolynomial.frontierComposedBQuery p width ruler decision k bits
    wirePair (wirePair [true] (wirePairPrefix packet)) (wirePairSuffix packet)

/-- The concatenation of the `p + 7` folding corrections, in the slot order of `finSumFinEquiv`
(the `p` A queries, then the seven B queries). -/
def composedSourceCorrectionRowProgram {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (bits : List Bool) : List Bool :=
  (List.ofFn fun j : Fin (p+7) => wirePairSuffix
    (composedSourceQueryProgram width ruler question decision (finSumFinEquiv.symm j) bits)).flatten

/-- The accept bit of the composed verifier on input `wirePair source (wirePair tape answers)`: the
decision `EncodedInnerDecision.program` applied to the correction row computed from the source and
the tape, and to the answer bits. -/
def composedSourceInnerDecisionProgram {p : ℕ} (width : List Bool → ℕ)
    (ruler : List Bool → List Bool) (question : Fin p → List Bool → List Bool)
    (decision : List Bool → List Bool) (bits : List Bool) : List Bool :=
  EncodedInnerDecision.program p (wirePair
    (composedSourceCorrectionRowProgram width ruler question decision
      (wirePair (wirePairPrefix bits) (wirePairPrefix (wirePairSuffix bits)))) (wirePairSuffix (wirePairSuffix bits)))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem composedSourceQueryProgram_computableInPolyTime {p : ℕ} {width : List Bool → ℕ}
    {ruler : List Bool → List Bool} {question : Fin p → List Bool → List Bool}
    {decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hq : ∀ i, ComputableInPolyTime (question i) encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) (slot : Fin p ⊕ Fin 7) :
    ComputableInPolyTime (composedSourceQueryProgram width ruler question decision slot)
      encBits encBits := by
  have pack := wirePair_computableInPolyTime
  cases slot with
  | inl i =>
    have ha := frontierComposedAQuery_computableInPolyTime hw hr hq i
    apply (pack.comp ((pack.comp ((const [false]).prod
      (wirePairPrefix_computableInPolyTime.comp ha))).prod
      (wirePairSuffix_computableInPolyTime.comp ha))).of_enc_eq
    intro bits
    simp only [composedSourceQueryProgram, Function.comp_def]
  | inr k =>
    have hb := BinaryPolynomial.frontierComposedBQuery_computableInPolyTime p hw hr hd k
    apply (pack.comp ((pack.comp ((const [true]).prod
      (wirePairPrefix_computableInPolyTime.comp hb))).prod
      (wirePairSuffix_computableInPolyTime.comp hb))).of_enc_eq
    intro bits
    simp only [composedSourceQueryProgram, Function.comp_def]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem composedSourceInnerDecisionProgram_computableInPolyTime {p : ℕ} {width : List Bool → ℕ}
    {ruler : List Bool → List Bool} {question : Fin p → List Bool → List Bool}
    {decision : List Bool → List Bool}
    (hw : ComputableInPolyTime width encBits encUnary)
    (hr : ComputableInPolyTime ruler encBits encBits)
    (hq : ∀ i, ComputableInPolyTime (question i) encBits encBits)
    (hd : ComputableInPolyTime decision encBits encBits) :
    ComputableInPolyTime (composedSourceInnerDecisionProgram width ruler question decision)
      encBits encBits := by
  have hcat (n : ℕ) (f : Fin n → List Bool → List Bool)
      (hf : ∀ i, ComputableInPolyTime (f i) encBits encBits) :
      ComputableInPolyTime (fun bits => (List.ofFn fun i => f i bits).flatten) encBits encBits := by
    induction n with
    | zero => simpa only [List.ofFn_zero, List.flatten_nil] using
        (const (encIn := encBits) (encOut := encBits) [])
    | succ n ih =>
      apply (bitsAppend (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))).of_enc_eq
      intro bits
      simp only [List.ofFn_succ, List.flatten_cons]
  have hs := wirePairPrefix_computableInPolyTime
  have ht := wirePairSuffix_computableInPolyTime
  have pack := wirePair_computableInPolyTime
  have hrow := hcat (p+7) _ (fun j => ht.comp
    (composedSourceQueryProgram_computableInPolyTime hw hr hq hd (finSumFinEquiv.symm j)))
  have hinput := pack.comp ((hrow.comp (pack.comp (hs.prod (hs.comp ht)))).prod (ht.comp ht))
  apply ((EncodedInnerDecision.program_computableInPolyTime p).comp hinput).of_enc_eq
  intro bits
  simp only [composedSourceInnerDecisionProgram, composedSourceCorrectionRowProgram,
    Function.comp_def]

end PCP.HarshaSudan
