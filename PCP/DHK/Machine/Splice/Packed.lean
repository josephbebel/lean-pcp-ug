import PCP.DHK.Machine.Encoding
import UniqueGames.DKKMS.WirePair

/-!
# Packed modular composition of prime-field circuit decoders

This file implements the string-level evaluator from the algorithmic clause of the Composition
Theorem of Dinur–Harsha–Kindler (modular composition of algebraic PCP decoders).  The evaluator
`packedModularComposeGenerate` decodes the outer first-order tuple, forms the inner statement
from the outer arithmetic descriptions, decodes the inner tuple, and serializes the three-family
splice performed by `modularCompose.generate`.

## Main results

* `packedModularComposeGenerate_eq_stages`: the evaluator is the composite of an outer call, an
  inner call and a final splice, each a fixed string map.
* `splicePrimeFieldGeneratedTuple_length_le`: an affine bound on the length of the serialized
  splice.
* `packedModularComposeGenerate_eq_modularCompose_generate`: on component generators that
  implement the two circuit decoders, the evaluator outputs the serialization of
  `modularCompose.generate`.
-/

namespace PCP.DHK
namespace Encoding

open PCP.BGHSV05 UniqueGames.DKKMS

/-! ### Circuit decoders -/

/--
An algebraic PCP decoder whose first-order descriptions are prime-field arithmetic circuits.
Predicate circuits accept when they evaluate to zero; function circuits return their field
evaluation.
-/
structure PrimeFieldCircuitDecoder
    (Stmt Message Rand DecodedIndex : Type*)
    (p answerWidth projectionCount outputCount : ℕ) where
  generate : Stmt → Rand → DecodedIndex →
    PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount
  validMessage : Stmt → Message → Prop

namespace PrimeFieldCircuitDecoder

/-- The algebraic PCP decoder (`AlgebraicPCPDecoder`) obtained by evaluating the circuits of a
`PrimeFieldCircuitDecoder`. -/
def toAlgebraicPCPDecoder
    {Stmt Message Rand DecodedIndex : Type*}
    {p answerWidth projectionCount outputCount : ℕ} [NeZero p]
    (D : PrimeFieldCircuitDecoder Stmt Message Rand DecodedIndex
      p answerWidth projectionCount outputCount) :
    AlgebraicPCPDecoder Stmt Message Rand DecodedIndex (List Bool)
      (Fin projectionCount) (List Bool) (Fin answerWidth → ZMod p) (ZMod p)
      (Fin outputCount) where
  PredicateDescription := AlgCircuit (ZMod p) answerWidth
  FunctionDescription := AlgCircuit (ZMod p) answerWidth
  generate := D.generate
  evalPredicate := fun circuit answer => circuit.eval answer = 0
  evalFunction := fun circuit answer => circuit.eval answer
  validMessage := D.validMessage

@[simp] theorem toAlgebraicPCPDecoder_generate
    {Stmt Message Rand DecodedIndex : Type*}
    {p answerWidth projectionCount outputCount : ℕ} [NeZero p]
    (D : PrimeFieldCircuitDecoder Stmt Message Rand DecodedIndex
      p answerWidth projectionCount outputCount)
    (x : Stmt) (R : Rand) (j : DecodedIndex) :
    D.toAlgebraicPCPDecoder.generate x R j = D.generate x R j := rfl

end PrimeFieldCircuitDecoder

/-! ### Packed inputs and the inner statement -/

/-- The five binary inputs used by one invocation of the composed decoder. -/
structure PackedModularGenerateInput where
  statement : List Bool
  outerRand : List Bool
  outerIndex : List Bool
  innerRand : List Bool
  innerIndex : List Bool
  deriving DecidableEq

/-- Encode the input to one component decoder. -/
def encodeDecoderGenerateInput
    (statement rand decodedIndex : List Bool) : List Bool :=
  wirePair statement (wirePair rand decodedIndex)

/-- Encode the five composed-decoder inputs by right-associated wire pairs. -/
def encodeModularGenerateInput (input : PackedModularGenerateInput) : List Bool :=
  wirePair input.statement
    (wirePair input.outerRand
      (wirePair input.outerIndex
        (wirePair input.innerRand input.innerIndex)))

/-- Decode exactly the five composed-decoder input words. -/
def decodeModularGenerateInput (bits : List Bool) : Option PackedModularGenerateInput :=
  match decodeWirePair? bits with
  | none => none
  | some (statement, rest₁) =>
      match decodeWirePair? rest₁ with
      | none => none
      | some (outerRand, rest₂) =>
          match decodeWirePair? rest₂ with
          | none => none
          | some (outerIndex, rest₃) =>
              match decodeWirePair? rest₃ with
              | none => none
              | some (innerRand, innerIndex) =>
                  some { statement, outerRand, outerIndex, innerRand, innerIndex }

@[simp] theorem decodeModularGenerateInput_encode (input : PackedModularGenerateInput) :
    decodeModularGenerateInput (encodeModularGenerateInput input) = some input := by
  simp [decodeModularGenerateInput, encodeModularGenerateInput]

/-- Successful decoding characterizes the canonical five-word encoding exactly. -/
theorem eq_encodeModularGenerateInput_of_decode_eq_some
    {bits : List Bool} {input : PackedModularGenerateInput}
    (hdecode : decodeModularGenerateInput bits = some input) :
    bits = encodeModularGenerateInput input := by
  cases h₀ : decodeWirePair? bits with
  | none => simp [decodeModularGenerateInput, h₀] at hdecode
  | some outer =>
      obtain ⟨statement, rest₁⟩ := outer
      cases h₁ : decodeWirePair? rest₁ with
      | none => simp [decodeModularGenerateInput, h₀, h₁] at hdecode
      | some second =>
          obtain ⟨outerRand, rest₂⟩ := second
          cases h₂ : decodeWirePair? rest₂ with
          | none => simp [decodeModularGenerateInput, h₀, h₁, h₂] at hdecode
          | some third =>
              obtain ⟨outerIndex, rest₃⟩ := third
              cases h₃ : decodeWirePair? rest₃ with
              | none => simp [decodeModularGenerateInput, h₀, h₁, h₂, h₃] at hdecode
              | some fourth =>
                  obtain ⟨innerRand, innerIndex⟩ := fourth
                  have hbits := eq_wirePair_of_decodeWirePair h₀
                  have hrest₁ := eq_wirePair_of_decodeWirePair h₁
                  have hrest₂ := eq_wirePair_of_decodeWirePair h₂
                  have hrest₃ := eq_wirePair_of_decodeWirePair h₃
                  simp [decodeModularGenerateInput, h₀, h₁, h₂, h₃] at hdecode
                  subst input
                  rw [hbits, hrest₁, hrest₂, hrest₃]
                  rfl

@[simp] theorem encodeDecoderGenerateInput_length
    (statement rand decodedIndex : List Bool) :
    (encodeDecoderGenerateInput statement rand decodedIndex).length =
      2 * statement.length + 2 + (2 * rand.length + 2 + decodedIndex.length) := by
  simp [encodeDecoderGenerateInput]

@[simp] theorem encodeModularGenerateInput_length (input : PackedModularGenerateInput) :
    (encodeModularGenerateInput input).length =
      2 * input.statement.length + 2 +
      (2 * input.outerRand.length + 2 +
      (2 * input.outerIndex.length + 2 +
      (2 * input.innerRand.length + 2 + input.innerIndex.length))) := by
  simp [encodeModularGenerateInput]

/--
The paper's inner statement `(phi_outer,g_outer,f_outer)`: precisely the outer arithmetic
descriptions, without either family of outer query words.
-/
def encodePrimeFieldInnerStatement
    {p answerWidth projectionCount outputCount : ℕ} (fieldBits : ℕ)
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) : List Bool :=
  wirePair (encodeAlgCircuit fieldBits tuple.predicateDescription)
    (encodeFinAlgCircuits fieldBits projectionCount tuple.projectDescription ++
      encodeFinAlgCircuits fieldBits outputCount tuple.outputDescription)

/-- Form the inner statement directly from the opaque circuit words of a structural tuple. -/
def encodePrimeFieldInnerStatementWords
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) : List Bool :=
  wirePair tuple.predicateWord
    (encodeFinWords projectionCount tuple.projectWord
      (encodeFinWords outputCount tuple.outputWord []))

/-- Canonical typed and opaque-word inner statements have exactly the same bits. -/
theorem encodePrimeFieldInnerStatement_eq_words
    {p fieldBits answerWidth projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) :
    encodePrimeFieldInnerStatement fieldBits tuple =
      encodePrimeFieldInnerStatementWords (primeFieldGeneratedTupleWords fieldBits tuple) := by
  unfold encodePrimeFieldInnerStatement encodePrimeFieldInnerStatementWords
    primeFieldGeneratedTupleWords
  rw [encodeFinAlgCircuits_eq_encodeFinWords, encodeFinAlgCircuits_eq_encodeFinWords]
  rw [encodeFinWords_append]
  simp

/-- Exact bit length of the inner statement passed to the inner decoder. -/
def encodePrimeFieldInnerStatementLength
    {p answerWidth projectionCount outputCount : ℕ} (fieldBits : ℕ)
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) : ℕ :=
  (2 * encodeAlgCircuitLength fieldBits tuple.predicateDescription + 2) +
    encodeFinAlgCircuitsLength fieldBits projectionCount tuple.projectDescription +
    encodeFinAlgCircuitsLength fieldBits outputCount tuple.outputDescription

theorem encodePrimeFieldInnerStatement_length
    {p fieldBits answerWidth projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) :
    (encodePrimeFieldInnerStatement fieldBits tuple).length =
      encodePrimeFieldInnerStatementLength fieldBits tuple := by
  simp [encodePrimeFieldInnerStatement, encodePrimeFieldInnerStatementLength,
    encodeAlgCircuit_length, encodeFinAlgCircuits_length]
  omega

/-- The proposition that the main query, every projection query, and the encodings of the
predicate circuit and of every projection and output circuit of a generated tuple all have bit
length at most `bound`. -/
def PrimeFieldGeneratedTupleComponentLengthLE
    {p answerWidth projectionCount outputCount : ℕ} (fieldBits bound : ℕ)
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) : Prop :=
  tuple.mainQuery.length ≤ bound ∧
    (∀ i, (tuple.projectionQuery i).length ≤ bound) ∧
    encodeAlgCircuitLength fieldBits tuple.predicateDescription ≤ bound ∧
    (∀ i, encodeAlgCircuitLength fieldBits (tuple.projectDescription i) ≤ bound) ∧
    (∀ o, encodeAlgCircuitLength fieldBits (tuple.outputDescription o) ≤ bound)

theorem encodeFinWordsLength_le
    {count bound : ℕ} (words : Fin count → List Bool)
    (hwords : ∀ i, (words i).length ≤ bound) :
    encodeFinWordsLength count words ≤ count * (2 * bound + 2) := by
  induction count with
  | zero => simp [encodeFinWordsLength]
  | succ count ih =>
      simp only [encodeFinWordsLength]
      have hhead := hwords (0 : Fin (count + 1))
      have htail : ∀ i : Fin count, (words i.succ).length ≤ bound := fun i => hwords i.succ
      have := ih (fun i => words i.succ) htail
      simp [Nat.add_mul]
      omega

theorem encodeFinAlgCircuitsLength_le
    {p fieldBits n count bound : ℕ}
    (circuits : Fin count → AlgCircuit (ZMod p) n)
    (hcircuits : ∀ i, encodeAlgCircuitLength fieldBits (circuits i) ≤ bound) :
    encodeFinAlgCircuitsLength fieldBits count circuits ≤ count * (2 * bound + 2) := by
  induction count with
  | zero => simp [encodeFinAlgCircuitsLength]
  | succ count ih =>
      simp only [encodeFinAlgCircuitsLength]
      have hhead := hcircuits (0 : Fin (count + 1))
      have htail : ∀ i : Fin count,
          encodeAlgCircuitLength fieldBits (circuits i.succ) ≤ bound :=
        fun i => hcircuits i.succ
      have := ih (fun i => circuits i.succ) htail
      simp [Nat.add_mul]
      omega

theorem encodePrimeFieldInnerStatementLength_le
    {p fieldBits answerWidth projectionCount outputCount bound : ℕ}
    {tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount}
    (htuple : PrimeFieldGeneratedTupleComponentLengthLE fieldBits bound tuple) :
    encodePrimeFieldInnerStatementLength fieldBits tuple ≤
      (1 + projectionCount + outputCount) * (2 * bound + 2) := by
  rcases htuple with ⟨_, _, hpredicate, hproject, houtput⟩
  unfold encodePrimeFieldInnerStatementLength
  have hprojects := encodeFinAlgCircuitsLength_le tuple.projectDescription hproject
  have houtputs := encodeFinAlgCircuitsLength_le tuple.outputDescription houtput
  simp [Nat.add_mul]
  omega

/-! ### Query and slot encodings -/

/-- Canonical enumeration of inner, consistency, and outer projection slots. -/
def modularProjectionFinEquiv (innerProjectionCount outerProjectionCount : ℕ) :
    Fin (innerProjectionCount + (1 + outerProjectionCount)) ≃
      ModularProjectionIndex (Fin innerProjectionCount) (Fin outerProjectionCount) :=
  finSumFinEquiv.symm |>.trans
    (Equiv.sumCongr (Equiv.refl _)
      (finSumFinEquiv.symm |>.trans
        (Equiv.sumCongr finOneEquiv (Equiv.refl _))))

/-- Encode the composed large-prover query `(R_outer,j_outer,q_inner)`. -/
def encodeModularMainQuery
    (query : ModularMainQuery (List Bool) (List Bool) (List Bool)) : List Bool :=
  wirePair query.1 (wirePair query.2.1 query.2.2)

@[simp] theorem encodeModularMainQuery_length
    (query : ModularMainQuery (List Bool) (List Bool) (List Bool)) :
    (encodeModularMainQuery query).length =
      2 * query.1.length + 2 + (2 * query.2.1.length + 2 + query.2.2.length) := by
  simp [encodeModularMainQuery]

/-- Encode the three tagged projection-query families of modular composition. -/
def encodeModularProjectionQuery
    (query : ModularProjectionQuery (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool)) : List Bool :=
  match query with
  | Sum.inl innerQuery =>
      wirePair (PCP.HPS.QuadEq.unaryBits 0)
        (wirePair innerQuery.1
          (wirePair innerQuery.2.1 innerQuery.2.2))
  | Sum.inr (Sum.inl consistencyQuery) =>
      wirePair (PCP.HPS.QuadEq.unaryBits 1)
        (wirePair consistencyQuery.1 consistencyQuery.2)
  | Sum.inr (Sum.inr outerQuery) =>
      wirePair (PCP.HPS.QuadEq.unaryBits 2) outerQuery

/-- Every tagged composed projection query is linearly bounded by its three word payloads. -/
theorem encodeModularProjectionQuery_length_le
    (query : ModularProjectionQuery (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool))
    {bound : ℕ}
    (hquery :
      match query with
      | Sum.inl innerQuery =>
          innerQuery.1.length ≤ bound ∧ innerQuery.2.1.length ≤ bound ∧
            innerQuery.2.2.length ≤ bound
      | Sum.inr (Sum.inl consistencyQuery) =>
          consistencyQuery.1.length ≤ bound ∧ consistencyQuery.2.length ≤ bound
      | Sum.inr (Sum.inr outerQuery) => outerQuery.length ≤ bound) :
    (encodeModularProjectionQuery query).length ≤ 5 * bound + 8 := by
  rcases query with innerQuery | consistencyOrOuter
  · rcases hquery with ⟨h₁, h₂, h₃⟩
    simp [encodeModularProjectionQuery, PCP.HPS.QuadEq.unaryBits]
    omega
  · rcases consistencyOrOuter with consistencyQuery | outerQuery
    · rcases hquery with ⟨h₁, h₂⟩
      simp [encodeModularProjectionQuery, PCP.HPS.QuadEq.unaryBits]
      omega
    · simp [encodeModularProjectionQuery, PCP.HPS.QuadEq.unaryBits] at hquery ⊢
      omega

/--
Convert a structured `modularCompose` result to the finite-slot tuple
(`PrimeFieldGeneratedTuple`) serialized by `encodePrimeFieldGeneratedTuple`: queries are encoded
as words and the sum-indexed projection slots are enumerated by `modularProjectionFinEquiv`.
-/
def packModularGeneratedTuple
    {p innerAnswerWidth innerProjectionCount outerProjectionCount outerOutputCount : ℕ}
    (tuple : AlgebraicPCPGeneratedTuple
      (ModularMainQuery (List Bool) (List Bool) (List Bool))
      (ModularProjectionIndex (Fin innerProjectionCount) (Fin outerProjectionCount))
      (ModularProjectionQuery (List Bool) (List Bool) (List Bool)
        (List Bool) (List Bool) (List Bool))
      (AlgCircuit (ZMod p) innerAnswerWidth)
      (AlgCircuit (ZMod p) innerAnswerWidth) (Fin outerOutputCount)) :
    PrimeFieldGeneratedTuple p innerAnswerWidth
      (innerProjectionCount + (1 + outerProjectionCount)) outerOutputCount where
  mainQuery := encodeModularMainQuery tuple.mainQuery
  projectionQuery := fun i =>
    encodeModularProjectionQuery
      (tuple.projectionQuery (modularProjectionFinEquiv _ _ i))
  predicateDescription := tuple.predicateDescription
  projectDescription := fun i =>
    tuple.projectDescription (modularProjectionFinEquiv _ _ i)
  outputDescription := tuple.outputDescription

/-! ### The exact tuple splice -/

/--
The string-facing splice of an outer and inner generated tuple.  This is `modularCompose.generate`
with its structured query types encoded and its sum-indexed projection family enumerated by `Fin`.
-/
def splicePrimeFieldGeneratedTuple
    {p outerAnswerWidth innerAnswerWidth outerProjectionCount innerProjectionCount
      outerOutputCount innerOutputCount : ℕ}
    (outerRand outerIndex innerIndex : List Bool)
    (outerTuple : PrimeFieldGeneratedTuple p outerAnswerWidth
      outerProjectionCount outerOutputCount)
    (innerTuple : PrimeFieldGeneratedTuple p innerAnswerWidth
      innerProjectionCount innerOutputCount)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount) :
    PrimeFieldGeneratedTuple p innerAnswerWidth
      (innerProjectionCount + (1 + outerProjectionCount)) outerOutputCount :=
  packModularGeneratedTuple
    { mainQuery := (outerRand, (outerIndex, innerTuple.mainQuery))
      projectionQuery := fun index =>
        match index with
        | Sum.inl iInner =>
            Sum.inl (outerRand, (outerIndex, innerTuple.projectionQuery iInner))
        | Sum.inr (Sum.inl _) =>
            Sum.inr (Sum.inl (outerTuple.mainQuery, innerIndex))
        | Sum.inr (Sum.inr iOuter) =>
            Sum.inr (Sum.inr (outerTuple.projectionQuery iOuter))
      predicateDescription := innerTuple.predicateDescription
      projectDescription := fun index =>
        match index with
        | Sum.inl iInner => innerTuple.projectDescription iInner
        | Sum.inr (Sum.inl _) => innerTuple.outputDescription consistencySlot
        | Sum.inr (Sum.inr iOuter) =>
            innerTuple.outputDescription (outerProjectionSlot iOuter)
      outputDescription := fun o => innerTuple.outputDescription (outerOutputSlot o) }

/-- The same splice performed directly on opaque encoded query and circuit words. -/
def splicePrimeFieldGeneratedTupleWords
    {outerProjectionCount innerProjectionCount outerOutputCount innerOutputCount : ℕ}
    (outerRand outerIndex innerIndex : List Bool)
    (outerTuple : PrimeFieldGeneratedTupleWords outerProjectionCount outerOutputCount)
    (innerTuple : PrimeFieldGeneratedTupleWords innerProjectionCount innerOutputCount)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount) :
    PrimeFieldGeneratedTupleWords
      (innerProjectionCount + (1 + outerProjectionCount)) outerOutputCount where
  mainQuery := encodeModularMainQuery (outerRand, (outerIndex, innerTuple.mainQuery))
  projectionQuery := fun i =>
    encodeModularProjectionQuery
      (match modularProjectionFinEquiv innerProjectionCount outerProjectionCount i with
      | Sum.inl iInner =>
          Sum.inl (outerRand, (outerIndex, innerTuple.projectionQuery iInner))
      | Sum.inr (Sum.inl _) =>
          Sum.inr (Sum.inl (outerTuple.mainQuery, innerIndex))
      | Sum.inr (Sum.inr iOuter) =>
          Sum.inr (Sum.inr (outerTuple.projectionQuery iOuter)))
  predicateWord := innerTuple.predicateWord
  projectWord := fun i =>
    match modularProjectionFinEquiv innerProjectionCount outerProjectionCount i with
    | Sum.inl iInner => innerTuple.projectWord iInner
    | Sum.inr (Sum.inl _) => innerTuple.outputWord consistencySlot
    | Sum.inr (Sum.inr iOuter) => innerTuple.outputWord (outerProjectionSlot iOuter)
  outputWord := fun o => innerTuple.outputWord (outerOutputSlot o)

/-- Forgetting syntax commutes exactly with the modular tuple splice. -/
theorem primeFieldGeneratedTupleWords_splice
    {p fieldBits outerAnswerWidth innerAnswerWidth outerProjectionCount
      innerProjectionCount outerOutputCount innerOutputCount : ℕ}
    (outerRand outerIndex innerIndex : List Bool)
    (outerTuple : PrimeFieldGeneratedTuple p outerAnswerWidth
      outerProjectionCount outerOutputCount)
    (innerTuple : PrimeFieldGeneratedTuple p innerAnswerWidth
      innerProjectionCount innerOutputCount)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount) :
    primeFieldGeneratedTupleWords fieldBits
        (splicePrimeFieldGeneratedTuple outerRand outerIndex innerIndex outerTuple innerTuple
          consistencySlot outerProjectionSlot outerOutputSlot) =
      splicePrimeFieldGeneratedTupleWords outerRand outerIndex innerIndex
        (primeFieldGeneratedTupleWords fieldBits outerTuple)
        (primeFieldGeneratedTupleWords fieldBits innerTuple)
        consistencySlot outerProjectionSlot outerOutputSlot := by
  unfold primeFieldGeneratedTupleWords splicePrimeFieldGeneratedTuple
    splicePrimeFieldGeneratedTupleWords packModularGeneratedTuple
  congr 1; try { funext i; simp }
  funext i
  generalize hindex :
    modularProjectionFinEquiv innerProjectionCount outerProjectionCount i = index
  simp [hindex]
  rcases index with iInner | consistencyOrOuter
  · rfl
  · rcases consistencyOrOuter with consistency | iOuter <;> rfl

/-- The opaque-word splice serializes to the exact canonical typed splice. -/
theorem encodePrimeFieldGeneratedTuple_splice_eq_words
    {p fieldBits outerAnswerWidth innerAnswerWidth outerProjectionCount
      innerProjectionCount outerOutputCount innerOutputCount : ℕ}
    (outerRand outerIndex innerIndex : List Bool)
    (outerTuple : PrimeFieldGeneratedTuple p outerAnswerWidth
      outerProjectionCount outerOutputCount)
    (innerTuple : PrimeFieldGeneratedTuple p innerAnswerWidth
      innerProjectionCount innerOutputCount)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount) :
    encodePrimeFieldGeneratedTuple fieldBits
        (splicePrimeFieldGeneratedTuple outerRand outerIndex innerIndex outerTuple innerTuple
          consistencySlot outerProjectionSlot outerOutputSlot) =
      encodePrimeFieldGeneratedTupleWords
        (splicePrimeFieldGeneratedTupleWords outerRand outerIndex innerIndex
          (primeFieldGeneratedTupleWords fieldBits outerTuple)
          (primeFieldGeneratedTupleWords fieldBits innerTuple)
          consistencySlot outerProjectionSlot outerOutputSlot) := by
  rw [encodePrimeFieldGeneratedTuple_eq_words, primeFieldGeneratedTupleWords_splice]

/--
An affine bit-length majorant for the tuple splice.  The variable part is the common component
bound; the coefficients count the tagged queries and circuit slots emitted by
`splicePrimeFieldGeneratedTuple`.
-/
def splicePrimeFieldGeneratedTupleLengthBound
    (innerProjectionCount outerProjectionCount outerOutputCount bound : ℕ) : ℕ :=
  let projectionCount := innerProjectionCount + (1 + outerProjectionCount)
  (12 + 20 * projectionCount + 2 * outerOutputCount) +
    (12 + 12 * projectionCount + 2 * outerOutputCount) * bound

/-- The affine majorant `splicePrimeFieldGeneratedTupleLengthBound` as a `Polynomial ℕ`, the form
used by Complexitylib's polynomial bounds. -/
noncomputable def splicePrimeFieldGeneratedTupleLengthPolynomial
    (innerProjectionCount outerProjectionCount outerOutputCount : ℕ) : Polynomial ℕ :=
  let projectionCount := innerProjectionCount + (1 + outerProjectionCount)
  Polynomial.C (12 + 20 * projectionCount + 2 * outerOutputCount) +
    Polynomial.C (12 + 12 * projectionCount + 2 * outerOutputCount) * Polynomial.X

@[simp] theorem splicePrimeFieldGeneratedTupleLengthPolynomial_eval
    (innerProjectionCount outerProjectionCount outerOutputCount bound : ℕ) :
    (splicePrimeFieldGeneratedTupleLengthPolynomial innerProjectionCount outerProjectionCount
      outerOutputCount).eval bound =
      splicePrimeFieldGeneratedTupleLengthBound innerProjectionCount outerProjectionCount
        outerOutputCount bound := by
  simp [splicePrimeFieldGeneratedTupleLengthPolynomial,
    splicePrimeFieldGeneratedTupleLengthBound]

/-- The serialized splice has bit length at most `splicePrimeFieldGeneratedTupleLengthBound`. -/
theorem splicePrimeFieldGeneratedTuple_length_le
    {p fieldBits outerAnswerWidth innerAnswerWidth outerProjectionCount
      innerProjectionCount outerOutputCount innerOutputCount bound : ℕ}
    (outerRand outerIndex innerIndex : List Bool)
    (outerTuple : PrimeFieldGeneratedTuple p outerAnswerWidth
      outerProjectionCount outerOutputCount)
    (innerTuple : PrimeFieldGeneratedTuple p innerAnswerWidth
      innerProjectionCount innerOutputCount)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (hOuterRand : outerRand.length ≤ bound)
    (hOuterIndex : outerIndex.length ≤ bound)
    (hInnerIndex : innerIndex.length ≤ bound)
    (hOuterTuple : PrimeFieldGeneratedTupleComponentLengthLE fieldBits bound outerTuple)
    (hInnerTuple : PrimeFieldGeneratedTupleComponentLengthLE fieldBits bound innerTuple) :
    (encodePrimeFieldGeneratedTuple fieldBits
      (splicePrimeFieldGeneratedTuple outerRand outerIndex innerIndex outerTuple innerTuple
        consistencySlot outerProjectionSlot outerOutputSlot)).length ≤
      splicePrimeFieldGeneratedTupleLengthBound innerProjectionCount outerProjectionCount
        outerOutputCount bound := by
  rcases hOuterTuple with
    ⟨hOuterMain, hOuterProjection, _hOuterPredicate, _hOuterProject, _hOuterOutput⟩
  rcases hInnerTuple with
    ⟨hInnerMain, hInnerProjection, hInnerPredicate, hInnerProject, hInnerOutput⟩
  let tuple := splicePrimeFieldGeneratedTuple outerRand outerIndex innerIndex outerTuple innerTuple
    consistencySlot outerProjectionSlot outerOutputSlot
  have hmain : tuple.mainQuery.length ≤ 5 * bound + 4 := by
    simp [tuple, splicePrimeFieldGeneratedTuple, packModularGeneratedTuple,
      encodeModularMainQuery]
    omega
  have hprojection : ∀ i, (tuple.projectionQuery i).length ≤ 5 * bound + 8 := by
    intro i
    simp only [tuple, splicePrimeFieldGeneratedTuple, packModularGeneratedTuple]
    apply encodeModularProjectionQuery_length_le
    generalize modularProjectionFinEquiv innerProjectionCount outerProjectionCount i = index
    rcases index with iInner | consistencyOrOuter
    · exact ⟨hOuterRand, hOuterIndex, hInnerProjection iInner⟩
    · rcases consistencyOrOuter with consistency | iOuter
      · exact ⟨hOuterMain, hInnerIndex⟩
      · exact hOuterProjection iOuter
  have hpredicate :
      encodeAlgCircuitLength fieldBits tuple.predicateDescription ≤ bound := by
    exact hInnerPredicate
  have hproject : ∀ i, encodeAlgCircuitLength fieldBits (tuple.projectDescription i) ≤ bound := by
    intro i
    simp only [tuple, splicePrimeFieldGeneratedTuple, packModularGeneratedTuple]
    generalize modularProjectionFinEquiv innerProjectionCount outerProjectionCount i = index
    rcases index with iInner | consistencyOrOuter
    · exact hInnerProject iInner
    · rcases consistencyOrOuter with consistency | iOuter
      · exact hInnerOutput consistencySlot
      · exact hInnerOutput (outerProjectionSlot iOuter)
  have houtput : ∀ o, encodeAlgCircuitLength fieldBits (tuple.outputDescription o) ≤ bound := by
    intro o
    exact hInnerOutput (outerOutputSlot o)
  rw [encodePrimeFieldGeneratedTuple_length]
  unfold encodePrimeFieldGeneratedTupleLength
  have hwords := encodeFinWordsLength_le tuple.projectionQuery hprojection
  have hprojects := encodeFinAlgCircuitsLength_le tuple.projectDescription hproject
  have houtputs := encodeFinAlgCircuitsLength_le tuple.outputDescription houtput
  simp [splicePrimeFieldGeneratedTupleLengthBound, Nat.add_mul, Nat.mul_add] at hwords ⊢
  nlinarith

/-! ### The packed evaluator -/

/-- Parse the five-word input and prepare the outer decoder's packed call. -/
def packedModularOuterCallInput (bits : List Bool) : List Bool :=
  match decodeModularGenerateInput bits with
  | none => []
  | some input =>
      encodeDecoderGenerateInput input.statement input.outerRand input.outerIndex

/--
From `pair outerResult originalInput`, validate the outer result and prepare the inner decoder's
packed call.  The original five-word input supplies the retained inner randomness and index.
-/
def packedModularInnerCallInput
    (outerProjectionCount outerOutputCount : ℕ)
    (bits : List Bool) : List Bool :=
  match decodeWirePair? bits with
  | none => []
  | some (outerResult, originalInput) =>
      match decodeModularGenerateInput originalInput with
      | none => []
      | some input =>
          match decodePrimeFieldGeneratedTupleWords
              outerProjectionCount outerOutputCount outerResult with
          | some (outerTuple, []) =>
              encodeDecoderGenerateInput
                (encodePrimeFieldInnerStatementWords outerTuple)
                input.innerRand input.innerIndex
          | _ => []

/-- Retain the original input alongside the outer component call. -/
def packedModularOuterStage (outerPacked : List Bool → List Bool) (bits : List Bool) : List Bool :=
  wirePair (outerPacked (packedModularOuterCallInput bits)) bits

/-- Retain the outer-stage data alongside the inner component call. -/
def packedModularInnerStage
    (outerProjectionCount outerOutputCount : ℕ)
    (innerPacked : List Bool → List Bool) (bits : List Bool) : List Bool :=
  wirePair
    (innerPacked
      (packedModularInnerCallInput outerProjectionCount outerOutputCount bits))
    bits

/--
Validate `pair innerResult (pair outerResult originalInput)` and emit the serialized modular
splice.  This is the last of the three string maps whose composite is
`packedModularComposeGenerate`.
-/
def packedModularSpliceOutput
    (outerProjectionCount innerProjectionCount outerOutputCount innerOutputCount : ℕ)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (bits : List Bool) : List Bool :=
  match decodeWirePair? bits with
  | none => []
  | some (innerResult, outerStage) =>
      match decodeWirePair? outerStage with
      | none => []
      | some (outerResult, originalInput) =>
          match decodeModularGenerateInput originalInput with
          | none => []
          | some input =>
              match decodePrimeFieldGeneratedTupleWords
                  outerProjectionCount outerOutputCount outerResult with
              | some (outerTuple, []) =>
                  match decodePrimeFieldGeneratedTupleWords
                      innerProjectionCount innerOutputCount innerResult with
                  | some (innerTuple, []) =>
                      encodePrimeFieldGeneratedTupleWords
                        (splicePrimeFieldGeneratedTupleWords input.outerRand input.outerIndex
                          input.innerIndex outerTuple innerTuple consistencySlot
                          outerProjectionSlot outerOutputSlot)
                  | _ => []
              | _ => []

/--
Evaluate one packed modular-composition invocation.  Malformed input, a malformed component result,
or trailing garbage in either component result is rejected as the empty word.
-/
def packedModularComposeGenerate
    (outerProjectionCount innerProjectionCount outerOutputCount innerOutputCount : ℕ)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (outerPacked innerPacked : List Bool → List Bool) (bits : List Bool) : List Bool :=
  match decodeModularGenerateInput bits with
  | none => []
  | some input =>
      let outerResult := outerPacked
        (encodeDecoderGenerateInput input.statement input.outerRand input.outerIndex)
      match decodePrimeFieldGeneratedTupleWords
          outerProjectionCount outerOutputCount outerResult with
      | some (outerTuple, []) =>
          let innerStatement := encodePrimeFieldInnerStatementWords outerTuple
          let innerResult := innerPacked
            (encodeDecoderGenerateInput innerStatement input.innerRand input.innerIndex)
          match decodePrimeFieldGeneratedTupleWords
              innerProjectionCount innerOutputCount innerResult with
          | some (innerTuple, []) =>
              encodePrimeFieldGeneratedTupleWords
                (splicePrimeFieldGeneratedTupleWords input.outerRand input.outerIndex
                  input.innerIndex outerTuple innerTuple consistencySlot
                  outerProjectionSlot outerOutputSlot)
          | _ => []
      | _ => []

/--
The evaluator is the composite of three string maps: the outer stage (one outer call, retaining
the input), the inner stage (one inner call, retaining both), and the final splice.  The
equality holds on every input, malformed ones included.
-/
theorem packedModularComposeGenerate_eq_stages
    (outerProjectionCount innerProjectionCount outerOutputCount innerOutputCount : ℕ)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (outerPacked innerPacked : List Bool → List Bool) :
    packedModularComposeGenerate outerProjectionCount innerProjectionCount
        outerOutputCount innerOutputCount
        consistencySlot outerProjectionSlot outerOutputSlot outerPacked innerPacked =
      packedModularSpliceOutput outerProjectionCount innerProjectionCount
        outerOutputCount innerOutputCount
        consistencySlot outerProjectionSlot outerOutputSlot ∘
      packedModularInnerStage outerProjectionCount outerOutputCount innerPacked ∘
      packedModularOuterStage outerPacked := by
  funext bits
  simp only [Function.comp_apply]
  unfold packedModularComposeGenerate packedModularOuterStage packedModularInnerStage
    packedModularOuterCallInput packedModularInnerCallInput packedModularSpliceOutput
  cases hinput : decodeModularGenerateInput bits with
  | none => simp [hinput]
  | some input =>
      simp only [hinput, decodeWirePair?_wirePair]
      cases houter : decodePrimeFieldGeneratedTupleWords outerProjectionCount outerOutputCount
          (outerPacked
            (encodeDecoderGenerateInput input.statement input.outerRand input.outerIndex)) with
      | none => simp
      | some outerDecoded =>
          rcases outerDecoded with ⟨outerTuple, outerSuffix⟩
          cases outerSuffix with
          | cons head tail => simp
          | nil => simp

/-- If the outer and inner packed generators return the canonical encodings of `outerTuple` and
`innerTuple` on their respective calls, the packed evaluator on the encoded five-word input
returns the encoding of `splicePrimeFieldGeneratedTuple` of the two tuples. -/
theorem packedModularComposeGenerate_encode
    {p fieldBits outerAnswerWidth innerAnswerWidth outerProjectionCount
      innerProjectionCount outerOutputCount innerOutputCount : ℕ}
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (outerPacked innerPacked : List Bool → List Bool)
    (input : PackedModularGenerateInput)
    (outerTuple : PrimeFieldGeneratedTuple p outerAnswerWidth
      outerProjectionCount outerOutputCount)
    (innerTuple : PrimeFieldGeneratedTuple p innerAnswerWidth
      innerProjectionCount innerOutputCount)
    (hOuter : outerPacked
      (encodeDecoderGenerateInput input.statement input.outerRand input.outerIndex) =
        encodePrimeFieldGeneratedTuple fieldBits outerTuple)
    (hInner : innerPacked
      (encodeDecoderGenerateInput
        (encodePrimeFieldInnerStatement fieldBits outerTuple)
        input.innerRand input.innerIndex) =
        encodePrimeFieldGeneratedTuple fieldBits innerTuple) :
    packedModularComposeGenerate outerProjectionCount innerProjectionCount
        outerOutputCount innerOutputCount
        consistencySlot outerProjectionSlot outerOutputSlot outerPacked innerPacked
        (encodeModularGenerateInput input) =
      encodePrimeFieldGeneratedTuple fieldBits
        (splicePrimeFieldGeneratedTuple input.outerRand input.outerIndex input.innerIndex
          outerTuple innerTuple consistencySlot outerProjectionSlot outerOutputSlot) := by
  unfold packedModularComposeGenerate
  rw [decodeModularGenerateInput_encode]
  simp only
  rw [hOuter]
  have hOuterDecode := decodePrimeFieldGeneratedTupleWords_encode_typed
    (fieldBits := fieldBits) outerTuple []
  simp only [List.append_nil] at hOuterDecode
  rw [hOuterDecode]
  simp only
  have hInnerWords :
      innerPacked
          (encodeDecoderGenerateInput
            (encodePrimeFieldInnerStatementWords
              (primeFieldGeneratedTupleWords fieldBits outerTuple))
            input.innerRand input.innerIndex) =
        encodePrimeFieldGeneratedTuple fieldBits innerTuple := by
    rw [← encodePrimeFieldInnerStatement_eq_words]
    exact hInner
  rw [hInnerWords]
  have hInnerDecode := decodePrimeFieldGeneratedTupleWords_encode_typed
    (fieldBits := fieldBits) innerTuple []
  simp only [List.append_nil] at hInnerDecode
  rw [hInnerDecode]
  rw [encodePrimeFieldGeneratedTuple_splice_eq_words]

/-! ### Identification with `modularCompose.generate` -/

/-- The inner statement generated from the outer decoder's first-order result. -/
def primeFieldInnerStatementOfOuter
    {OuterMessage : Type*}
    {p outerAnswerWidth outerProjectionCount outerOutputCount : ℕ}
    (fieldBits : ℕ)
    (outer : PrimeFieldCircuitDecoder (List Bool) OuterMessage (List Bool) (List Bool)
      p outerAnswerWidth outerProjectionCount outerOutputCount)
    (x outerRand outerIndex : List Bool) : List Bool :=
  encodePrimeFieldInnerStatement fieldBits (outer.generate x outerRand outerIndex)

/--
Packing the semantic constructor's generated tuple is definitionally the string-facing splice.
This is the exact correspondence between the algorithm and `modularCompose.generate`.
-/
theorem pack_modularCompose_generate_eq_splice
    {OuterMessage : Type*}
    {p fieldBits outerAnswerWidth innerAnswerWidth outerProjectionCount
      innerProjectionCount outerOutputCount innerOutputCount : ℕ} [NeZero p]
    (outer : PrimeFieldCircuitDecoder (List Bool) OuterMessage (List Bool) (List Bool)
      p outerAnswerWidth outerProjectionCount outerOutputCount)
    (inner : PrimeFieldCircuitDecoder (List Bool) (Fin outerAnswerWidth → ZMod p)
      (List Bool) (List Bool) p innerAnswerWidth innerProjectionCount innerOutputCount)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (x outerRand outerIndex innerRand innerIndex : List Bool) :
    packModularGeneratedTuple
        ((modularCompose outer.toAlgebraicPCPDecoder inner.toAlgebraicPCPDecoder
          (primeFieldInnerStatementOfOuter fieldBits outer) consistencySlot
          outerProjectionSlot outerOutputSlot).generate
            x (outerRand, (innerRand, innerIndex)) outerIndex) =
      splicePrimeFieldGeneratedTuple outerRand outerIndex innerIndex
        (outer.generate x outerRand outerIndex)
        (inner.generate
          (primeFieldInnerStatementOfOuter fieldBits outer x outerRand outerIndex)
          innerRand innerIndex)
        consistencySlot outerProjectionSlot outerOutputSlot := by
  unfold splicePrimeFieldGeneratedTuple
  apply congrArg packModularGeneratedTuple
  simp [modularCompose, PrimeFieldCircuitDecoder.toAlgebraicPCPDecoder,
    primeFieldInnerStatementOfOuter, AlgebraicPCPDecoder.mainQuery,
    AlgebraicPCPDecoder.projectionQuery]
  constructor
  · funext index
    cases index with
    | inl iInner => rfl
    | inr rest =>
        cases rest <;> rfl
  · funext index
    cases index with
    | inl iInner => rfl
    | inr rest =>
        cases rest <;> rfl

/--
End-to-end correctness of the packed evaluator: component packed generators that implement the
two circuit decoders compose to the serialized result of `modularCompose.generate`.
-/
theorem packedModularComposeGenerate_eq_modularCompose_generate
    {OuterMessage : Type*}
    {p fieldBits outerAnswerWidth innerAnswerWidth outerProjectionCount
      innerProjectionCount outerOutputCount innerOutputCount : ℕ} [NeZero p]
    (outer : PrimeFieldCircuitDecoder (List Bool) OuterMessage (List Bool) (List Bool)
      p outerAnswerWidth outerProjectionCount outerOutputCount)
    (inner : PrimeFieldCircuitDecoder (List Bool) (Fin outerAnswerWidth → ZMod p)
      (List Bool) (List Bool) p innerAnswerWidth innerProjectionCount innerOutputCount)
    (consistencySlot : Fin innerOutputCount)
    (outerProjectionSlot : Fin outerProjectionCount → Fin innerOutputCount)
    (outerOutputSlot : Fin outerOutputCount → Fin innerOutputCount)
    (outerPacked innerPacked : List Bool → List Bool)
    (hOuterPacked : ∀ x outerRand outerIndex,
      outerPacked (encodeDecoderGenerateInput x outerRand outerIndex) =
        encodePrimeFieldGeneratedTuple fieldBits
          (outer.generate x outerRand outerIndex))
    (hInnerPacked : ∀ innerStatement innerRand innerIndex,
      innerPacked (encodeDecoderGenerateInput innerStatement innerRand innerIndex) =
        encodePrimeFieldGeneratedTuple fieldBits
          (inner.generate innerStatement innerRand innerIndex))
    (input : PackedModularGenerateInput) :
    packedModularComposeGenerate outerProjectionCount innerProjectionCount
        outerOutputCount innerOutputCount
        consistencySlot outerProjectionSlot outerOutputSlot outerPacked innerPacked
        (encodeModularGenerateInput input) =
      encodePrimeFieldGeneratedTuple fieldBits
        (packModularGeneratedTuple
          ((modularCompose outer.toAlgebraicPCPDecoder inner.toAlgebraicPCPDecoder
            (primeFieldInnerStatementOfOuter fieldBits outer) consistencySlot
            outerProjectionSlot outerOutputSlot).generate
              input.statement
              (input.outerRand, (input.innerRand, input.innerIndex))
              input.outerIndex)) := by
  rw [pack_modularCompose_generate_eq_splice]
  exact packedModularComposeGenerate_encode consistencySlot outerProjectionSlot
    outerOutputSlot outerPacked innerPacked input
    (outer.generate input.statement input.outerRand input.outerIndex)
    (inner.generate
      (primeFieldInnerStatementOfOuter fieldBits outer input.statement
        input.outerRand input.outerIndex)
      input.innerRand input.innerIndex)
    (hOuterPacked input.statement input.outerRand input.outerIndex)
    (hInnerPacked
      (primeFieldInnerStatementOfOuter fieldBits outer input.statement
        input.outerRand input.outerIndex)
      input.innerRand input.innerIndex)

end Encoding
end PCP.DHK
