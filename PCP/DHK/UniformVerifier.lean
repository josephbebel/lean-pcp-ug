import CslibFrontier.Computability.Complexity.Classes.NP
import PCP.DHK.VerifierEncoding
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Defs
import Mathlib.Data.Nat.Log
import PCP.DHK.RepetitionEncoding
import Probability.Events.ProductConditioning

/-!
# Uniform PCP verifiers

A finite-alphabet PCP verifier with polynomial-time query and predicate machines.
The module gives its random-tape counting semantics, acceptance probability, and
polynomial resource bounds, including a constructor from executable query and predicate data.
-/

namespace PCP.DHK

namespace Encoding

@[simp] theorem length_randomTape {r : ℕ} (R : Fin r → Bool) :
    (randomTape R).length = r := by
  simp [randomTape]

@[simp] theorem length_queryInput {r : ℕ} (x : List Bool) (R : Fin r → Bool) :
    (queryInput x R).length = 2 * x.length + 1 + r := by
  simp [queryInput]

@[simp] theorem length_predicateInput {r q alphabetBits : ℕ}
    (x : List Bool) (R : Fin r → Bool)
    (answers : Fin q → Fin alphabetBits → Bool) :
    (predicateInput x R answers).length =
      2 * x.length + 1 + r + q * (2 * alphabetBits + 1) := by
  simp [predicateInput, Function.comp_def]
  omega

end Encoding

/-- A deterministic machine produces `output` on `input` within `T` steps. -/
def ProducesInTime {workTapes : ℕ} {State : Type}
    (machine : Turing.MultiTapeTM workTapes Bool State)
    (input output : List Bool) (T : ℕ) : Prop :=
  machine.Computes input output ∧ machine.RunsInTime input T

/--
An operational PCP verifier with a finite alphabet that may vary with input length.

The fixed query and predicate machines provide uniformity across all lengths. Their correctness
fields tie the combinatorial functions `queries` and `accept` to actual machine executions, while
`runtime_polynomial` states the polynomial-time requirement in Definition 1.1 of the paper.
-/
structure MainPCPVerifier where
  Alphabet : ℕ → Type
  fintypeAlphabet : ∀ n, Fintype (Alphabet n)
  nonemptyAlphabet : ∀ n, Nonempty (Alphabet n)
  alphabetBits : ℕ → ℕ
  encodeAlphabet : ∀ n, Alphabet n → Fin (alphabetBits n) → Bool
  encodeAlphabet_injective : ∀ n, Function.Injective (encodeAlphabet n)
  randomBits : ℕ → ℕ
  queryCount : ℕ → ℕ
  proofLen : ℕ → ℕ
  queries : (x : List Bool) → (Fin (randomBits x.length) → Bool) →
    Fin (queryCount x.length) → Fin (proofLen x.length)
  accept : (x : List Bool) → (Fin (randomBits x.length) → Bool) →
    (Fin (queryCount x.length) → Alphabet x.length) → Bool
  queryMachineTapes : ℕ
  queryMachineState : Type
  queryMachineFinite : Finite queryMachineState
  queryMachine : Turing.MultiTapeTM queryMachineTapes Bool queryMachineState
  predicateMachineTapes : ℕ
  predicateMachineState : Type
  predicateMachineFinite : Finite predicateMachineState
  predicateMachine : Turing.MultiTapeTM predicateMachineTapes Bool predicateMachineState
  runtime : ℕ → ℕ
  runtime_pos : ∀ n, 0 < runtime n
  runtime_polynomial : Cslib.PolynomiallyBounded runtime
  queryMachine_correct : ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool),
    ProducesInTime queryMachine
      (Encoding.queryInput x R)
      (Encoding.finVector (queries x R))
      (runtime x.length)
  predicateMachine_correct :
    ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool)
      (answers : Fin (queryCount x.length) → Alphabet x.length),
      ProducesInTime predicateMachine
        (Encoding.predicateInput x R
          (fun i => encodeAlphabet x.length (answers i)))
        [accept x R answers]
        (runtime x.length)

namespace MainPCPVerifier
open Probability

/-- The proof answers read by `V` on one random string. -/
def localAnswers (V : MainPCPVerifier) (x : List Bool)
    (proof : Fin (V.proofLen x.length) → V.Alphabet x.length)
    (R : Fin (V.randomBits x.length) → Bool) :
    Fin (V.queryCount x.length) → V.Alphabet x.length :=
  fun i => proof (V.queries x R i)

/-- Number of random strings on which a fixed proof is accepted. -/
def acceptanceCount (V : MainPCPVerifier) (x : List Bool)
    (proof : Fin (V.proofLen x.length) → V.Alphabet x.length) : ℕ :=
  (Finset.univ.filter fun R => V.accept x R (V.localAnswers x proof R) = true).card

/-- Exact uniform acceptance probability of a fixed proof. -/
noncomputable def acceptanceProbability (V : MainPCPVerifier) (x : List Bool)
    (proof : Fin (V.proofLen x.length) → V.Alphabet x.length) : ℝ :=
  (V.acceptanceCount x proof : ℝ) / (2 ^ V.randomBits x.length : ℝ)

/-- The verifier's `r`-bit random-tape carrier has exactly `2^r` elements. -/
theorem card_randomTape (r : ℕ) :
    Fintype.card (Fin r → Bool) = 2 ^ r := by
  simp

/-- The operational acceptance ratio is the uniform event probability on random tapes. -/
theorem acceptanceProbability_eq_eventProb
    (V : MainPCPVerifier) (x : List Bool)
    (proof : Fin (V.proofLen x.length) → V.Alphabet x.length) :
    V.acceptanceProbability x proof =
      eventProb (fun R : Fin (V.randomBits x.length) → Bool =>
        V.accept x R (V.localAnswers x proof R) = true) := by
  unfold acceptanceProbability
  rw [eventProb_eq_filter_card_div]
  have hfilter :
      (Finset.univ.filter (fun R : Fin (V.randomBits x.length) → Bool =>
        V.accept x R (V.localAnswers x proof R) = true)) =
      (@Finset.filter _ (fun R : Fin (V.randomBits x.length) → Bool =>
        V.accept x R (V.localAnswers x proof R) = true)
        (Classical.decPred _) Finset.univ) := by
    ext R
    simp
  change
    ((Finset.univ.filter (fun R : Fin (V.randomBits x.length) → Bool =>
      V.accept x R (V.localAnswers x proof R) = true)).card : ℝ) /
        (2 ^ V.randomBits x.length : ℝ) =
      ((@Finset.filter _ (fun R : Fin (V.randomBits x.length) → Bool =>
        V.accept x R (V.localAnswers x proof R) = true)
        (Classical.decPred _) Finset.univ).card : ℝ) /
        (Fintype.card (Fin (V.randomBits x.length) → Bool) : ℝ)
  rw [hfilter]
  have hcard :
      (Fintype.card (Fin (V.randomBits x.length) → Bool) : ℝ) =
        (2 ^ V.randomBits x.length : ℝ) := by
    norm_num [MainPCPVerifier.card_randomTape]
  rw [hcard]

/-- The alphabet of `V` at length `n` has at most `2 ^ V.alphabetBits n` elements, since its
encoding is injective. This bound is used for the alphabet-size clause of the main theorem; it
does not assume that the alphabet is a `Fin` type. -/
theorem alphabet_card_le_pow (V : MainPCPVerifier) (n : ℕ) :
    @Fintype.card (V.Alphabet n) (V.fintypeAlphabet n) ≤
      2 ^ V.alphabetBits n := by
  have hcard :
      @Fintype.card (V.Alphabet n) (V.fintypeAlphabet n) ≤
        Fintype.card (Fin (V.alphabetBits n) → Bool) :=
    @Fintype.card_le_of_injective (V.Alphabet n)
      (Fin (V.alphabetBits n) → Bool)
      (V.fintypeAlphabet n) inferInstance
      (V.encodeAlphabet n) (V.encodeAlphabet_injective n)
  calc
    @Fintype.card (V.Alphabet n) (V.fintypeAlphabet n) ≤
        Fintype.card (Fin (V.alphabetBits n) → Bool) := hcard
    _ = 2 ^ V.alphabetBits n := by simp

/-- Polynomial bounds on the randomness, the query count and the alphabet width give a single
polynomial `inputSize` bounding the lengths of both the query-machine input `queryInput x R` and
the predicate-machine input `predicateInput x R answers` in terms of `|x|`, as `ofFP` requires. -/
theorem exists_inputSize_of_polynomial_bounds
    (randomBits queryCount alphabetBits : ℕ → ℕ)
    (randomBitsBound queryCountBound alphabetBitsBound : Polynomial ℕ)
    (hrandomBits : ∀ n, randomBits n ≤ randomBitsBound.eval n)
    (hqueryCount : ∀ n, queryCount n ≤ queryCountBound.eval n)
    (halphabetBits : ∀ n, alphabetBits n ≤ alphabetBitsBound.eval n) :
    ∃ inputSize : Polynomial ℕ,
      (∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool),
        (Encoding.queryInput x R).length ≤ inputSize.eval x.length) ∧
      (∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool)
        (answers : Fin (queryCount x.length) → Fin (alphabetBits x.length) → Bool),
        (Encoding.predicateInput x R answers).length ≤ inputSize.eval x.length) := by
  let inputSize : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + randomBitsBound +
      queryCountBound * (Polynomial.C 2 * alphabetBitsBound + Polynomial.C 1)
  refine ⟨inputSize, ?_, ?_⟩
  · intro x R
    rw [Encoding.length_queryInput]
    dsimp [inputSize]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have hr := hrandomBits x.length
    omega
  · intro x R answers
    rw [Encoding.length_predicateInput]
    dsimp [inputSize]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have hr := hrandomBits x.length
    have hq := hqueryCount x.length
    have ha := halphabetBits x.length
    have hfactor : 2 * alphabetBits x.length + 1 ≤
        2 * alphabetBitsBound.eval x.length + 1 := by omega
    have hprod : queryCount x.length * (2 * alphabetBits x.length + 1) ≤
        queryCountBound.eval x.length *
          (2 * alphabetBitsBound.eval x.length + 1) :=
      Nat.mul_le_mul hq hfactor
    have hmain :
        2 * x.length + 1 + randomBits x.length +
            queryCount x.length * (2 * alphabetBits x.length + 1) ≤
          2 * x.length + 1 + randomBitsBound.eval x.length +
            queryCountBound.eval x.length *
              (2 * alphabetBitsBound.eval x.length + 1) := by
      omega
    simpa [inputSize, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] using hmain

/--
The `MainPCPVerifier` whose query and predicate machines are obtained from two `FP` functions
computing the query vector and the acceptance bit.

The single polynomial `inputSize` bounds both machine inputs in terms of the statement length.
Frontier's computability witnesses supply the fixed machines. Composing their polynomial
time bounds with `inputSize` and adding one
gives a positive shared runtime.
-/
noncomputable def ofFP
    (Alphabet : ℕ → Type)
    (fintypeAlphabet : ∀ n, Fintype (Alphabet n))
    (nonemptyAlphabet : ∀ n, Nonempty (Alphabet n))
    (alphabetBits randomBits queryCount proofLen : ℕ → ℕ)
    (encodeAlphabet : ∀ n, Alphabet n → Fin (alphabetBits n) → Bool)
    (encodeAlphabet_injective : ∀ n, Function.Injective (encodeAlphabet n))
    (queries : (x : List Bool) → (Fin (randomBits x.length) → Bool) →
      Fin (queryCount x.length) → Fin (proofLen x.length))
    (accept : (x : List Bool) → (Fin (randomBits x.length) → Bool) →
      (Fin (queryCount x.length) → Alphabet x.length) → Bool)
    (queryOutput predicateOutput : List Bool → List Bool)
    (hqueryOutput : ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool),
      queryOutput (Encoding.queryInput x R) = Encoding.finVector (queries x R))
    (hpredicateOutput :
      ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool)
        (answers : Fin (queryCount x.length) → Alphabet x.length),
        predicateOutput
            (Encoding.predicateInput x R
              (fun i => encodeAlphabet x.length (answers i))) =
          [accept x R answers])
    (hqueryFP : Turing.MultiTapeTM.ComputableInPolyTime queryOutput
      (Function.Embedding.refl _) (Function.Embedding.refl _))
    (hpredicateFP : Turing.MultiTapeTM.ComputableInPolyTime predicateOutput
      (Function.Embedding.refl _) (Function.Embedding.refl _))
    (inputSize : Polynomial ℕ)
    (hqueryInputSize :
      ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool),
        (Encoding.queryInput x R).length ≤ inputSize.eval x.length)
    (hpredicateInputSize :
      ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool)
        (answers : Fin (queryCount x.length) → Alphabet x.length),
        (Encoding.predicateInput x R
          (fun i => encodeAlphabet x.length (answers i))).length ≤
            inputSize.eval x.length) :
    MainPCPVerifier := by
  apply Classical.choice
  obtain ⟨qt, qs, hqt, _, qk, Q, hQ, qm, hqm⟩ := hqueryFP
  obtain ⟨pt, ps, hpt, _, pk, P, hP, pm, hpm⟩ := hpredicateFP
  obtain ⟨qc, qd, hq⟩ := Cslib.polynomiallyBounded_iff_le.mp hqt
  obtain ⟨pc, pd, hp⟩ := Cslib.polynomiallyBounded_iff_le.mp hpt
  let runtimePolynomial :=
    Polynomial.C qc * (inputSize + 1)^qd + Polynomial.C pc * (inputSize + 1)^pd + Polynomial.C 1
  have bound (c d : ℕ) {m n : ℕ} (h : m ≤ inputSize.eval n) :
      c * (m + 1)^d ≤ c * (inputSize.eval n + 1)^d :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) d)
  refine ⟨{
    Alphabet := Alphabet
    fintypeAlphabet := fintypeAlphabet
    nonemptyAlphabet := nonemptyAlphabet
    alphabetBits := alphabetBits
    encodeAlphabet := encodeAlphabet
    encodeAlphabet_injective := encodeAlphabet_injective
    randomBits := randomBits
    queryCount := queryCount
    proofLen := proofLen
    queries := queries
    accept := accept
    queryMachineTapes := qk
    queryMachineState := Q
    queryMachineFinite := hQ
    queryMachine := qm
    predicateMachineTapes := pk
    predicateMachineState := P
    predicateMachineFinite := hP
    predicateMachine := pm
    runtime := runtimePolynomial.eval
    runtime_pos := fun n => by simp [runtimePolynomial]
    runtime_polynomial := Cslib.PolynomiallyBounded.polynomial_eval runtimePolynomial
    queryMachine_correct := ?_
    predicateMachine_correct := ?_ }⟩
  · intro x R
    let input := Encoding.queryInput x R
    have hrun := hqm input
    refine ⟨?_, hrun.2.1.mono ?_⟩
    · exact (hqueryOutput x R) ▸ hrun.1
    · exact (hq input.length).trans ((bound qc qd (hqueryInputSize x R)).trans (by
        simp [runtimePolynomial]
        omega))
  · intro x R answers
    let input := Encoding.predicateInput x R (fun i => encodeAlphabet x.length (answers i))
    have hrun := hpm input
    refine ⟨?_, hrun.2.1.mono ?_⟩
    · exact (hpredicateOutput x R answers) ▸ hrun.1
    · exact (hp input.length).trans ((bound pc pd (hpredicateInputSize x R answers)).trans (by
        simp [runtimePolynomial]
        omega))

/-- `ofFP` with the canonical alphabet encoding: the alphabet width is the binary width of the
alphabet's cardinality, and the encoding is `Encoding.canonicalAlphabetEncoding`. The caller
supplies only the query and predicate functions, their `FP` membership and the input-size
bounds. -/
noncomputable def ofFP_canonicalAlphabet
    (Alphabet : ℕ → Type)
    (fintypeAlphabet : ∀ n, Fintype (Alphabet n))
    (nonemptyAlphabet : ∀ n, Nonempty (Alphabet n))
    (randomBits queryCount proofLen : ℕ → ℕ)
    (queries : (x : List Bool) → (Fin (randomBits x.length) → Bool) →
      Fin (queryCount x.length) → Fin (proofLen x.length))
    (accept : (x : List Bool) → (Fin (randomBits x.length) → Bool) →
      (Fin (queryCount x.length) → Alphabet x.length) → Bool)
    (queryOutput predicateOutput : List Bool → List Bool)
    (hqueryOutput : ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool),
      queryOutput (Encoding.queryInput x R) = Encoding.finVector (queries x R))
    (hpredicateOutput :
      ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool)
        (answers : Fin (queryCount x.length) → Alphabet x.length),
        predicateOutput
            (Encoding.predicateInput x R
              (fun i => @Encoding.canonicalAlphabetEncoding (Alphabet x.length)
                (fintypeAlphabet x.length) (answers i))) =
          [accept x R answers])
    (hqueryFP : Turing.MultiTapeTM.ComputableInPolyTime queryOutput
      (Function.Embedding.refl _) (Function.Embedding.refl _))
    (hpredicateFP : Turing.MultiTapeTM.ComputableInPolyTime predicateOutput
      (Function.Embedding.refl _) (Function.Embedding.refl _))
    (inputSize : Polynomial ℕ)
    (hqueryInputSize :
      ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool),
        (Encoding.queryInput x R).length ≤ inputSize.eval x.length)
    (hpredicateInputSize :
      ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool)
        (answers : Fin (queryCount x.length) → Alphabet x.length),
        (Encoding.predicateInput x R
          (fun i => @Encoding.canonicalAlphabetEncoding (Alphabet x.length)
            (fintypeAlphabet x.length) (answers i))).length ≤
            inputSize.eval x.length) :
    MainPCPVerifier := by
  let alphabetBits : ℕ → ℕ :=
    fun n => Encoding.finWidth (@Fintype.card (Alphabet n) (fintypeAlphabet n))
  let encodeAlphabet : ∀ n, Alphabet n → Fin (alphabetBits n) → Bool :=
    fun n => @Encoding.canonicalAlphabetEncoding (Alphabet n) (fintypeAlphabet n)
  have hencode : ∀ n, Function.Injective (encodeAlphabet n) := by
    intro n
    exact @Encoding.canonicalAlphabetEncoding_injective (Alphabet n)
      (fintypeAlphabet n)
  exact ofFP Alphabet fintypeAlphabet nonemptyAlphabet alphabetBits randomBits queryCount proofLen
    encodeAlphabet hencode queries accept queryOutput predicateOutput hqueryOutput hpredicateOutput
    hqueryFP hpredicateFP inputSize hqueryInputSize hpredicateInputSize

/-- `ofFP_canonicalAlphabet` with the input-size polynomial derived (by
`exists_inputSize_of_polynomial_bounds`) from polynomial bounds on the randomness, the query count
and the alphabet width. -/
noncomputable def ofFP_canonicalAlphabet_of_polynomial_bounds
    (Alphabet : ℕ → Type)
    (fintypeAlphabet : ∀ n, Fintype (Alphabet n))
    (nonemptyAlphabet : ∀ n, Nonempty (Alphabet n))
    (randomBits queryCount proofLen : ℕ → ℕ)
    (queries : (x : List Bool) → (Fin (randomBits x.length) → Bool) →
      Fin (queryCount x.length) → Fin (proofLen x.length))
    (accept : (x : List Bool) → (Fin (randomBits x.length) → Bool) →
      (Fin (queryCount x.length) → Alphabet x.length) → Bool)
    (queryOutput predicateOutput : List Bool → List Bool)
    (hqueryOutput : ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool),
      queryOutput (Encoding.queryInput x R) = Encoding.finVector (queries x R))
    (hpredicateOutput :
      ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool)
        (answers : Fin (queryCount x.length) → Alphabet x.length),
        predicateOutput
            (Encoding.predicateInput x R
              (fun i => @Encoding.canonicalAlphabetEncoding (Alphabet x.length)
                (fintypeAlphabet x.length) (answers i))) =
          [accept x R answers])
    (hqueryFP : Turing.MultiTapeTM.ComputableInPolyTime queryOutput
      (Function.Embedding.refl _) (Function.Embedding.refl _))
    (hpredicateFP : Turing.MultiTapeTM.ComputableInPolyTime predicateOutput
      (Function.Embedding.refl _) (Function.Embedding.refl _))
    (randomBitsBound queryCountBound alphabetBitsBound : Polynomial ℕ)
    (hrandomBits : ∀ n, randomBits n ≤ randomBitsBound.eval n)
    (hqueryCount : ∀ n, queryCount n ≤ queryCountBound.eval n)
    (halphabetBits :
      ∀ n,
        Encoding.finWidth
            (@Fintype.card (Alphabet n) (fintypeAlphabet n)) ≤ alphabetBitsBound.eval n) :
    MainPCPVerifier := by
  have hsize :
      ∃ inputSize : Polynomial ℕ,
        (∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool),
          (Encoding.queryInput x R).length ≤ inputSize.eval x.length) ∧
        (∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool)
          (answers : Fin (queryCount x.length) → Fin
            (Encoding.finWidth (@Fintype.card (Alphabet x.length) (fintypeAlphabet x.length))) → Bool),
          (Encoding.predicateInput x R answers).length ≤ inputSize.eval x.length) :=
    exists_inputSize_of_polynomial_bounds
      randomBits queryCount
      (fun n => Encoding.finWidth
        (@Fintype.card (Alphabet n) (fintypeAlphabet n)))
      randomBitsBound queryCountBound alphabetBitsBound
      hrandomBits hqueryCount halphabetBits
  let inputSize := Classical.choose hsize
  have hqueryInputSize := (Classical.choose_spec hsize).1
  have hpredicateInputSize := (Classical.choose_spec hsize).2
  exact ofFP_canonicalAlphabet
    Alphabet fintypeAlphabet nonemptyAlphabet randomBits queryCount proofLen
    queries accept queryOutput predicateOutput hqueryOutput hpredicateOutput
    hqueryFP hpredicateFP inputSize hqueryInputSize (by
      intro x R answers
      exact hpredicateInputSize x R
        (fun i => @Encoding.canonicalAlphabetEncoding (Alphabet x.length)
          (fintypeAlphabet x.length) (answers i)))

/-- Assemble a verifier whose proof locations are the addresses of generated query words.
Frontier compiles the query machine directly from the generator and width computation. -/
noncomputable def ofQueryWords
    (Alphabet : ℕ → Type)
    (fintypeAlphabet : ∀ n, Fintype (Alphabet n))
    (nonemptyAlphabet : ∀ n, Nonempty (Alphabet n))
    (randomBits queryCount addressWidth : ℕ → ℕ)
    (words : (x : List Bool) → (Fin (randomBits x.length) → Bool) →
      Fin (queryCount x.length) → List Bool)
    (generate : List Bool × List Bool → List (List Bool))
    (hgenerate : ∀ x R, generate (x, Encoding.randomTape R) = List.ofFn (words x R))
    (hgenerateTime : Turing.MultiTapeTM.ComputableInPolyTime generate
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBits))
    (hwidth : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : List Bool => addressWidth x.length)
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encUnary)
    (accept : (x : List Bool) → (Fin (randomBits x.length) → Bool) →
      (Fin (queryCount x.length) → Alphabet x.length) → Bool)
    (predicateOutput : List Bool → List Bool)
    (hpredicateOutput :
      ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool)
        (answers : Fin (queryCount x.length) → Alphabet x.length),
        predicateOutput (Encoding.predicateInput x R (fun i =>
          @Encoding.canonicalAlphabetEncoding _ (fintypeAlphabet x.length) (answers i))) =
          [accept x R answers])
    (hpredicateTime : Turing.MultiTapeTM.ComputableInPolyTime predicateOutput
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (inputSize : Polynomial ℕ)
    (hqueryInputSize : ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool),
      (Encoding.queryInput x R).length ≤ inputSize.eval x.length)
    (hpredicateInputSize :
      ∀ (x : List Bool) (R : Fin (randomBits x.length) → Bool)
        (answers : Fin (queryCount x.length) → Alphabet x.length),
        (Encoding.predicateInput x R (fun i =>
          @Encoding.canonicalAlphabetEncoding _ (fintypeAlphabet x.length) (answers i))).length ≤
          inputSize.eval x.length) :
    MainPCPVerifier :=
  ofFP_canonicalAlphabet Alphabet fintypeAlphabet nonemptyAlphabet randomBits queryCount
    (fun n => 2 ^ addressWidth n)
    (fun x R i => Encoding.queryWordAddress (addressWidth x.length) (words x R i))
    accept (Encoding.queryOutputOfWords (fun x => addressWidth x.length) generate)
    predicateOutput
    (fun x R => Encoding.queryOutputOfWords_eq_finVector _ generate x R _
      (hgenerate x R))
    hpredicateOutput
    (Encoding.queryOutputOfWords_computableInPolyTime hwidth hgenerateTime)
    hpredicateTime inputSize hqueryInputSize hpredicateInputSize

end MainPCPVerifier

/-- Regularized `log log n`, used only to state uniform finite-size bounds. -/
def logLogScale (n : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 2 (n + 2) + 1) + 1

end PCP.DHK
