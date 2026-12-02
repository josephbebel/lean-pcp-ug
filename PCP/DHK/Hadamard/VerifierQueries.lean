import PCP.DHK.Hadamard.VerifierEndpoint

/-!
# Query transcript of the folded Hadamard verifier

This file belongs to the formalization of the Hadamard-based decodable PCP of Dinur–Harsha–Kindler
(DHK), *Polynomially low error PCPs with polyloglog n queries via modular composition*. Proofs
there are encoded in the quadratic-function (QF) Hadamard code, the paper's "quadratic
Hadamard" encoding. Once the randomness of the folded line test is fixed, the verifier reads the
local linear function at four QF points: the multiplication-test points `u₁, u₂, u₃` (checking
`a(u₁) a(u₂) = a(u₃)`) and the initial-verifier point `z` (checking `a(z) + α₀ = 0`).

The file names these four points (`foldedConcreteQFQueryPoint`), defines acceptance and candidate
agreement for a tagged answer transcript on them, and shows that the transcript read off a local
view (`foldedConcreteQFQueryTranscriptOfView`, the paper's `Π|_q`) passes these checks exactly
when the view does. The two final theorems restate the full-verifier error bound of
`foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualLocalBadView` with the
local bad event phrased through such transcripts.
-/

namespace PCP.DHK
namespace Hadamard
open Codes.Hadamard Probability Codes

open scoped BigOperators

noncomputable section

/-- Tags for the four QF queries of the verifier: the three multiplication-test points `u₁`
(`mulLeft`), `u₂` (`mulRight`), `u₃` (`mulProduct`) and the initial-verifier point `z`
(`initial`). -/
inductive FoldedConcreteQFQuery where
  | mulLeft
  | mulRight
  | mulProduct
  | initial
  deriving DecidableEq

instance : Fintype FoldedConcreteQFQuery where
  elems := {.mulLeft, .mulRight, .mulProduct, .initial}
  complete x := by
    cases x <;> simp

/--
The point queried for each QF tag: the linear queries `linearQuery` for `u₁, u₂`, the product
query `productQuery` for `u₃`, and the initial-verifier query `qhQuery` for `z`, all mapped by
the coordinate equivalence `coord` into the ambient space `HadAmbient F m` of the linearity test.
-/
def foldedConcreteQFQueryPoint
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [Fintype Rand]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) :
    FoldedConcreteQFQuery → HadLintest.HadAmbient F m
  | .mulLeft => coord (linearQuery R.mul.1)
  | .mulRight => coord (linearQuery R.mul.2)
  | .mulProduct => coord (productQuery R.mul.1 R.mul.2)
  | .initial => coord (V.poly inst R.init).qhQuery

/--
Acceptance of a tagged QF answer transcript: the multiplication test `a(u₁) a(u₂) = a(u₃)` and
the initial-verifier test `α₀ + a(z) = 0`, where `α₀` is the constant term of the sampled
initial-verifier polynomial.
-/
def foldedConcreteQFQueryTranscriptAccepts
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [Fintype Rand]
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (answer : FoldedConcreteQFQuery → F) : Prop :=
  answer .mulLeft * answer .mulRight - answer .mulProduct = 0 ∧
    (V.poly inst R.init).constant + answer .initial = 0

/--
A tagged QF answer transcript agrees with the candidate `i` (a linear function on the ambient
space) at each of the four query points.
-/
def foldedConcreteQFQueryTranscriptMatchesCandidate
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (answer : FoldedConcreteQFQuery → F) : Prop :=
  ∀ q : FoldedConcreteQFQuery,
    answer q = i.1 (foldedConcreteQFQueryPoint coord V inst R q)

/--
A local view `view` realizes a tagged QF transcript when its value at each of the four query
points is the tagged answer.
-/
def foldedConcreteQFQueryTranscriptRealizesView
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [Fintype Rand]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (answer : FoldedConcreteQFQuery → F)
    (view : HadLintest.HadAmbient F m → F) : Prop :=
  ∀ q : FoldedConcreteQFQuery,
    view (foldedConcreteQFQueryPoint coord V inst R q) = answer q

/--
The tagged transcript obtained by evaluating a local view at the four QF query points of the
sample. This is the paper's local view `Π|_q` restricted to the QF queries.
-/
def foldedConcreteQFQueryTranscriptOfView
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [Fintype Rand]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (view : HadLintest.HadAmbient F m → F) :
    FoldedConcreteQFQuery → F :=
  fun q => view (foldedConcreteQFQueryPoint coord V inst R q)

/--
The transcript read off a local view is realized by that view (by definition).
-/
theorem foldedConcreteQFQueryTranscriptOfView_realizesView
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [Fintype Rand]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (view : HadLintest.HadAmbient F m → F) :
    foldedConcreteQFQueryTranscriptRealizesView coord V inst R
      (foldedConcreteQFQueryTranscriptOfView coord V inst R view) view := by
  intro q
  rfl

/--
If a local view realizes a tagged transcript that passes the multiplication and initial-verifier
tests, then the view passes the QF checks `foldedConcreteQFViewAccepts`.
-/
theorem foldedConcreteQFViewAccepts_of_queryTranscript
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [Fintype Rand]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (view : HadLintest.HadAmbient F m → F)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (answer : FoldedConcreteQFQuery → F)
    (hrealize :
      foldedConcreteQFQueryTranscriptRealizesView coord V inst R answer view)
    (haccept : foldedConcreteQFQueryTranscriptAccepts V inst R answer) :
    foldedConcreteQFViewAccepts coord view V inst R := by
  rcases haccept with ⟨hmul, hinit⟩
  constructor
  · have hleft : view (coord (linearQuery R.mul.1)) = answer .mulLeft := by
      simpa [foldedConcreteQFQueryPoint] using hrealize .mulLeft
    have hright : view (coord (linearQuery R.mul.2)) = answer .mulRight := by
      simpa [foldedConcreteQFQueryPoint] using hrealize .mulRight
    have hproduct :
        view (coord (productQuery R.mul.1 R.mul.2)) = answer .mulProduct := by
      simpa [foldedConcreteQFQueryPoint] using hrealize .mulProduct
    simpa [foldedConcreteQFViewMulCheck, hleft, hright, hproduct] using hmul
  · have hinitial :
        view (coord (V.poly inst R.init).qhQuery) = answer .initial := by
      simpa [foldedConcreteQFQueryPoint] using hrealize .initial
    simpa [foldedConcreteQFViewInitialCheck, hinitial] using hinit

/--
If a local view realizes a tagged transcript that agrees with a candidate at the four QF query
points, then the view agrees with that candidate in the sense of
`foldedConcreteCandidateMatchesQFView`.
-/
theorem foldedConcreteCandidateMatchesQFView_of_queryTranscript
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (view : HadLintest.HadAmbient F m → F)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (answer : FoldedConcreteQFQuery → F)
    (hrealize :
      foldedConcreteQFQueryTranscriptRealizesView coord V inst R answer view)
    (hmatch :
      foldedConcreteQFQueryTranscriptMatchesCandidate coord i V inst R answer) :
    foldedConcreteCandidateMatchesQFView coord i view V inst R := by
  have hpoint : ∀ q : FoldedConcreteQFQuery,
      view (foldedConcreteQFQueryPoint coord V inst R q) =
        i.1 (foldedConcreteQFQueryPoint coord V inst R q) := by
    intro q
    rw [hrealize q, hmatch q]
  constructor
  · exact ⟨by simpa [foldedConcreteQFQueryPoint] using hpoint .mulLeft,
      by simpa [foldedConcreteQFQueryPoint] using hpoint .mulRight,
      by simpa [foldedConcreteQFQueryPoint] using hpoint .mulProduct⟩
  · change view (coord (V.poly inst R.init).qhQuery) =
        i.1 (coord (V.poly inst R.init).qhQuery)
    exact hpoint .initial

/--
Local bad event for a candidate `i`, with the QF answers read off the local view: the linearity
test accepts `f`, `f` agrees with `i` at the line-test query point, and the transcript
`foldedConcreteQFQueryTranscriptOfView` passes the QF tests and agrees with `i` at the four QF
points.
-/
def foldedConcreteActualQFViewTranscriptLocalBad
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  HadLintest.linTestAccepts f A R.lintest ∧
    f (HadLintest.LinTestSample.query R.lintest) =
      i.1 (HadLintest.LinTestSample.query R.lintest) ∧
      foldedConcreteQFQueryTranscriptAccepts V inst R
        (foldedConcreteQFQueryTranscriptOfView coord V inst R view) ∧
        foldedConcreteQFQueryTranscriptMatchesCandidate coord i V inst R
          (foldedConcreteQFQueryTranscriptOfView coord V inst R view)

/--
Local bad event for a candidate `i`, with the QF answers given as some tagged transcript: the
linearity test accepts `f`, `f` agrees with `i` at the line-test query point, and some transcript
realized by `view` passes the QF tests and agrees with `i` at the four QF points.
-/
def foldedConcreteActualQFTranscriptLocalBad
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand) : Prop :=
  HadLintest.linTestAccepts f A R.lintest ∧
    f (HadLintest.LinTestSample.query R.lintest) =
      i.1 (HadLintest.LinTestSample.query R.lintest) ∧
      ∃ answer : FoldedConcreteQFQuery → F,
        foldedConcreteQFQueryTranscriptRealizesView coord V inst R answer view ∧
          foldedConcreteQFQueryTranscriptAccepts V inst R answer ∧
            foldedConcreteQFQueryTranscriptMatchesCandidate coord i V inst R answer

/--
The view-transcript bad event implies the existential-transcript bad event, witnessed by the
transcript read off the view.
-/
theorem foldedConcrete_actualQFTranscriptLocalBad_of_actualQFViewTranscriptLocalBad
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (hbad : foldedConcreteActualQFViewTranscriptLocalBad coord A i V inst view R) :
    foldedConcreteActualQFTranscriptLocalBad coord A i V inst view R := by
  rcases hbad with ⟨hlin, hpoint, haccept, hmatch⟩
  exact
    ⟨hlin, hpoint,
      foldedConcreteQFQueryTranscriptOfView coord V inst R view,
      foldedConcreteQFQueryTranscriptOfView_realizesView coord V inst R view,
      haccept, hmatch⟩

/--
On the transcript bad event, the local view passes the QF checks and agrees with the candidate
at the QF query points.
-/
theorem foldedConcrete_actualLocalBadView_of_actualQFTranscriptLocalBad
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (hbad : foldedConcreteActualQFTranscriptLocalBad coord A i V inst view R) :
    foldedConcreteQFViewAccepts coord view V inst R ∧
      foldedConcreteCandidateMatchesQFView coord i view V inst R := by
  rcases hbad with ⟨_hlin, _hpoint, answer, hrealize, haccept, hmatch⟩
  exact
    ⟨foldedConcreteQFViewAccepts_of_queryTranscript
        (F := F) (m := m) coord view V inst R answer hrealize haccept,
      foldedConcreteCandidateMatchesQFView_of_queryTranscript
        (F := F) (m := m) coord i view V inst R answer hrealize hmatch⟩

/--
The transcript bad event implies the bad event `foldedConcreteActualQFLocalBad` stated directly
in terms of the local view.
-/
theorem foldedConcrete_actualQFLocalBad_of_actualQFTranscriptLocalBad
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [Fintype Rand]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    {δ : ℝ} {f : HadLintest.HadAmbient F m → F}
    (A : HadLintest.LinTestOracle F m)
    (i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (view : HadLintest.HadAmbient F m → F)
    (R : FoldedConcreteQFVerifierSample ι F m Rand)
    (hbad : foldedConcreteActualQFTranscriptLocalBad coord A i V inst view R) :
    foldedConcreteActualQFLocalBad coord A i V inst (fun _R => view) R := by
  rcases hbad with ⟨hlin, hpoint, answer, hrealize, haccept, hmatch⟩
  exact
    ⟨hlin, hpoint,
      foldedConcreteQFViewAccepts_of_queryTranscript
        (F := F) (m := m) coord view V inst R answer hrealize haccept,
      foldedConcreteCandidateMatchesQFView_of_queryTranscript
        (F := F) (m := m) coord i view V inst R answer hrealize hmatch⟩

/--
Error bound for the full folded Hadamard verifier, with local bad samples described by
`foldedConcreteActualQFTranscriptLocalBad`. Assume `f` is a homogeneous word, `0 < m`,
`0 < δ ≤ 1`, `1/|F| ≤ δ⁸/16`, there are enough coordinate directions, `0 ≤ δBad`, for every
candidate outside `Good` the probability that the linearity test accepts `f` and `f` agrees with
the candidate at the query point is at most `δBad`, and every good candidate is either not a QF
codeword or the QF encoding of an invalid proof. Then the
probability of the bottom event `foldedConcreteVerifierBottomEvent` or of some good candidate's
bad event is at most `2δ + (2/δ³) δBad + (2/δ³)² (2/|F|) + (2/δ³) (2/|F|)`.
-/
theorem foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualQFTranscriptLocalBad
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δBad : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hBad : ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∉ Good →
        eventProb
          (fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestAccepts f A R ∧
              f (HadLintest.LinTestSample.query R) =
                i.1 (HadLintest.LinTestSample.query R)) ≤
          δBad)
    (hcandidateBranch : ∀ i, i ∈ Good →
      foldedConcreteCandidateVector coord i ≠
          quadraticHadamardVector
            (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∨
        ∃ π : Proof,
          ¬ V.validProof inst π ∧
            foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π))
    (hδBad_nonneg : 0 ≤ δBad) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good
            (fun i R =>
              foldedConcreteActualQFTranscriptLocalBad
                coord A i V inst (localView i R) R) R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
            (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) := by
  exact
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualLocalBadView
      (F := F) (m := m) (Rand := Rand) (coord := coord) V inst f A
      hf hm hδ_pos hδ_le_one hfield_power hDir Good
      (fun i R =>
        foldedConcreteActualQFTranscriptLocalBad coord A i V inst (localView i R) R)
      localView hBad hcandidateBranch
      (fun i _hi R hR =>
        foldedConcrete_actualLocalBadView_of_actualQFTranscriptLocalBad
          (F := F) (m := m) (Rand := Rand) coord A i V inst (localView i R) R hR)
      hδBad_nonneg

/--
The same error bound as
`foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualQFTranscriptLocalBad`, with
local bad samples described by `foldedConcreteActualQFViewTranscriptLocalBad`, so the QF answers
are those the local view returns at the four query points.
-/
theorem foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualQFViewTranscriptLocalBad
    {ι F Rand Instance Proof : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Rand] [Nonempty Rand]
    [Nonempty (HadLintest.HadAmbient F m)]
    [Fintype (HadLintest.HadAmbient F m →ₗ[F] F)]
    [DecidableEq (HadLintest.HadAmbient F m →ₗ[F] F)]
    [Fintype Fˣ]
    (coord : (QuadraticIndex ι → F) ≃ₗ[F] HadLintest.HadAmbient F m)
    (V : ExternalIngredients.InitialVerifierCertificate ι F Rand Instance Proof)
    (inst : Instance)
    (f : HadLintest.HadAmbient F m → F)
    (A : HadLintest.LinTestOracle F m)
    {δ δBad : ℝ}
    (hf : HadLintest.HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadLintest.CoordinateDirection F m) : ℝ))
    (Good : Finset (FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ))
    (localView :
      FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ →
        FoldedConcreteQFVerifierSample ι F m Rand → HadLintest.HadAmbient F m → F)
    (hBad : ∀ i : FoldedConcreteQuadraticCandidate (F := F) (m := m) f δ,
      i ∉ Good →
        eventProb
          (fun R : HadLintest.LinTestSample F m =>
            HadLintest.linTestAccepts f A R ∧
              f (HadLintest.LinTestSample.query R) =
                i.1 (HadLintest.LinTestSample.query R)) ≤
          δBad)
    (hcandidateBranch : ∀ i, i ∈ Good →
      foldedConcreteCandidateVector coord i ≠
          quadraticHadamardVector
            (fun k => foldedConcreteCandidateVector coord i (Sum.inl k)) ∨
        ∃ π : Proof,
          ¬ V.validProof inst π ∧
            foldedConcreteCandidateVector coord i = quadraticHadamardVector (V.proofVector π))
    (hδBad_nonneg : 0 ≤ δBad) :
    eventProb (fun R : FoldedConcreteQFVerifierSample ι F m Rand =>
        foldedConcreteVerifierBottomEvent (F := F) (m := m) f A Good R ∨
          ListSoundness.goodIndexedEvent Good
            (fun i R =>
              foldedConcreteActualQFViewTranscriptLocalBad
                coord A i V inst (localView i R) R) R)
      ≤ 2 * δ +
        (2 / δ ^ (3 : ℕ)) * δBad +
          (2 / δ ^ (3 : ℕ)) ^ (2 : ℕ) *
          (2 / (Fintype.card F : ℝ)) +
            (2 / δ ^ (3 : ℕ)) * (2 / (Fintype.card F : ℝ)) := by
  exact
    foldedConcrete_quadraticHadamardError_fullVerifier_bound_of_actualLocalBadView
      (F := F) (m := m) (Rand := Rand) (coord := coord) V inst f A
      hf hm hδ_pos hδ_le_one hfield_power hDir Good
      (fun i R =>
        foldedConcreteActualQFViewTranscriptLocalBad coord A i V inst (localView i R) R)
      localView hBad hcandidateBranch
      (fun i _hi R hR =>
        foldedConcrete_actualLocalBadView_of_actualQFTranscriptLocalBad
          (F := F) (m := m) (Rand := Rand) coord A i V inst (localView i R) R
          (foldedConcrete_actualQFTranscriptLocalBad_of_actualQFViewTranscriptLocalBad
            (F := F) (m := m) (Rand := Rand) coord A i V inst (localView i R) R hR))
      hδBad_nonneg

end

end Hadamard
end PCP.DHK
