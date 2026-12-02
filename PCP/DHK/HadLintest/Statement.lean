import Codes.ListDecoding.LocalDecoding
import Codes.ListDecoding.EventList
import PCP.DHK.ExternalIngredients
import Probability.Events.FiniteField

/-!
# Heavy linear lists for the subspace-vs-point linearity test

Finite heavy-list counting and the certificate form of Lemma 6.11 of Dinur–Harsha–Kindler
(DHK), *Polynomially low error PCPs with polyloglog n queries via modular composition*: the
list-decoding soundness of the subspace-vs-point linearity test, following Moshkovitz–Raz (MR).

* `heavyLinearCandidates B τ` is the set of global linear maps agreeing with the point table `B`
  on at least a `τ` fraction of points. The second-moment bound of
  `Codes.ListDecoding.EventList` gives it size at most `2 / τ²` when distinct linear maps agree
  with probability at most `τ² / 2`.
* `HadLintestCertificate` packages the conclusion of Lemma 6.11 for a finite list of linear maps:
  the accepting outside-list event has probability at most `C δ`, and the list has at most
  `C / δ³` elements. `toParametricListCertificate` converts it to the form used in the proof of
  the distributional soundness of the Hadamard verifier (DHK Lemma 6.10).
* `SubspaceAgreement.LinearExtraction` is an abstract extraction hypothesis from which
  `hadLintestCertificateOfExtraction` builds such a certificate. It contains no subspace sampler
  or point-marginal statement; the geometric form with those data is
  `StitchedSubspaceGeometryData` in `PCP.DHK.SubspaceAgreement.Geometry`.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability Codes.HadLintest

variable {Ω ι K V Rand : Type*}

/-! ## Heavy global linear candidates -/

section LinearMaps

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- The probability, over a uniform point `x`, that the point table `B` agrees with the linear
map `g` at `x`. -/
def linearAgreementProb [Fintype V] (B : V → K) (g : V →ₗ[K] K) : ℝ :=
  eventProb fun x : V => B x = g x

/-- The global linear maps `g` with agreement probability `linearAgreementProb B g` at least
`τ`. -/
def heavyLinearCandidates [Fintype V] [Fintype (V →ₗ[K] K)]
    (B : V → K) (τ : ℝ) : Finset (V →ₗ[K] K) := by
  classical
  exact Finset.univ.filter fun g : V →ₗ[K] K => τ ≤ linearAgreementProb B g

@[simp]
theorem mem_heavyLinearCandidates [Fintype V] [Fintype (V →ₗ[K] K)]
    (B : V → K) (τ : ℝ) (g : V →ₗ[K] K) :
    g ∈ heavyLinearCandidates B τ ↔ τ ≤ linearAgreementProb B g := by
  classical
  simp [heavyLinearCandidates]

/--
If distinct linear maps agree on at most a `μ ≤ τ² / 2` fraction of points, then at most
`2 / τ²` linear maps agree with `B` on a `τ` fraction of points (the second-moment heavy-list
bound).
-/
theorem heavyLinearCandidates_card_le_two_div_tau_sq_of_pairwise_agreement
    [Fintype V] [Nonempty V] [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]
    (B : V → K) {τ μ : ℝ}
    (hτ_pos : 0 < τ)
    (hμ_tau : μ ≤ τ ^ (2 : ℕ) / 2)
    (hcode : ∀ g h : V →ₗ[K] K, g ≠ h →
      eventProb (fun x : V => g x = h x) ≤ μ) :
    ((heavyLinearCandidates B τ).card : ℝ) ≤ 2 / τ ^ (2 : ℕ) := by
  classical
  refine heavy_event_list_card_le_two_div_tau_sq_of_pairwise
    (s := heavyLinearCandidates B τ)
    (P := fun g x => B x = g x)
    hτ_pos hμ_tau ?_ ?_
  · intro g hg
    exact (mem_heavyLinearCandidates B τ g).1 hg
  · intro g h hg hh hgh
    have hsubset :
        ∀ x : V, B x = g x ∧ B x = h x → g x = h x := by
      intro x hx
      exact hx.1.symm.trans hx.2
    exact (eventProb_mono hsubset).trans (hcode g h hgh)

/-! ## Extraction hypothesis and certificates -/

/-- The event that, at the sampled point `point R`, the table `B` differs from every linear map
in `candidates`. -/
def outsideLinearList (point : Rand → V) (B : V → K)
    (candidates : Finset (V →ₗ[K] K)) (R : Rand) : Prop :=
  ∀ g : V →ₗ[K] K, g ∈ candidates → B (point R) ≠ g (point R)

namespace SubspaceAgreement

/--
Abstract extraction hypothesis: whenever the event "accept and `B` disagrees with every
candidate at the sampled point" has probability more than `ε > 0`, there is a linear map `g`
outside `candidates` with agreement probability at least `τ`, for every real `τ`.

Because `τ` is arbitrary (in particular `τ > 1` is allowed), this can hold only when that event
never has positive probability. Taking `accepts` always true and `candidates = ∅` makes the
event certain, so the structure is uninhabited whenever `Rand` is nonempty. It is a strong
universal claim, not the MR geometric statement. The geometric form, with an explicit subspace sampler, stitched function
and point-marginal hypotheses, is `StitchedSubspaceGeometryData` in
`PCP.DHK.SubspaceAgreement.Geometry`.
-/
structure LinearExtraction
    [Fintype Rand] [Fintype V] where
  extracts : ∀ (B : V → K) (point : Rand → V) (accepts : Rand → Prop)
      (candidates : Finset (V →ₗ[K] K)) {ε τ : ℝ},
    0 < ε →
    ε < eventProb (fun R : Rand =>
      accepts R ∧ outsideLinearList point B candidates R) →
    ∃ g : V →ₗ[K] K,
      τ ≤ linearAgreementProb B g ∧ g ∉ candidates

end SubspaceAgreement

/--
The conclusion of DHK Lemma 6.11 for a finite set of global linear maps: a verifier with
randomness `Rand`, sampled point `point R` and acceptance predicate `accepts`, a point table
`B`, and a list `candidates`, such that accepting while `B` disagrees with every candidate at
the sampled point has probability at most `constant * delta`, and the list has at most
`constant / delta ^ 3` elements.
-/
structure HadLintestCertificate
    [Fintype Rand] [Fintype V] where
  delta : ℝ
  constant : ℝ
  point : Rand → V
  accepts : Rand → Prop
  B : V → K
  candidates : Finset (V →ₗ[K] K)
  delta_pos : 0 < delta
  constant_nonneg : 0 ≤ constant
  outsideListBound :
    eventProb (fun R : Rand =>
      accepts R ∧ outsideLinearList point B candidates R) ≤ constant * delta
  card_bound : (candidates.card : ℝ) ≤ constant / delta ^ 3

namespace HadLintestCertificate
open Codes

/--
The same certificate, indexed by the subtype of candidates, in the form
`ExternalIngredients.ParametricHadamardLinearityListCertificate` used in the proof of DHK
Lemma 6.10.
-/
def toParametricListCertificate [Fintype Rand] [Fintype V]
    (C : HadLintestCertificate (K := K) (V := V) (Rand := Rand)) :
    ExternalIngredients.ParametricHadamardLinearityListCertificate
      Rand {g : V →ₗ[K] K // g ∈ C.candidates} K where
  delta := C.delta
  constant := C.constant
  accepts := C.accepts
  observed := fun R => C.B (C.point R)
  candidateValue := fun g R => g.1 (C.point R)
  delta_pos := C.delta_pos
  constant_nonneg := C.constant_nonneg
  outsideListBound := by
    have hsubset :
        ∀ R : Rand,
          C.accepts R ∧ ListSoundness.missesAll
              (fun R => C.B (C.point R))
              (fun g : {g : V →ₗ[K] K // g ∈ C.candidates} => fun R => g.1 (C.point R))
              R →
            C.accepts R ∧ outsideLinearList C.point C.B C.candidates R := by
      intro R hR
      refine ⟨hR.1, ?_⟩
      intro g hg
      exact hR.2 ⟨g, hg⟩
    exact (eventProb_mono hsubset).trans C.outsideListBound
  card_bound := by
    classical
    simpa using C.card_bound

end HadLintestCertificate

/--
Under an extraction hypothesis, the probability of accepting while `B` disagrees with every map
in `heavyLinearCandidates B τ` is at most `ε`: otherwise extraction would produce a map with
agreement at least `τ` outside the heavy list.
-/
theorem outside_heavyLinearCandidates_prob_le_of_extraction
    [Fintype Rand] [Fintype V] [Fintype (V →ₗ[K] K)]
    (E : SubspaceAgreement.LinearExtraction (K := K) (V := V) (Rand := Rand))
    (B : V → K) (point : Rand → V) (accepts : Rand → Prop)
    {ε τ : ℝ} (hε_pos : 0 < ε) :
    eventProb (fun R : Rand =>
      accepts R ∧ outsideLinearList point B (heavyLinearCandidates B τ) R) ≤ ε := by
  classical
  by_contra hle
  have hgt :
      ε < eventProb (fun R : Rand =>
        accepts R ∧ outsideLinearList point B (heavyLinearCandidates B τ) R) :=
    not_le.mp hle
  rcases E.extracts B point accepts (heavyLinearCandidates B τ) hε_pos hgt
      with ⟨g, hgheavy, hgnot⟩
  exact hgnot ((mem_heavyLinearCandidates B τ g).2 hgheavy)

/--
A `HadLintestCertificate` with list `heavyLinearCandidates B τ`, built from an extraction
hypothesis and the second-moment heavy-list bound. The thresholds are kept as parameters: the
hypotheses `ε ≤ C δ` and `2 / τ² ≤ C / δ³` relate the extraction error and list threshold to
`δ`, so `τ` may be any suitable polynomial in `δ`.
-/
def hadLintestCertificateOfExtraction
    [Fintype Rand] [Fintype V] [Nonempty V]
    [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]
    (E : SubspaceAgreement.LinearExtraction (K := K) (V := V) (Rand := Rand))
    (B : V → K) (point : Rand → V) (accepts : Rand → Prop)
    {δ C τ μ ε : ℝ}
    (hδ_pos : 0 < δ)
    (hC_nonneg : 0 ≤ C)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hτ_pos : 0 < τ)
    (hμ_tau : μ ≤ τ ^ (2 : ℕ) / 2)
    (hcode : ∀ g h : V →ₗ[K] K, g ≠ h →
      eventProb (fun x : V => g x = h x) ≤ μ)
    (hcard_budget : 2 / τ ^ (2 : ℕ) ≤ C / δ ^ 3) :
    HadLintestCertificate (K := K) (V := V) (Rand := Rand) where
  delta := δ
  constant := C
  point := point
  accepts := accepts
  B := B
  candidates := heavyLinearCandidates B τ
  delta_pos := hδ_pos
  constant_nonneg := hC_nonneg
  outsideListBound := by
    exact (outside_heavyLinearCandidates_prob_le_of_extraction
      (E := E) B point accepts hε_pos).trans hε_budget
  card_bound := by
    exact (heavyLinearCandidates_card_le_two_div_tau_sq_of_pairwise_agreement
      (B := B) hτ_pos hμ_tau hcode).trans hcard_budget

end LinearMaps

end HadLintest

end

end PCP.DHK
