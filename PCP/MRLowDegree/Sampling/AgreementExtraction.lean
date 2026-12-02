import PCP.MRLowDegree.Sampling.AgreementCorollary56
import PCP.MRLowDegree.Section8.Lemma82.NeighbourExistence

/-!
# From Corollary 5.6 to Section 8.2: one-sided agreement extraction

This file derives the extraction step of Section 8.2 of Moshkovitz–Raz, *Sub-constant
error low degree test of almost-linear size*, from the Corollary 5.6 instantiation
`lowDegreeAgreement_sampling_deviation_le`.

## Main results

* `agreementLowerBoundExtraction` (one-sided extraction): if the sampled
  agreement-hitting event `{ sample | τ ≤ agreementHittingRate B Q sample }` has probability
  larger than the Corollary 5.6 deviation bound `μ_Q / (|K| · ε²)`, then the point-agreement
  probability satisfies `τ − ε ≤ μ_Q := lowDegreeAgreementProb B Q`. This is the
  contrapositive of Corollary 5.6: if `μ_Q < τ − ε`, every high-rate sample deviates from `μ_Q`
  by more than `ε`, so the high-rate event is contained in the deviation event and inherits its
  probability bound.
* `qExtraction_discharger`: for the cover event

    `qExtractionCover B Qlist τ sample := ∃ i, τ ≤ agreementHittingRate B (Qlist i) sample`,

  `budget ≤ Pr[Cover]` (with threshold `τ = budget / |ι|`) gives an index `i` with a lower bound
  on `lowDegreeAgreementProb B (Qlist i)`, by a union bound, pigeonhole over `ι`, and the
  one-sided extraction.

The cover is defined from the candidate list rather than taken as an arbitrary predicate: for
an arbitrary `Cover : Ω → Prop` and an arbitrary per-candidate density, the implication
`budget ≤ Pr[Cover] → ∃ i, budget ≤ density (Qlist i)` is false (take `Cover = True`, density
`0` and `budget = 1/2`).
-/

namespace PCP.MRLowDegree
section
open DHK

open scoped BigOperators
open Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Fintype K] [Field F] [Fintype F]
  [DecidableEq F] [Algebra K F]

/-! ## (1) One-sided agreement extraction -/

omit [Fintype K] [DecidableEq F] in
/--
**Sub-event containment for one-sided extraction.**  If the point-agreement
probability is strictly below `τ − ε`, then every sample whose agreement hitting
rate is at least `τ` deviates from the point-agreement probability by at least `ε`, so
the high-rate event is contained in the Corollary 5.6 deviation event.
-/
theorem highRate_subset_deviation_of_lt {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) {τ ε : ℝ}
    (hμ : lowDegreeAgreementProb (K := F) (n := m) B Q < τ - ε) :
    ∀ sample : (Fin m → K) × (Fin m → F),
      τ ≤ agreementHittingRate (K := K) (F := F) B Q sample →
        ε ≤ |agreementHittingRate (K := K) (F := F) B Q sample -
              lowDegreeAgreementProb (K := F) (n := m) B Q| := by
  intro sample hrate
  set μ := lowDegreeAgreementProb (K := F) (n := m) B Q
  set r := agreementHittingRate (K := K) (F := F) B Q sample
  -- `r - μ ≥ τ - μ > ε`, so `|r - μ| = r - μ ≥ ε`.
  have hdiff : ε ≤ r - μ := by linarith
  have hle : ε ≤ |r - μ| := le_trans hdiff (le_abs_self _)
  exact hle

/--
**One-sided agreement extraction (corollary of Corollary 5.6).**

For `ε > 0`, if the sampled-agreement event `{ sample | τ ≤ agreementHittingRate B Q sample }`
has probability strictly larger than the Corollary 5.6 deviation bound
`lowDegreeAgreementProb B Q / (|K| · ε²)`, then
`τ − ε ≤ lowDegreeAgreementProb B Q`.

This is the contrapositive of `lowDegreeAgreement_sampling_deviation_le`.
-/
theorem agreementLowerBoundExtraction {m : ℕ}
    (B : (Fin m → F) → F) (Q : MvPolynomial (Fin m) F) {τ ε : ℝ}
    (hε_pos : 0 < ε)
    (hbudget :
      lowDegreeAgreementProb (K := F) (n := m) B Q /
          ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) <
        eventProb
          (fun sample : (Fin m → K) × (Fin m → F) =>
            τ ≤ agreementHittingRate (K := K) (F := F) B Q sample)) :
    τ - ε ≤ lowDegreeAgreementProb (K := F) (n := m) B Q := by
  by_contra hcon
  push Not at hcon
  -- The high-rate event is contained in the deviation event.
  have hsubset := highRate_subset_deviation_of_lt (K := K) (F := F) B Q hcon
  have hmono :
      eventProb
          (fun sample : (Fin m → K) × (Fin m → F) =>
            τ ≤ agreementHittingRate (K := K) (F := F) B Q sample) ≤
        eventProb
          (fun sample : (Fin m → K) × (Fin m → F) =>
            ε ≤ |agreementHittingRate (K := K) (F := F) B Q sample -
                  lowDegreeAgreementProb (K := F) (n := m) B Q|) :=
    eventProb_mono hsubset
  have hdev :=
    lowDegreeAgreement_sampling_deviation_le (K := K) (F := F) B Q hε_pos
  -- bound < Pr[high rate] ≤ Pr[deviation] ≤ bound, a contradiction.
  have hchain :
      lowDegreeAgreementProb (K := F) (n := m) B Q /
          ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) <
        lowDegreeAgreementProb (K := F) (n := m) B Q /
          ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) :=
    lt_of_lt_of_le hbudget (le_trans hmono hdev)
  exact lt_irrefl _ hchain

/-! ## (2) The `qExtraction` step -/

/--
**Cover event for `qExtraction_discharger`.**  A sample is covered if some candidate
`Qlist i` has agreement hitting rate at least `τ` on it: the union of the per-candidate
sampled-agreement events.
-/
def qExtractionCover {m : ℕ} {ι : Type*}
    (B : (Fin m → F) → F) (Qlist : ι → MvPolynomial (Fin m) F) (τ : ℝ) :
    (Fin m → K) × (Fin m → F) → Prop :=
  fun sample => ∃ i : ι, τ ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample

omit [DecidableEq F] in
/--
**Pigeonhole step.**  If `budget ≤ Pr[qExtractionCover B Qlist τ]`, the union bound and
pigeonhole give an index `i` whose own sampled-agreement event
`{ τ ≤ agreementHittingRate B (Qlist i) }` has probability at least `budget / |ι|`.
-/
theorem exists_index_highRate_of_le_eventProb_cover {m : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (B : (Fin m → F) → F) (Qlist : ι → MvPolynomial (Fin m) F) {τ budget : ℝ}
    (hcover :
      budget ≤
        eventProb (qExtractionCover (K := K) (F := F) B Qlist τ)) :
    ∃ i : ι,
      budget / (Fintype.card ι : ℝ) ≤
        eventProb
          (fun sample : (Fin m → K) × (Fin m → F) =>
            τ ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample) := by
  classical
  -- Union bound: Pr[∃ i, hitting i] ≤ ∑ i, Pr[hitting i].
  have hunion :=
    eventProb_exists_le_sum
      (Ω := (Fin m → K) × (Fin m → F)) (ι := ι)
      (fun i sample => τ ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
  -- `qExtractionCover` is definitionally that `∃`-event.
  have hcover' :
      budget ≤
        ∑ i : ι,
          eventProb
            (fun sample : (Fin m → K) × (Fin m → F) =>
              τ ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample) :=
    le_trans hcover (le_trans (le_of_eq rfl) hunion)
  exact
    exists_index_eventProb_ge_of_sum_ge
      (Ω := (Fin m → K) × (Fin m → F)) (ι := ι)
      (fun i sample => τ ≤ agreementHittingRate (K := K) (F := F) B (Qlist i) sample)
      hcover'

/--
**The extraction step of Section 8.2.**

Let `τ := budget / |ι|`. If the cover

  `Cover sample := ∃ i, τ ≤ agreementHittingRate B (Qlist i) sample`

satisfies `budget ≤ Pr[Cover]`, and `hsep` holds (for every candidate `i` whose
sampled-agreement event has probability at least `τ`, that probability exceeds the
Corollary 5.6 deviation bound `μ_i / (|K| · ε²)`, `μ_i := lowDegreeAgreementProb B (Qlist i)`),
then some index `i` satisfies

  `budget / |ι| − ε ≤ lowDegreeAgreementProb B (Qlist i)`.

The proof picks `i` by `exists_index_highRate_of_le_eventProb_cover` and applies
`agreementLowerBoundExtraction` to it.
-/
theorem qExtraction_discharger {m : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (B : (Fin m → F) → F) (Qlist : ι → MvPolynomial (Fin m) F)
    {budget ε : ℝ} (hε_pos : 0 < ε)
    (hcover :
      budget ≤
        eventProb (qExtractionCover (K := K) (F := F) B Qlist
          (budget / (Fintype.card ι : ℝ))))
    (hsep :
      ∀ i : ι,
        budget / (Fintype.card ι : ℝ) ≤
            eventProb
              (fun sample : (Fin m → K) × (Fin m → F) =>
                budget / (Fintype.card ι : ℝ) ≤
                  agreementHittingRate (K := K) (F := F) B (Qlist i) sample) →
          lowDegreeAgreementProb (K := F) (n := m) B (Qlist i) /
              ((Fintype.card K : ℝ) * ε ^ (2 : ℕ)) <
            eventProb
              (fun sample : (Fin m → K) × (Fin m → F) =>
                budget / (Fintype.card ι : ℝ) ≤
                  agreementHittingRate (K := K) (F := F) B (Qlist i) sample)) :
    ∃ i : ι,
      budget / (Fintype.card ι : ℝ) - ε ≤
        lowDegreeAgreementProb (K := F) (n := m) B (Qlist i) := by
  -- Pigeonhole over the cover.
  obtain ⟨i, hi⟩ :=
    exists_index_highRate_of_le_eventProb_cover (K := K) (F := F) B Qlist hcover
  refine ⟨i, ?_⟩
  -- One-sided extraction for candidate `i` at threshold `budget / |ι|`.
  exact
    agreementLowerBoundExtraction (K := K) (F := F) B (Qlist i) hε_pos
      (hsep i hi)

end

end
end PCP.MRLowDegree
