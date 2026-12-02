import PCP.MRLowDegree.Section8.Incidence.CommonNeighbor
import PCP.MRLowDegree.Section8.Spotting.CommonNeighborZero
import PCP.MRLowDegree.Section8.Incidence.NonbadPointMarginal

/-!
# Common-neighbor incidence spotting with a point marginal on good samples only

The proof of Lemma 7.1 (almost-transitivity) of Moshkovitz–Raz, *Sub-constant error low degree
test of almost-linear size*, bounds the tangent (bad) event separately.  The point sample used
for the Schwartz–Zippel spotting argument then only needs a marginal dominated by the uniform
distribution after restricting to the incidence samples that are not bad
(`NonbadPointMarginalDomination`); no global balance of the incidence is needed.

This file proves Schwartz–Zippel spotting under that hypothesis, defines the corresponding
common-neighbor incidence geometry and chart-level fibration, and proves almost-transitivity
from them.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {Ω Point : Type*}


/--
Schwartz–Zippel spotting with a point marginal dominated only on good samples.  If an event is
contained in the complement of `bad` and forces a nonzero polynomial `P` of total degree at
most `d` to vanish at the sampled point, then its probability is at most `d / |K|`.
-/
theorem eventProb_polynomial_spotting_failure_le_degree_div_card_of_nonbad_marginal
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype Ω] {n d : ℕ}
    {bad : Ω → Prop} {point : Ω → Fin n → K}
    (hpoint : NonbadPointMarginalDomination bad point)
    (Bad : Ω → Prop) (P : MvPolynomial (Fin n) K)
    (hP_ne : P ≠ 0) (hP_deg : P.totalDegree ≤ d)
    (hBad_nonbad : ∀ ω : Ω, Bad ω → ¬ bad ω)
    (hBad_zero : ∀ ω : Ω, Bad ω → MvPolynomial.eval (point ω) P = 0) :
    eventProb Bad ≤ (d : ℝ) / (Fintype.card K : ℝ) := by
  have hmono :
      eventProb Bad ≤
        eventProb (fun ω : Ω =>
          ¬ bad ω ∧ MvPolynomial.eval (point ω) P = 0) := by
    exact eventProb_mono (fun ω hω => ⟨hBad_nonbad ω hω, hBad_zero ω hω⟩)
  exact hmono.trans
    ((hpoint (fun x : Fin n → K => MvPolynomial.eval x P = 0)).trans
      (mvPolynomial_zero_eventProb_le_degree_div_card
        (p := P) hP_ne hP_deg))

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/--
Canonical common-neighbor incidence geometry with a bad event on incidence samples and a point
marginal dominated only on samples that are not bad.

This is the probability setup of Lemma 7.1 of Moshkovitz–Raz: sample a third hyperplane and a
chart point, pay `β` for the tangent event, and use Schwartz–Zippel on the remaining samples.
-/
structure PlowDimFixedCoreSection8CanonicalCommonNeighborLocalizedIncidenceFiberBadGeometry
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (β : ℝ) (d : ℕ) where
  sameCarrierConsistent :
    Section8.DistinctNonedge.sameCarrierConsistent
      (K := K) (F := F) (k := k) localPolynomial
  Incidence :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j →
        Type*
  incidenceFintype :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        Fintype (Incidence i j hne hnonedge)
  bad :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        Incidence i j hne hnonedge → Prop
  third :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        Incidence i j hne hnonedge → PlowDimRepresentedHyperplaneIndex K F k
  spotPoint :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        Incidence i j hne hnonedge → ManifoldAmbient F (k - 1)
  discrepancy :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j →
        MvPolynomial (Fin (k - 1)) F
  third_uniform :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
      ∀ E : PlowDimRepresentedHyperplaneIndex K F k → Prop,
        letI := incidenceFintype i j hne hnonedge
        eventProb (fun ω : Incidence i j hne hnonedge =>
          E (third i j hne hnonedge ω)) = eventProb E
  bad_event_bound :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        letI := incidenceFintype i j hne hnonedge
        eventProb (bad i j hne hnonedge) ≤ β
  spotPoint_nonbad_marginal :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        letI := incidenceFintype i j hne hnonedge
        NonbadPointMarginalDomination
          (bad i j hne hnonedge) (spotPoint i j hne hnonedge)
  discrepancy_ne_zero :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        discrepancy i j hne hnonedge ≠ 0
  discrepancy_totalDegree_le :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        (discrepancy i j hne hnonedge).totalDegree ≤ d
  incidence_cover :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
      ∀ ω : Incidence i j hne hnonedge,
        commonNeighborEvent
            (plowDimFixedCoreSection8OffDiagonalRelation
              (K := K) (F := F) (k := k) localPolynomial)
            i j (third i j hne hnonedge ω) →
          ¬ bad i j hne hnonedge ω →
            MvPolynomial.eval (spotPoint i j hne hnonedge ω)
              (discrepancy i j hne hnonedge) = 0

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborLocalizedIncidenceFiberBadGeometry

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
variable {β : ℝ} {d : ℕ}

omit [Fintype Fˣ] in
/--
Lemma 7.1 of Moshkovitz–Raz from a localized incidence sampler: the off-diagonal consistency
relation is almost-transitive with error `β + d / |F|`.  As in the paper, common-neighbor
incidences are either bad, or good incidences at which the discrepancy polynomial vanishes.
-/
theorem almostTransitive
    (G :
      PlowDimFixedCoreSection8CanonicalCommonNeighborLocalizedIncidenceFiberBadGeometry
        (K := K) (F := F) (k := k) localPolynomial β d) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial)
      (β + (d : ℝ) / (Fintype.card F : ℝ)) := by
  intro i j hne hnonedge
  let Rel :=
    plowDimFixedCoreSection8OffDiagonalRelation
      (K := K) (F := F) (k := k) localPolynomial
  let := G.incidenceFintype i j hne hnonedge
  let CommonΩ : G.Incidence i j hne hnonedge → Prop := fun ω =>
    commonNeighborEvent Rel i j (G.third i j hne hnonedge ω)
  let BadΩ : G.Incidence i j hne hnonedge → Prop := G.bad i j hne hnonedge
  let ZeroΩ : G.Incidence i j hne hnonedge → Prop := fun ω =>
    CommonΩ ω ∧ ¬ BadΩ ω
  have hzero : eventProb ZeroΩ ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
    exact
      eventProb_polynomial_spotting_failure_le_degree_div_card_of_nonbad_marginal
        (bad := BadΩ)
        (point := G.spotPoint i j hne hnonedge)
        (G.spotPoint_nonbad_marginal i j hne hnonedge)
        ZeroΩ
        (G.discrepancy i j hne hnonedge)
        (G.discrepancy_ne_zero i j hne hnonedge)
        (G.discrepancy_totalDegree_le i j hne hnonedge)
        (fun ω hω => hω.2)
        (fun ω hω => G.incidence_cover i j hne hnonedge ω hω.1 hω.2)
  have hcommon_inc : eventProb CommonΩ ≤ β + (d : ℝ) / (Fintype.card F : ℝ) := by
    have hcover : ∀ ω, CommonΩ ω → BadΩ ω ∨ ZeroΩ ω := by
      intro ω hcommon
      by_cases hbad : BadΩ ω
      · exact Or.inl hbad
      · exact Or.inr ⟨hcommon, hbad⟩
    have hmono : eventProb CommonΩ ≤ eventProb (fun ω => BadΩ ω ∨ ZeroΩ ω) :=
      eventProb_mono hcover
    have hor : eventProb (fun ω => BadΩ ω ∨ ZeroΩ ω) ≤ eventProb BadΩ + eventProb ZeroΩ :=
      eventProb_or_le BadΩ ZeroΩ
    have hbad : eventProb BadΩ ≤ β :=
      G.bad_event_bound i j hne hnonedge
    linarith
  have hcommon_eq :
      eventProb CommonΩ = commonNeighborProb Rel i j := by
    rw [G.third_uniform i j hne hnonedge
      (fun w : PlowDimRepresentedHyperplaneIndex K F k =>
        commonNeighborEvent Rel i j w)]
    rfl
  rw [← hcommon_eq]
  exact hcommon_inc

end PlowDimFixedCoreSection8CanonicalCommonNeighborLocalizedIncidenceFiberBadGeometry

namespace PlowDimFixedCoreSection8IntersectionChart

variable {i j : PlowDimRepresentedHyperplaneIndex K F k}
variable (C : PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)

/--
Chart-level incidence fibration with a point marginal dominated only on good samples.

The bad event is a predicate on incidence samples with probability at most `β`, and the point
marginal is dominated by the uniform distribution after removing it, as in the proof of
Lemma 7.1.
-/
structure CommonNeighborLocalizedIncidenceFiberBadFibration (β : ℝ) where
  Incidence : Type*
  incidenceFintype : Fintype Incidence
  bad : Incidence → Prop
  third : Incidence → PlowDimRepresentedHyperplaneIndex K F k
  spotPoint : Incidence → ManifoldAmbient F (k - 1)
  third_uniform :
    ∀ E : PlowDimRepresentedHyperplaneIndex K F k → Prop,
      letI := incidenceFintype
      eventProb (fun ω : Incidence => E (third ω)) = eventProb E
  bad_event_bound :
    letI := incidenceFintype
    eventProb bad ≤ β
  spotPoint_nonbad_marginal :
    letI := incidenceFintype
    NonbadPointMarginalDomination bad spotPoint
  spotPoint_mem_third :
    letI := incidenceFintype
    ∀ ω : Incidence, ¬ bad ω →
      C.point (spotPoint ω) ∈
        (plowDimFixedCoreSection8Hyperplane (K := K) (F := F) (third ω)).carrier

end PlowDimFixedCoreSection8IntersectionChart

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborLocalizedIncidenceFiberBadGeometry

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}

/--
The localized incidence common-neighbor geometry built from a chart and a localized
incidence fibration for every distinct non-adjacent pair `i, j`.
-/
def ofChartLocalizedIncidenceFiberBadFibration
    {β : ℝ} {d : ℕ}
    (sameCarrier :
      Section8.DistinctNonedge.sameCarrierConsistent
        (K := K) (F := F) (k := k) localPolynomial)
    (hdegree :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
        (localPolynomial i).totalDegree ≤ d)
    (chart :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        (hne : i ≠ j) →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          PlowDimFixedCoreSection8IntersectionChart (K := K) (F := F) i j)
    (fibration :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
        (hne : i ≠ j) →
        (hnonedge :
          ¬ plowDimFixedCoreSection8OffDiagonalRelation
            (K := K) (F := F) (k := k) localPolynomial i j) →
          (chart i j hne hnonedge).CommonNeighborLocalizedIncidenceFiberBadFibration β) :
    PlowDimFixedCoreSection8CanonicalCommonNeighborLocalizedIncidenceFiberBadGeometry
      (K := K) (F := F) (k := k) localPolynomial β d where
  sameCarrierConsistent := sameCarrier
  Incidence := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).Incidence
  incidenceFintype := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).incidenceFintype
  bad := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).bad
  third := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).third
  spotPoint := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).spotPoint
  discrepancy := by
    intro i j hne hnonedge
    exact (chart i j hne hnonedge).discrepancyPolynomial localPolynomial
  third_uniform := by
    intro i j hne hnonedge E
    exact (fibration i j hne hnonedge).third_uniform E
  bad_event_bound := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).bad_event_bound
  spotPoint_nonbad_marginal := by
    intro i j hne hnonedge
    exact (fibration i j hne hnonedge).spotPoint_nonbad_marginal
  discrepancy_ne_zero := by
    intro i j hne hnonedge
    exact
      (chart i j hne hnonedge).discrepancyPolynomial_ne_zero_of_not_consistent
        ((not_plowDimFixedCoreSection8OffDiagonalRelation_iff_not_consistent_of_ne
          (K := K) (F := F) (k := k)
          (localPolynomial := localPolynomial) hne).1 hnonedge)
  discrepancy_totalDegree_le := by
    intro i j hne hnonedge
    exact
      (chart i j hne hnonedge).discrepancyPolynomial_totalDegree_le
        localPolynomial (hdegree i) (hdegree j)
  incidence_cover := by
    intro i j hne hnonedge ω hcommon hnotbad
    let Φ := fibration i j hne hnonedge
    exact
      ((chart i j hne hnonedge)
        |>.commonNeighbor_discrepancyPolynomial_eval_eq_zero_of_point_mem_third
          localPolynomial (Φ.spotPoint ω) (Φ.spotPoint_mem_third ω hnotbad)
          hcommon)

end PlowDimFixedCoreSection8CanonicalCommonNeighborLocalizedIncidenceFiberBadGeometry

end

end
end PCP.MRLowDegree
