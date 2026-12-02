import PCP.MRLowDegree.Section8.Incidence.CommonNeighbor

/-!
# Common-neighbor incidence spotting with bad events on the incidence sample

`PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceGeometry` has a bad event on the third
hyperplane.  In Lemma 7.1 (almost-transitivity) of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*, the exceptional geometry is often easiest to count on the
full incidence sample, which contains the third hyperplane together with an intersection point
or fiber data.

This file proves the same almost-transitivity conclusion when the bad event is a predicate on
incidence samples.  The third-hyperplane marginal is still uniform, so the common-neighbor
event over third hyperplanes is the pushforward of the incidence common-neighbor event.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

/--
Canonical common-neighbor incidence geometry with a bad event on incidence samples.

After sampling an incidence object `ω`, the third hyperplane is `third ω`, the point used for
Schwartz–Zippel is `spotPoint ω`, and the bad event may depend on all of `ω`.  The
`third_uniform` field transfers the bound on incidence samples back to the common-neighbor
probability over third hyperplanes.
-/
structure PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry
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
  spotPoint_marginal :
    ∀ i j : PlowDimRepresentedHyperplaneIndex K F k,
      (hne : i ≠ j) →
      (hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j) →
        letI := incidenceFintype i j hne hnonedge
        PointMarginalDomination (spotPoint i j hne hnonedge)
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

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
variable {β : ℝ} {d : ℕ}

omit [Fintype Fˣ] in
/--
Lemma 7.1 of Moshkovitz–Raz for an incidence sampler whose bad event lives on incidence
samples: the off-diagonal consistency relation is almost-transitive with error `β + d / |F|`.
-/
theorem almostTransitive
    (G :
      PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry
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
      eventProb_polynomial_spotting_failure_le_degree_div_card
        (point := G.spotPoint i j hne hnonedge)
        (G.spotPoint_marginal i j hne hnonedge)
        ZeroΩ
        (G.discrepancy i j hne hnonedge)
        (G.discrepancy_ne_zero i j hne hnonedge)
        (G.discrepancy_totalDegree_le i j hne hnonedge)
        (fun ω hω =>
          G.incidence_cover i j hne hnonedge ω hω.1 hω.2)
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

end PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceFiberBadGeometry

end

end
end PCP.MRLowDegree
