import PCP.MRLowDegree.Section8.Canonical.AlmostTransitive
import PCP.MRLowDegree.Section8.Spotting.AlmostTransitiveIncidence

/-!
# Common-neighbor incidence spotting for Lemma 7.1 of Moshkovitz–Raz

This file states the common-neighbor sampler of Lemma 7.1 (almost-transitivity) of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, in the paper's form.
Instead of choosing a deterministic point of the intersection as a function of the third
hyperplane, the sample is a third hyperplane together with a point in the fixed pair
intersection.

`almostTransitive` proves almost-transitivity with error `β + d / |F|` from this incidence
sampler, the bound `β` on bad third hyperplanes, and Schwartz–Zippel.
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
Canonical common-neighbor incidence geometry for Lemma 7.1.

For every distinct pair `(i,j)` that is not an edge of the off-diagonal consistency relation,
the finite type `Incidence i j hne hnonedge` is the paper's sample of a third hyperplane
together with a point of the fixed pair intersection.  The fields say that the third
hyperplane marginal is uniform (`third_uniform`), the bad third hyperplanes have probability
at most `β`, the sampled point is dominated by the uniform point distribution
(`spotPoint_marginal`), and there is a nonzero discrepancy polynomial of total degree at most
`d` that vanishes at the sampled point whenever the third hyperplane is a good common neighbor
(`incidence_cover`).
-/
structure PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceGeometry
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
        Type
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
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial i j →
        PlowDimRepresentedHyperplaneIndex K F k → Prop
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
          ¬ bad i j hne hnonedge (third i j hne hnonedge ω) →
            MvPolynomial.eval (spotPoint i j hne hnonedge ω)
              (discrepancy i j hne hnonedge) = 0

namespace PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceGeometry

variable {localPolynomial :
  PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F}
variable {β : ℝ} {d : ℕ}

omit [Fintype Fˣ] in
/--
Lemma 7.1 of Moshkovitz–Raz from incidence geometry: the off-diagonal consistency relation is
almost-transitive with error `β + d / |F|`.  The common-neighbor probability splits into the
bad event (at most `β`) and the event that the discrepancy polynomial vanishes at the sampled
point (at most `d / |F|` by Schwartz–Zippel).
-/
theorem almostTransitive
    (G :
      PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceGeometry
        (K := K) (F := F) (k := k) localPolynomial β d) :
    AlmostTransitive
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial)
      (β + (d : ℝ) / (Fintype.card F : ℝ)) := by
  intro i j hne hnonedge
  let BadW : PlowDimRepresentedHyperplaneIndex K F k → Prop :=
    G.bad i j hne hnonedge
  let ZeroW : PlowDimRepresentedHyperplaneIndex K F k → Prop := fun w =>
    commonNeighborEvent
        (plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial)
        i j w ∧ ¬ BadW w
  have hzero :
      eventProb ZeroW ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
    let := G.incidenceFintype i j hne hnonedge
    have hspot :
        eventProb (fun ω : G.Incidence i j hne hnonedge =>
          ZeroW (G.third i j hne hnonedge ω)) ≤
            (d : ℝ) / (Fintype.card F : ℝ) := by
      exact
        eventProb_polynomial_spotting_failure_le_degree_div_card
          (point := G.spotPoint i j hne hnonedge)
          (G.spotPoint_marginal i j hne hnonedge)
          (fun ω : G.Incidence i j hne hnonedge =>
            ZeroW (G.third i j hne hnonedge ω))
          (G.discrepancy i j hne hnonedge)
          (G.discrepancy_ne_zero i j hne hnonedge)
          (G.discrepancy_totalDegree_le i j hne hnonedge)
          (fun ω hω =>
            G.incidence_cover i j hne hnonedge ω hω.1 hω.2)
    rw [G.third_uniform i j hne hnonedge ZeroW] at hspot
    exact hspot
  exact
    commonNeighborProb_le_bad_add_zero
      (plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := k) localPolynomial)
      i j BadW ZeroW
      (fun w hcommon => by
        by_cases hbad : BadW w
        · exact Or.inl hbad
        · exact Or.inr ⟨hcommon, hbad⟩)
      (G.bad_event_bound i j hne hnonedge)
      hzero

end PlowDimFixedCoreSection8CanonicalCommonNeighborIncidenceGeometry

end

end
end PCP.MRLowDegree
