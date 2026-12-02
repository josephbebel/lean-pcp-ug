import PCP.MRLowDegree.Section8.GoingUp.AlmostTransitiveEndpoint
import PCP.MRLowDegree.Section8.Spotting.AlmostTransitive

/-!
# Going up from polynomial spotting

The results of `PCP.MRLowDegree.Section8.GoingUp.OffDiagonalEndpoint` with the polynomial-zero
event made explicit, as in Lemma 7.1 of Moshkovitz–Raz (MR), *Sub-constant error low degree test
of almost-linear size*: every common neighbour of an inconsistent pair `u ≠ v` lies in a
bad-geometry event or is a zero, at a sampled point with marginal dominated by the uniform
distribution, of a nonzero discrepancy polynomial of total degree at most `d`. By
Schwartz–Zippel the zero event has probability at most `d / |K|`, so the graph is
`(βAT + d / |K|)`-almost-transitive. Each theorem concludes that some hyperplane-pair list
certificate contains a heavy candidate.
-/

namespace PCP.MRLowDegree
section


open PCP.Graph Probability

noncomputable section

variable {Core Point V Candidate K : Type*}

section Endpoint

variable [Fintype Core] [Nonempty Core]
variable [Fintype Point] [Nonempty Point]
variable [Fintype V] [Nonempty V] [DecidableEq V]
variable [Nonempty Candidate] [DecidableEq Candidate]
variable [Field K] [Fintype K] [DecidableEq K]

/--
Going up from polynomial spotting (MR Lemma 7.1 with Sections 7 and 8). Suppose `Consistent` is
symmetric; for every inconsistent pair `u ≠ v` the discrepancy polynomial is nonzero of total
degree at most `d`, the spot point has dominated marginal, and every common neighbour lies in
`BadAT u v` (probability at most `βAT`) or is a zero of the discrepancy; and
`βAT + d / |K| ≤ α²`. Together with the large-component and Section 8 hypotheses of
`exists_heavy_candidate_of_offDiagonal_bad_or_zero_goingUp`, some hyperplane-pair list
certificate contains a heavy candidate.
-/
theorem exists_heavy_candidate_of_offDiagonal_spotting_goingUp
    {n d : ℕ}
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT : V → V → V → Prop)
    (spotPoint : V → V → V → Fin n → K)
    (discrepancy : V → V → MvPolynomial (Fin n) K)
    {βAT α δPair γ βGeom ζPoly η : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (BadAT u v) ≤ βAT)
    (hpoint :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ d)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (d : ℝ) / (Fintype.card K : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α (offDiagonalRelation Consistent) Efinal →
        ComponentGraphPartitionResult (offDiagonalRelation Consistent) Efinal α →
          ∀ i : Finset V,
            i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              ∃ c : Candidate, ∀ v : V,
                graphComponentPart Efinal v = i → pairExplains c v)
    (Heavy : Candidate → Prop)
    (BadGeom BadPoly : (Core × Point) × (V × V) → Prop)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (V × V),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hη_nonneg : 0 ≤ η)
    (hBudget :
      (4 / δPair) * η < γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hNonheavy :
      ∀ c : Candidate, ¬ Heavy c →
        eventProb (pairSampleExplains
          (Core := Core) (Point := Point) pairExplains c) ≤ η) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent) pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ Heavy c := by
  have hAT :
      AlmostTransitive (offDiagonalRelation Consistent)
        (βAT + (d : ℝ) / (Fintype.card K : ℝ)) :=
    almostTransitive_offDiagonalRelation_of_raw_bad_or_spotting
      (V := V) (K := K) (Consistent := Consistent)
      BadAT spotPoint discrepancy hcoverAT hBadAT hpoint hdisc_ne hdisc_deg
  have hsymm0 : GraphSymmetric (offDiagonalRelation Consistent) :=
    graphSymmetric_offDiagonalRelation hsymmConsistent
  have hloop0 : GraphAdjLoopless (offDiagonalRelation Consistent) :=
    graphAdjLoopless_offDiagonalRelation
  exact exists_heavy_candidate_of_almostTransitive_goingUp_largePartCandidates
    (Core := Core) (Point := Point) (V := V) (Candidate := Candidate)
    success (offDiagonalRelation Consistent) pairExplains
    hAT hsymm0 hloop0 hα_nonneg hAT_budget hδPair_pos hδPair hlarge
    Heavy BadGeom BadPoly hγ_nonneg hγ hnonedge_bad hBadGeom hBadPoly
    hη_nonneg hBudget hNonheavy

/--
The version of `exists_heavy_candidate_of_offDiagonal_spotting_goingUp` with the sampler bound
of MR Corollary 5.6: the non-heavy hypothesis is replaced by the density lower bound `level` and
the variance bound `1 / H`, and the conclusion is a listed candidate with `τ ≤ global c`.
-/
theorem exists_heavy_candidate_of_offDiagonal_spotting_goingUp_mrSampler
    {n d : ℕ}
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT : V → V → V → Prop)
    (spotPoint : V → V → V → Fin n → K)
    (discrepancy : V → V → MvPolynomial (Fin n) K)
    {βAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (BadAT u v) ≤ βAT)
    (hpoint :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ d)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (d : ℝ) / (Fintype.card K : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α (offDiagonalRelation Consistent) Efinal →
        ComponentGraphPartitionResult (offDiagonalRelation Consistent) Efinal α →
          ∀ i : Finset V,
            i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              ∃ c : Candidate, ∀ v : V,
                graphComponentPart Efinal v = i → pairExplains c v)
    (BadGeom BadPoly : (Core × Point) × (V × V) → Prop)
    (hε_pos : 0 < ε) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (c : Candidate) (sample : (Core × Point) × (V × V)),
        pairSampleExplains (Core := Core) (Point := Point) pairExplains c sample →
          level ≤ density c sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (V × V),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hvar :
      ∀ c : Candidate,
        Probability.avg (fun sample : (Core × Point) × (V × V) =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent) pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ τ ≤ global c := by
  have hAT :
      AlmostTransitive (offDiagonalRelation Consistent)
        (βAT + (d : ℝ) / (Fintype.card K : ℝ)) :=
    almostTransitive_offDiagonalRelation_of_raw_bad_or_spotting
      (V := V) (K := K) (Consistent := Consistent)
      BadAT spotPoint discrepancy hcoverAT hBadAT hpoint hdisc_ne hdisc_deg
  have hsymm0 : GraphSymmetric (offDiagonalRelation Consistent) :=
    graphSymmetric_offDiagonalRelation hsymmConsistent
  have hloop0 : GraphAdjLoopless (offDiagonalRelation Consistent) :=
    graphAdjLoopless_offDiagonalRelation
  exact exists_heavy_candidate_of_almostTransitive_goingUp_largePartCandidates_mrSampler
    (Core := Core) (Point := Point) (V := V) (Candidate := Candidate)
    success (offDiagonalRelation Consistent) pairExplains density global
    hAT hsymm0 hloop0 hα_nonneg hAT_budget hδPair_pos hδPair hlarge
    BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ hExplains_le_density
    hnonedge_bad hBadGeom hBadPoly hBudget hvar

/--
The version of `exists_heavy_candidate_of_offDiagonal_spotting_goingUp_mrSampler` with the
large-component hypothesis in the form of MR Lemma 7.3: an explaining candidate is required only
for large components of the final graph that are cliques.
-/
theorem exists_heavy_candidate_of_offDiagonal_spotting_cliqueCandidates_mrSampler
    {n d : ℕ}
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT : V → V → V → Prop)
    (spotPoint : V → V → V → Fin n → K)
    (discrepancy : V → V → MvPolynomial (Fin n) K)
    {βAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (BadAT u v) ≤ βAT)
    (hpoint :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ d)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (d : ℝ) / (Fintype.card K : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hcliqueCandidate :
      ∀ (Efinal : V → V → Prop)
        (_hdesc :
          ConcreteGraphDeletionDescendant α (offDiagonalRelation Consistent) Efinal)
        (_hpart :
          ComponentGraphPartitionResult (offDiagonalRelation Consistent) Efinal α)
        (i : Finset V),
          i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          (∀ u v : V, graphComponentPart Efinal u = i →
            graphComponentPart Efinal v = i → v ≠ u →
              graphAdj (offDiagonalRelation Consistent) u v) →
            ∃ c : Candidate, ∀ v : V,
              graphComponentPart Efinal v = i → pairExplains c v)
    (BadGeom BadPoly : (Core × Point) × (V × V) → Prop)
    (hε_pos : 0 < ε) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (c : Candidate) (sample : (Core × Point) × (V × V)),
        pairSampleExplains (Core := Core) (Point := Point) pairExplains c sample →
          level ≤ density c sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (V × V),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hvar :
      ∀ c : Candidate,
        Probability.avg (fun sample : (Core × Point) × (V × V) =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent) pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ τ ≤ global c := by
  have hAT :
      AlmostTransitive (offDiagonalRelation Consistent)
        (βAT + (d : ℝ) / (Fintype.card K : ℝ)) :=
    almostTransitive_offDiagonalRelation_of_raw_bad_or_spotting
      (V := V) (K := K) (Consistent := Consistent)
      BadAT spotPoint discrepancy hcoverAT hBadAT hpoint hdisc_ne hdisc_deg
  have hsymm0 : GraphSymmetric (offDiagonalRelation Consistent) :=
    graphSymmetric_offDiagonalRelation hsymmConsistent
  have hloop0 : GraphAdjLoopless (offDiagonalRelation Consistent) :=
    graphAdjLoopless_offDiagonalRelation
  exact exists_heavy_candidate_of_almostTransitive_goingUp_cliqueCandidates_mrSampler
    (Core := Core) (Point := Point) (V := V) (Candidate := Candidate)
    (εAT := βAT + (d : ℝ) / (Fintype.card K : ℝ))
    (α := α) (δPair := δPair) (level := level) (τ := τ)
    (ε := ε) (γ := γ) (βGeom := βGeom) (ζ := ζPoly) (H := H)
    success (offDiagonalRelation Consistent) pairExplains density global
    hAT hsymm0 hloop0 hα_nonneg hAT_budget hδPair_pos hδPair
    hcliqueCandidate BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
    hExplains_le_density hnonedge_bad hBadGeom hBadPoly hBudget hvar

/--
The version of `exists_heavy_candidate_of_offDiagonal_spotting_goingUp` with the bad-geometry
bound stated as a count.
-/
theorem exists_heavy_candidate_of_offDiagonal_spotting_card_goingUp
    {n d : ℕ}
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT : V → V → V → Prop)
    (spotPoint : V → V → V → Fin n → K)
    (discrepancy : V → V → MvPolynomial (Fin n) K)
    {βAT α δPair γ βGeom ζPoly η : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (BadAT u v) : ℝ) ≤
          βAT * (Fintype.card V : ℝ))
    (hpoint :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ d)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (d : ℝ) / (Fintype.card K : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α (offDiagonalRelation Consistent) Efinal →
        ComponentGraphPartitionResult (offDiagonalRelation Consistent) Efinal α →
          ∀ i : Finset V,
            i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              ∃ c : Candidate, ∀ v : V,
                graphComponentPart Efinal v = i → pairExplains c v)
    (Heavy : Candidate → Prop)
    (BadGeom BadPoly : (Core × Point) × (V × V) → Prop)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (V × V),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hη_nonneg : 0 ≤ η)
    (hBudget :
      (4 / δPair) * η < γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hNonheavy :
      ∀ c : Candidate, ¬ Heavy c →
        eventProb (pairSampleExplains
          (Core := Core) (Point := Point) pairExplains c) ≤ η) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent) pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ Heavy c := by
  apply exists_heavy_candidate_of_offDiagonal_spotting_goingUp
    (Core := Core) (Point := Point) (V := V) (Candidate := Candidate) (K := K)
    (n := n) (d := d)
    success Consistent pairExplains hsymmConsistent
    BadAT spotPoint discrepancy hcoverAT ?_ hpoint hdisc_ne hdisc_deg
    hα_nonneg hAT_budget hδPair_pos hδPair hlarge
    Heavy BadGeom BadPoly hγ_nonneg hγ hnonedge_bad hBadGeom hBadPoly
    hη_nonneg hBudget hNonheavy
  intro u v hne hnon
  exact eventProb_vertex_le_of_card_le (BadAT u v) (hBadAT u v hne hnon)

/--
The version of `exists_heavy_candidate_of_offDiagonal_spotting_goingUp_mrSampler` with the
bad-geometry bound stated as a count.
-/
theorem exists_heavy_candidate_of_offDiagonal_spotting_card_goingUp_mrSampler
    {n d : ℕ}
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT : V → V → V → Prop)
    (spotPoint : V → V → V → Fin n → K)
    (discrepancy : V → V → MvPolynomial (Fin n) K)
    {βAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (BadAT u v) : ℝ) ≤
          βAT * (Fintype.card V : ℝ))
    (hpoint :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ d)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (d : ℝ) / (Fintype.card K : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α (offDiagonalRelation Consistent) Efinal →
        ComponentGraphPartitionResult (offDiagonalRelation Consistent) Efinal α →
          ∀ i : Finset V,
            i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              ∃ c : Candidate, ∀ v : V,
                graphComponentPart Efinal v = i → pairExplains c v)
    (BadGeom BadPoly : (Core × Point) × (V × V) → Prop)
    (hε_pos : 0 < ε) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (c : Candidate) (sample : (Core × Point) × (V × V)),
        pairSampleExplains (Core := Core) (Point := Point) pairExplains c sample →
          level ≤ density c sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (V × V),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hvar :
      ∀ c : Candidate,
        Probability.avg (fun sample : (Core × Point) × (V × V) =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent) pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ τ ≤ global c := by
  apply exists_heavy_candidate_of_offDiagonal_spotting_goingUp_mrSampler
    (Core := Core) (Point := Point) (V := V) (Candidate := Candidate) (K := K)
    (n := n) (d := d)
    success Consistent pairExplains density global hsymmConsistent
    BadAT spotPoint discrepancy hcoverAT ?_ hpoint hdisc_ne hdisc_deg
    hα_nonneg hAT_budget hδPair_pos hδPair hlarge
    BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ hExplains_le_density
    hnonedge_bad hBadGeom hBadPoly hBudget hvar
  intro u v hne hnon
  exact eventProb_vertex_le_of_card_le (BadAT u v) (hBadAT u v hne hnon)

/--
The version of `exists_heavy_candidate_of_offDiagonal_spotting_cliqueCandidates_mrSampler` with
the bad-geometry bound stated as a count. This is the form closest to the paper's proof.
-/
theorem exists_heavy_candidate_of_offDiagonal_spotting_card_cliqueCandidates_mrSampler
    {n d : ℕ}
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT : V → V → V → Prop)
    (spotPoint : V → V → V → Fin n → K)
    (discrepancy : V → V → MvPolynomial (Fin n) K)
    {βAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (BadAT u v) : ℝ) ≤
          βAT * (Fintype.card V : ℝ))
    (hpoint :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ d)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (d : ℝ) / (Fintype.card K : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hcliqueCandidate :
      ∀ (Efinal : V → V → Prop)
        (_hdesc :
          ConcreteGraphDeletionDescendant α (offDiagonalRelation Consistent) Efinal)
        (_hpart :
          ComponentGraphPartitionResult (offDiagonalRelation Consistent) Efinal α)
        (i : Finset V),
          i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          (∀ u v : V, graphComponentPart Efinal u = i →
            graphComponentPart Efinal v = i → v ≠ u →
              graphAdj (offDiagonalRelation Consistent) u v) →
            ∃ c : Candidate, ∀ v : V,
              graphComponentPart Efinal v = i → pairExplains c v)
    (BadGeom BadPoly : (Core × Point) × (V × V) → Prop)
    (hε_pos : 0 < ε) (hH_pos : 0 < H)
    (hε_le : ε ≤ level - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hExplains_le_density :
      ∀ (c : Candidate) (sample : (Core × Point) × (V × V)),
        pairSampleExplains (Core := Core) (Point := Point) pairExplains c sample →
          level ≤ density c sample)
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (V × V),
        twoHyperplaneSuccessEvent success sample →
          ¬ offDiagonalRelation Consistent sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly))
    (hvar :
      ∀ c : Candidate,
        Probability.avg (fun sample : (Core × Point) × (V × V) =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation Consistent) pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ τ ≤ global c := by
  apply exists_heavy_candidate_of_offDiagonal_spotting_cliqueCandidates_mrSampler
    (Core := Core) (Point := Point) (V := V) (Candidate := Candidate) (K := K)
    (n := n) (d := d)
    success Consistent pairExplains density global hsymmConsistent
    BadAT spotPoint discrepancy hcoverAT ?_ hpoint hdisc_ne hdisc_deg
    hα_nonneg hAT_budget hδPair_pos hδPair hcliqueCandidate
    BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ hExplains_le_density
    hnonedge_bad hBadGeom hBadPoly hBudget hvar
  intro u v hne hnon
  exact eventProb_vertex_le_of_card_le (BadAT u v) (hBadAT u v hne hnon)

end Endpoint

end

end
end PCP.MRLowDegree
