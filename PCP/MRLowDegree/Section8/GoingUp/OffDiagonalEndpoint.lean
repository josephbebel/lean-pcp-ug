import PCP.MRLowDegree.Section8.GoingUp.AlmostTransitiveEndpoint
import PCP.MRLowDegree.Section8.GoingUp.ConsistencyGraph

/-!
# Going up from a bad-or-zero cover of common neighbours

Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*, Lemma 7.1, proves
that the hyperplane consistency graph is almost transitive by covering every common neighbour of
a nonedge by a bad-geometry event or a polynomial-zero (spotting) event. This file combines that
cover, for the off-diagonal graph `offDiagonalRelation Consistent`, with the Raz–Safra deletion
process, the large-component candidates and the Section 8 going-up argument of
`PCP.MRLowDegree.Section8.GoingUp.AlmostTransitiveEndpoint`. Each theorem concludes that some
hyperplane-pair list certificate contains a heavy candidate; the variants state the event bounds
as probabilities or as counts, and the non-heavy bound abstractly or through the sampler
variance (MR Corollary 5.6).
-/

namespace PCP.MRLowDegree
section


open PCP.Graph Probability

noncomputable section

variable {Core Point V Candidate : Type*}

section Endpoint

variable [Fintype Core] [Nonempty Core]
variable [Fintype Point] [Nonempty Point]
variable [Fintype V] [Nonempty V] [DecidableEq V]
variable [Nonempty Candidate] [DecidableEq Candidate]

/--
Going up for an off-diagonal consistency graph. Suppose `Consistent` is symmetric and, for every
inconsistent pair `u ≠ v`, every common neighbour lies in `BadAT u v` or `ZeroAT u v`, of
probabilities at most `βAT` and `ζAT` with `βAT + ζAT ≤ α²` (MR Lemma 7.1). Suppose every large
component of every final graph of the deletion process is explained by a candidate, and the
Section 8 hypotheses of `exists_heavy_candidate_of_almostTransitive_goingUp` hold. Then some
hyperplane-pair list certificate contains a heavy candidate.
-/
theorem exists_heavy_candidate_of_offDiagonal_bad_or_zero_goingUp
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT ZeroAT : V → V → V → Prop)
    {βAT ζAT α δPair γ βGeom ζPoly η : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨ ZeroAT u v w)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (BadAT u v) ≤ βAT)
    (hZeroAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (ZeroAT u v) ≤ ζAT)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : βAT + ζAT ≤ α ^ (2 : ℕ))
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
      AlmostTransitive (offDiagonalRelation Consistent) (βAT + ζAT) :=
    almostTransitive_offDiagonalRelation_of_raw_bad_or_zero
      (V := V) (Consistent := Consistent)
      BadAT ZeroAT hcoverAT hBadAT hZeroAT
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
The version of `exists_heavy_candidate_of_offDiagonal_bad_or_zero_goingUp` with the sampler
bound of MR Corollary 5.6: the non-heavy hypothesis is replaced by the density lower bound
`level` and the variance bound `1 / H`, and the conclusion is a listed candidate with
`τ ≤ global c`.
-/
theorem exists_heavy_candidate_of_offDiagonal_bad_or_zero_goingUp_mrSampler
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT ZeroAT : V → V → V → Prop)
    {βAT ζAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨ ZeroAT u v w)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (BadAT u v) ≤ βAT)
    (hZeroAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (ZeroAT u v) ≤ ζAT)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : βAT + ζAT ≤ α ^ (2 : ℕ))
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
      AlmostTransitive (offDiagonalRelation Consistent) (βAT + ζAT) :=
    almostTransitive_offDiagonalRelation_of_raw_bad_or_zero
      (V := V) (Consistent := Consistent)
      BadAT ZeroAT hcoverAT hBadAT hZeroAT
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
The version of `exists_heavy_candidate_of_offDiagonal_bad_or_zero_goingUp_mrSampler` with the
large-component hypothesis in the form of MR Lemma 7.3: an explaining candidate is required only
for large components of the final graph that are cliques.
-/
theorem exists_heavy_candidate_of_offDiagonal_bad_or_zero_cliqueCandidates_mrSampler
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT ZeroAT : V → V → V → Prop)
    {βAT ζAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨ ZeroAT u v w)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (BadAT u v) ≤ βAT)
    (hZeroAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (ZeroAT u v) ≤ ζAT)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : βAT + ζAT ≤ α ^ (2 : ℕ))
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
      AlmostTransitive (offDiagonalRelation Consistent) (βAT + ζAT) :=
    almostTransitive_offDiagonalRelation_of_raw_bad_or_zero
      (V := V) (Consistent := Consistent)
      BadAT ZeroAT hcoverAT hBadAT hZeroAT
  have hsymm0 : GraphSymmetric (offDiagonalRelation Consistent) :=
    graphSymmetric_offDiagonalRelation hsymmConsistent
  have hloop0 : GraphAdjLoopless (offDiagonalRelation Consistent) :=
    graphAdjLoopless_offDiagonalRelation
  exact exists_heavy_candidate_of_almostTransitive_goingUp_cliqueCandidates_mrSampler
    (Core := Core) (Point := Point) (V := V) (Candidate := Candidate)
    (εAT := βAT + ζAT) (α := α) (δPair := δPair)
    (level := level) (τ := τ) (ε := ε) (γ := γ)
    (βGeom := βGeom) (ζ := ζPoly) (H := H)
    success (offDiagonalRelation Consistent) pairExplains density global
    hAT hsymm0 hloop0 hα_nonneg hAT_budget hδPair_pos hδPair
    hcliqueCandidate BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
    hExplains_le_density hnonedge_bad hBadGeom hBadPoly hBudget hvar

/--
The version of `exists_heavy_candidate_of_offDiagonal_bad_or_zero_goingUp` with the bad-geometry
and polynomial-zero bounds stated as counts: at most `βAT * |V|` and `ζAT * |V|` elements for each
inconsistent pair.
-/
theorem exists_heavy_candidate_of_offDiagonal_bad_or_zero_card_goingUp
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT ZeroAT : V → V → V → Prop)
    {βAT ζAT α δPair γ βGeom ζPoly η : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨ ZeroAT u v w)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (BadAT u v) : ℝ) ≤
          βAT * (Fintype.card V : ℝ))
    (hZeroAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (ZeroAT u v) : ℝ) ≤
          ζAT * (Fintype.card V : ℝ))
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : βAT + ζAT ≤ α ^ (2 : ℕ))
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
      AlmostTransitive (offDiagonalRelation Consistent) (βAT + ζAT) :=
    almostTransitive_offDiagonalRelation_of_raw_bad_or_zero_card_bounds
      (V := V) (Consistent := Consistent)
      BadAT ZeroAT hcoverAT hBadAT hZeroAT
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
The version of `exists_heavy_candidate_of_offDiagonal_bad_or_zero_goingUp_mrSampler` with the
bad-geometry and polynomial-zero bounds stated as counts.
-/
theorem exists_heavy_candidate_of_offDiagonal_bad_or_zero_card_goingUp_mrSampler
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT ZeroAT : V → V → V → Prop)
    {βAT ζAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨ ZeroAT u v w)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (BadAT u v) : ℝ) ≤
          βAT * (Fintype.card V : ℝ))
    (hZeroAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (ZeroAT u v) : ℝ) ≤
          ζAT * (Fintype.card V : ℝ))
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : βAT + ζAT ≤ α ^ (2 : ℕ))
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
      AlmostTransitive (offDiagonalRelation Consistent) (βAT + ζAT) :=
    almostTransitive_offDiagonalRelation_of_raw_bad_or_zero_card_bounds
      (V := V) (Consistent := Consistent)
      BadAT ZeroAT hcoverAT hBadAT hZeroAT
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
The version of `exists_heavy_candidate_of_offDiagonal_bad_or_zero_cliqueCandidates_mrSampler`
with the bad-geometry and polynomial-zero bounds stated as counts.
-/
theorem exists_heavy_candidate_of_offDiagonal_bad_or_zero_card_cliqueCandidates_mrSampler
    (success : Core → V → Point → Prop)
    (Consistent : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    (hsymmConsistent :
      ∀ u v : V, Consistent u v → Consistent v u)
    (BadAT ZeroAT : V → V → V → Prop)
    {βAT ζAT α δPair level τ ε γ βGeom ζPoly H : ℝ}
    (hcoverAT :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          BadAT u v w ∨ ZeroAT u v w)
    (hBadAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (BadAT u v) : ℝ) ≤
          βAT * (Fintype.card V : ℝ))
    (hZeroAT :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (ZeroAT u v) : ℝ) ≤
          ζAT * (Fintype.card V : ℝ))
    (hα_nonneg : 0 ≤ α)
    (hAT_budget : βAT + ζAT ≤ α ^ (2 : ℕ))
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
      AlmostTransitive (offDiagonalRelation Consistent) (βAT + ζAT) :=
    almostTransitive_offDiagonalRelation_of_raw_bad_or_zero_card_bounds
      (V := V) (Consistent := Consistent)
      BadAT ZeroAT hcoverAT hBadAT hZeroAT
  have hsymm0 : GraphSymmetric (offDiagonalRelation Consistent) :=
    graphSymmetric_offDiagonalRelation hsymmConsistent
  have hloop0 : GraphAdjLoopless (offDiagonalRelation Consistent) :=
    graphAdjLoopless_offDiagonalRelation
  exact exists_heavy_candidate_of_almostTransitive_goingUp_cliqueCandidates_mrSampler
    (Core := Core) (Point := Point) (V := V) (Candidate := Candidate)
    (εAT := βAT + ζAT) (α := α) (δPair := δPair)
    (level := level) (τ := τ) (ε := ε) (γ := γ)
    (βGeom := βGeom) (ζ := ζPoly) (H := H)
    success (offDiagonalRelation Consistent) pairExplains density global
    hAT hsymm0 hloop0 hα_nonneg hAT_budget hδPair_pos hδPair
    hcliqueCandidate BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
    hExplains_le_density hnonedge_bad hBadGeom hBadPoly hBudget hvar

end Endpoint

end

end
end PCP.MRLowDegree
