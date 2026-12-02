import PCP.MRLowDegree.Section7.ListDecoding.LargePartChoice
import PCP.MRLowDegree.DimensionInduction.GoingUp.ListDecoding

/-!
# Going up from an almost-transitive consistency graph

The finite part of Sections 7 and 8 of Moshkovitz–Raz (MR), *Sub-constant error low degree test
of almost-linear size*. If the consistency graph on hyperplanes is almost transitive, the
Raz–Safra deletion process of Section 7 yields a final graph whose components partition the
vertices; if every large component is explained by one global candidate, these candidates form a
hyperplane-pair list certificate (`exists_hyperplanePairListCertificate_of_almostTransitive`).
The going-up list-decoding argument of Section 8
(`PCP.MRLowDegree.DimensionInduction.GoingUp.ListDecoding`) then finds a heavy candidate on the
list.

The theorems differ in the form of the large-component hypothesis (a selector for all large
components, an explaining candidate for each, or one for each large component that is a clique)
and in the form of the non-heavy bound (an abstract rarity bound `η`, or the sampler variance
bound `1 / H` of MR Corollary 5.6, under which heavy means `τ ≤ global c`).
-/

namespace PCP.MRLowDegree
section


open PCP.Graph Probability

noncomputable section

variable {Core Point V Candidate : Type*}

section AlmostTransitiveGoingUp

variable [Fintype Core] [Nonempty Core]
variable [Fintype Point] [Nonempty Point]
variable [Fintype V] [Nonempty V] [DecidableEq V]
variable [DecidableEq Candidate]

/--
Going up from an almost-transitive graph. Suppose `E₀` is symmetric, loopless and
`ε`-almost-transitive with `ε ≤ α²`, `8α ≤ δPair`, and, for every final graph of the deletion
process, some selector explains every large component (`hlarge`). Suppose further that one
hyperplane succeeds with probability at least `γ ≥ 0`, successful nonedge samples lie in
`BadPoly`, the bad events have probabilities at most `βGeom` and `ζ`, every non-heavy candidate
explains a sample with probability at most `η`, and `(4 / δPair) * η < γ² - (δPair + βGeom + ζ)`.
Then some hyperplane-pair list certificate contains a heavy candidate.
-/
theorem exists_heavy_candidate_of_almostTransitive_goingUp
    (success : Core → V → Point → Prop)
    (E₀ : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    {ε α δPair γ βGeom ζ η : ℝ}
    (hAT : AlmostTransitive E₀ ε)
    (hsymm0 : GraphSymmetric E₀)
    (hloop0 : GraphAdjLoopless E₀)
    (hα_nonneg : 0 ≤ α) (hε_le : ε ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair) (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α E₀ Efinal →
        ComponentGraphPartitionResult E₀ Efinal α →
          ∃ candidateOfPart : Finset V → Candidate,
            ∀ (i : Finset V) (v : V),
              i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              graphComponentPart Efinal v = i →
                pairExplains (candidateOfPart i) v)
    (Heavy : Candidate → Prop)
    (BadGeom BadPoly : (Core × Point) × (V × V) → Prop)
    (hγ_nonneg : 0 ≤ γ)
    (hγ : γ ≤ eventProb (oneHyperplaneSuccessEvent success))
    (hnonedge_bad :
      ∀ sample : (Core × Point) × (V × V),
        twoHyperplaneSuccessEvent success sample →
          ¬ E₀ sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hη_nonneg : 0 ≤ η)
    (hBudget : (4 / δPair) * η < γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (hNonheavy :
      ∀ c : Candidate, ¬ Heavy c →
        eventProb (pairSampleExplains
          (Core := Core) (Point := Point) pairExplains c) ≤ η) :
    ∃ cert : HyperplanePairListCertificate E₀ pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ Heavy c := by
  rcases exists_hyperplanePairListCertificate_of_almostTransitive
      (V := V) (Candidate := Candidate)
      E₀ pairExplains hAT hsymm0 hloop0 hα_nonneg hε_le
      hδPair_pos hδPair hlarge with
    ⟨_Efinal, _hdesc, _hpart, hcert_nonempty⟩
  rcases hcert_nonempty with ⟨cert⟩
  refine ⟨cert, ?_⟩
  exact exists_heavy_candidate_of_hyperplanePairCertificate_goingUp
    (Core := Core) (Point := Point) (Hyper := V) (Candidate := Candidate)
    success E₀ pairExplains cert Heavy BadGeom BadPoly
    hγ_nonneg hγ hnonedge_bad hBadGeom hBadPoly hη_nonneg hBudget
    (by
      intro c _hc hnotHeavy
      exact hNonheavy c hnotHeavy)

/--
The version of `exists_heavy_candidate_of_almostTransitive_goingUp` with the sampler bound of MR
Corollary 5.6: if the density of every candidate is at least `level` on the samples it explains
and has variance at most `1 / H` around `global c`, and
`(4 / δPair) * (1 / (H * ε²)) < γ² - (δPair + βGeom + ζ)` with `0 < ε ≤ level - τ`, then some
hyperplane-pair list certificate contains a candidate with `τ ≤ global c`.
-/
theorem exists_heavy_candidate_of_almostTransitive_goingUp_mrSampler
    (success : Core → V → Point → Prop)
    (E₀ : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    {εAT α δPair level τ ε γ βGeom ζ H : ℝ}
    (hAT : AlmostTransitive E₀ εAT)
    (hsymm0 : GraphSymmetric E₀)
    (hloop0 : GraphAdjLoopless E₀)
    (hα_nonneg : 0 ≤ α) (hεAT_le : εAT ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair) (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α E₀ Efinal →
        ComponentGraphPartitionResult E₀ Efinal α →
          ∃ candidateOfPart : Finset V → Candidate,
            ∀ (i : Finset V) (v : V),
              i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
              graphComponentPart Efinal v = i →
                pairExplains (candidateOfPart i) v)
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
          ¬ E₀ sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (hvar :
      ∀ c : Candidate,
        Probability.avg (fun sample : (Core × Point) × (V × V) =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate E₀ pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ τ ≤ global c := by
  rcases exists_hyperplanePairListCertificate_of_almostTransitive
      (V := V) (Candidate := Candidate)
      E₀ pairExplains hAT hsymm0 hloop0 hα_nonneg hεAT_le
      hδPair_pos hδPair hlarge with
    ⟨_Efinal, _hdesc, _hpart, hcert_nonempty⟩
  rcases hcert_nonempty with ⟨cert⟩
  refine ⟨cert, ?_⟩
  exact exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler
    (Core := Core) (Point := Point) (Hyper := V) (Candidate := Candidate)
    success E₀ pairExplains cert density global BadGeom BadPoly
    hε_pos hδPair_pos hH_pos hε_le hγ_nonneg hγ hExplains_le_density
    hnonedge_bad hBadGeom hBadPoly hBudget (by
      intro c _hc
      exact hvar c)

variable [Nonempty Candidate]

/--
The version of `exists_heavy_candidate_of_almostTransitive_goingUp` in which `hlarge` asks, for
every final graph of the deletion process and every large component, for one candidate
explaining all its vertices; the selector is then chosen from these.
-/
theorem exists_heavy_candidate_of_almostTransitive_goingUp_largePartCandidates
    (success : Core → V → Point → Prop)
    (E₀ : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    {ε α δPair γ βGeom ζ η : ℝ}
    (hAT : AlmostTransitive E₀ ε)
    (hsymm0 : GraphSymmetric E₀)
    (hloop0 : GraphAdjLoopless E₀)
    (hα_nonneg : 0 ≤ α) (hε_le : ε ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair) (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α E₀ Efinal →
        ComponentGraphPartitionResult E₀ Efinal α →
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
          ¬ E₀ sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hη_nonneg : 0 ≤ η)
    (hBudget : (4 / δPair) * η < γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (hNonheavy :
      ∀ c : Candidate, ¬ Heavy c →
        eventProb (pairSampleExplains
          (Core := Core) (Point := Point) pairExplains c) ≤ η) :
    ∃ cert : HyperplanePairListCertificate E₀ pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ Heavy c := by
  rcases exists_hyperplanePairListCertificate_of_almostTransitive_largePartCandidates
      (V := V) (Candidate := Candidate)
      E₀ pairExplains hAT hsymm0 hloop0 hα_nonneg hε_le
      hδPair_pos hδPair hlarge with
    ⟨_Efinal, _hdesc, _hpart, hcert_nonempty⟩
  rcases hcert_nonempty with ⟨cert⟩
  refine ⟨cert, ?_⟩
  exact exists_heavy_candidate_of_hyperplanePairCertificate_goingUp
    (Core := Core) (Point := Point) (Hyper := V) (Candidate := Candidate)
    success E₀ pairExplains cert Heavy BadGeom BadPoly
    hγ_nonneg hγ hnonedge_bad hBadGeom hBadPoly hη_nonneg hBudget
    (by
      intro c _hc hnotHeavy
      exact hNonheavy c hnotHeavy)

/--
The version of `exists_heavy_candidate_of_almostTransitive_goingUp_mrSampler` with an explaining
candidate for each large component, as in
`exists_heavy_candidate_of_almostTransitive_goingUp_largePartCandidates`.
-/
theorem exists_heavy_candidate_of_almostTransitive_goingUp_largePartCandidates_mrSampler
    (success : Core → V → Point → Prop)
    (E₀ : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    {εAT α δPair level τ ε γ βGeom ζ H : ℝ}
    (hAT : AlmostTransitive E₀ εAT)
    (hsymm0 : GraphSymmetric E₀)
    (hloop0 : GraphAdjLoopless E₀)
    (hα_nonneg : 0 ≤ α) (hεAT_le : εAT ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair) (hδPair : 8 * α ≤ δPair)
    (hlarge :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α E₀ Efinal →
        ComponentGraphPartitionResult E₀ Efinal α →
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
          ¬ E₀ sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (hvar :
      ∀ c : Candidate,
        Probability.avg (fun sample : (Core × Point) × (V × V) =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate E₀ pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ τ ≤ global c := by
  rcases exists_hyperplanePairListCertificate_of_almostTransitive_largePartCandidates
      (V := V) (Candidate := Candidate)
      E₀ pairExplains hAT hsymm0 hloop0 hα_nonneg hεAT_le
      hδPair_pos hδPair hlarge with
    ⟨_Efinal, _hdesc, _hpart, hcert_nonempty⟩
  rcases hcert_nonempty with ⟨cert⟩
  refine ⟨cert, ?_⟩
  exact exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler
    (Core := Core) (Point := Point) (Hyper := V) (Candidate := Candidate)
    success E₀ pairExplains cert density global BadGeom BadPoly
    hε_pos hδPair_pos hH_pos hε_le hγ_nonneg hγ hExplains_le_density
    hnonedge_bad hBadGeom hBadPoly hBudget (by
      intro c _hc
      exact hvar c)

/--
The version of `exists_heavy_candidate_of_almostTransitive_goingUp_largePartCandidates_mrSampler`
with the hypothesis in the form of MR Lemma 7.3: an explaining candidate is required only for
large components of the final graph that are cliques in `E₀`.
-/
theorem exists_heavy_candidate_of_almostTransitive_goingUp_cliqueCandidates_mrSampler
    (success : Core → V → Point → Prop)
    (E₀ : V → V → Prop)
    (pairExplains : Candidate → V → Prop)
    (density : Candidate → (Core × Point) × (V × V) → ℝ)
    (global : Candidate → ℝ)
    {εAT α δPair level τ ε γ βGeom ζ H : ℝ}
    (hAT : AlmostTransitive E₀ εAT)
    (hsymm0 : GraphSymmetric E₀)
    (hloop0 : GraphAdjLoopless E₀)
    (hα_nonneg : 0 ≤ α) (hεAT_le : εAT ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair) (hδPair : 8 * α ≤ δPair)
    (hcliqueCandidate :
      ∀ (Efinal : V → V → Prop)
        (_hdesc : ConcreteGraphDeletionDescendant α E₀ Efinal)
        (_hpart : ComponentGraphPartitionResult E₀ Efinal α)
        (i : Finset V),
          i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          (∀ u v : V, graphComponentPart Efinal u = i →
            graphComponentPart Efinal v = i → v ≠ u → graphAdj E₀ u v) →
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
          ¬ E₀ sample.2.1 sample.2.2 → BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζ)
    (hBudget :
      (4 / δPair) * (1 / (H * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζ))
    (hvar :
      ∀ c : Candidate,
        Probability.avg (fun sample : (Core × Point) × (V × V) =>
          (density c sample - global c) ^ (2 : ℕ)) ≤ 1 / H) :
    ∃ cert : HyperplanePairListCertificate E₀ pairExplains δPair,
      ∃ c : Candidate, c ∈ cert.candidates ∧ τ ≤ global c := by
  exact exists_heavy_candidate_of_almostTransitive_goingUp_largePartCandidates_mrSampler
    (Core := Core) (Point := Point) (V := V) (Candidate := Candidate)
    (εAT := εAT) (α := α) (δPair := δPair)
    (level := level) (τ := τ) (ε := ε) (γ := γ)
    (βGeom := βGeom) (ζ := ζ) (H := H)
    success E₀ pairExplains density global
    hAT hsymm0 hloop0 hα_nonneg hεAT_le hδPair_pos hδPair
    (by
      intro Efinal hdesc hpart
      exact largePart_candidate_exists_of_componentResult_cliqueCandidate
        (V := V) (Candidate := Candidate)
        (E₀ := E₀) (Efinal := Efinal) (α := α) (θ := δPair / 4)
        hpart pairExplains (hcliqueCandidate Efinal hdesc hpart))
    BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ hExplains_le_density
    hnonedge_bad hBadGeom hBadPoly hBudget hvar

end AlmostTransitiveGoingUp

end

end
end PCP.MRLowDegree
