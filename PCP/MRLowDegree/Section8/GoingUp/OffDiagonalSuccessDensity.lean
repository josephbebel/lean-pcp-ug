import PCP.MRLowDegree.DimensionInduction.GoingUp.SuccessDensity
import PCP.MRLowDegree.Section8.GoingUp.OffDiagonalSpotting

/-!
# Going up with a density bound on successful samples

Versions of the going-up theorems of `PCP.MRLowDegree.Section8.GoingUp.AlmostTransitiveEndpoint`
and `PCP.MRLowDegree.Section8.GoingUp.OffDiagonalSpotting` (Sections 7 and 8 of Moshkovitz–Raz
(MR), *Sub-constant error low degree test of almost-linear size*) in which the density lower
bound `level ≤ density c sample` is required only on samples where both hyperplanes succeed and
`c` explains the pair, rather than on all explained samples.

The last theorem applies this to the sampler over nonzero hyperplanes of the manifold low-degree
test (`manifoldNonzeroBridgeSuccess`, `manifoldNonzeroBridgeConsistent` in
`PCP.MRLowDegree.Theorem21.NonzeroOffDiagonalBridge`), with density threshold `1 / |F|` and the
numerical condition in the form of MR Theorem 21.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {Core Point V Candidate K : Type*}

section AlmostTransitiveOnSuccess

variable [Fintype Core] [Nonempty Core]
variable [Fintype Point] [Nonempty Point]
variable [Fintype V] [Nonempty V] [DecidableEq V]
variable [Nonempty Candidate] [DecidableEq Candidate]

/--
The version of `exists_heavy_candidate_of_almostTransitive_goingUp_largePartCandidates_mrSampler`
in which the density lower bound `level ≤ density c sample` is assumed only on samples where both
hyperplanes succeed and `c` explains the pair. The conclusion is a hyperplane-pair list
certificate containing a candidate with `τ ≤ global c`.
-/
theorem exists_heavy_candidate_of_almostTransitive_goingUp_largePartCandidates_mrSampler_onSuccess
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
    (hExplains_success_le_density :
      ∀ (c : Candidate) (sample : (Core × Point) × (V × V)),
        twoHyperplaneSuccessEvent success sample →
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
  exact exists_heavy_candidate_of_hyperplanePairCertificate_goingUp_mrSampler_onSuccess
    (Core := Core) (Point := Point) (Hyper := V) (Candidate := Candidate)
    success E₀ pairExplains cert density global BadGeom BadPoly
    hε_pos hδPair_pos hH_pos hε_le hγ_nonneg hγ hExplains_success_le_density
    hnonedge_bad hBadGeom hBadPoly hBudget (by
      intro c _hc
      exact hvar c)

/--
The version of `exists_heavy_candidate_of_almostTransitive_goingUp_cliqueCandidates_mrSampler`
with the density lower bound assumed only on successful explained samples.
-/
theorem exists_heavy_candidate_of_almostTransitive_goingUp_cliqueCandidates_mrSampler_onSuccess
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
    (hExplains_success_le_density :
      ∀ (c : Candidate) (sample : (Core × Point) × (V × V)),
        twoHyperplaneSuccessEvent success sample →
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
  exact exists_heavy_candidate_of_almostTransitive_goingUp_largePartCandidates_mrSampler_onSuccess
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
    BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
    hExplains_success_le_density hnonedge_bad hBadGeom hBadPoly hBudget hvar

end AlmostTransitiveOnSuccess

section OffDiagonalSpottingOnSuccess

variable [Fintype Core] [Nonempty Core]
variable [Fintype Point] [Nonempty Point]
variable [Fintype V] [Nonempty V] [DecidableEq V]
variable [Nonempty Candidate] [DecidableEq Candidate]
variable [Field K] [Fintype K] [DecidableEq K]

/--
The version of `exists_heavy_candidate_of_offDiagonal_spotting_card_cliqueCandidates_mrSampler`
with the density lower bound assumed only on successful explained samples.
-/
theorem exists_heavy_candidate_of_offDiagonal_spotting_card_cliqueCandidates_mrSampler_onSuccess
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
    (hExplains_success_le_density :
      ∀ (c : Candidate) (sample : (Core × Point) × (V × V)),
        twoHyperplaneSuccessEvent success sample →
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
      BadAT spotPoint discrepancy hcoverAT ?_ hpoint hdisc_ne hdisc_deg
  · have hsymm0 : GraphSymmetric (offDiagonalRelation Consistent) :=
      graphSymmetric_offDiagonalRelation hsymmConsistent
    have hloop0 : GraphAdjLoopless (offDiagonalRelation Consistent) :=
      graphAdjLoopless_offDiagonalRelation
    exact exists_heavy_candidate_of_almostTransitive_goingUp_cliqueCandidates_mrSampler_onSuccess
      (Core := Core) (Point := Point) (V := V) (Candidate := Candidate)
      (εAT := βAT + (d : ℝ) / (Fintype.card K : ℝ))
      (α := α) (δPair := δPair) (level := level) (τ := τ)
      (ε := ε) (γ := γ) (βGeom := βGeom) (ζ := ζPoly) (H := H)
      success (offDiagonalRelation Consistent) pairExplains density global
      hAT hsymm0 hloop0 hα_nonneg hAT_budget hδPair_pos hδPair
      hcliqueCandidate BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
      hExplains_success_le_density hnonedge_bad hBadGeom hBadPoly hBudget hvar
  · intro u v hne hnon
    exact eventProb_vertex_le_of_card_le (BadAT u v) (hBadAT u v hne hnon)

end OffDiagonalSpottingOnSuccess

section ConcreteNonzeroBridge

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d₀ : ℕ}

/--
Going up for the sampler over nonzero hyperplanes of the manifold low-degree test with oracle
`A`. Assume polynomial spotting for inconsistent pairs as in
`exists_heavy_candidate_of_offDiagonal_spotting_card_cliqueCandidates_mrSampler` (with
`βAT + spotDeg / |F| ≤ α²`), an explaining polynomial for every large clique component, the
lower bound on `δ` of MR Theorem 21, `0 < ε ≤ 1 / |F| - τ`, and
`(4 / δPair) * (2δ / ε²) < γ² - (δPair + βGeom + ζPoly)`. Then some hyperplane-pair list
certificate contains a polynomial `P` whose global agreement with `B` is at least `τ`.
-/
theorem exists_heavy_globalPolynomial_of_nonzeroBridge_offDiagonal_spotting_card_baseLine_mrTheorem21Budget
    [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K] [Fintype Fˣ]
    [DecidableEq (MvPolynomial (Fin m) F)]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    {spotDim spotDeg : ℕ}
    (BadAT :
      ManifoldNonzeroHyper K m → ManifoldNonzeroHyper K m →
        ManifoldNonzeroHyper K m → Prop)
    (spotPoint :
      ManifoldNonzeroHyper K m → ManifoldNonzeroHyper K m →
        ManifoldNonzeroHyper K m → Fin spotDim → F)
    (discrepancy :
      ManifoldNonzeroHyper K m → ManifoldNonzeroHyper K m →
        MvPolynomial (Fin spotDim) F)
    {βAT α δPair τ ε γ βGeom ζPoly δ : ℝ}
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d₀ ≤ δ)
    (hcoverAT :
      ∀ u v w : ManifoldNonzeroHyper K m, u ≠ v →
        ¬ manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A u v →
          commonNeighborEvent
              (offDiagonalRelation
                (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
              u v w →
            BadAT u v w ∨
              MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : ManifoldNonzeroHyper K m, u ≠ v →
        ¬ manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A u v →
          (vertexEventCard (BadAT u v) : ℝ) ≤
            βAT * (Fintype.card (ManifoldNonzeroHyper K m) : ℝ))
    (hpoint :
      ∀ u v : ManifoldNonzeroHyper K m, u ≠ v →
        ¬ manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A u v →
          PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : ManifoldNonzeroHyper K m, u ≠ v →
        ¬ manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A u v →
          discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : ManifoldNonzeroHyper K m, u ≠ v →
        ¬ manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A u v →
          (discrepancy u v).totalDegree ≤ spotDeg)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (spotDeg : ℝ) / (Fintype.card F : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hcliqueCandidate :
      ∀ (Efinal : ManifoldNonzeroHyper K m → ManifoldNonzeroHyper K m → Prop)
        (_hdesc :
          ConcreteGraphDeletionDescendant α
            (offDiagonalRelation
              (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
            Efinal)
        (_hpart :
          ComponentGraphPartitionResult
            (offDiagonalRelation
              (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
            Efinal α)
        (i : Finset (ManifoldNonzeroHyper K m)),
          i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          (∀ u v : ManifoldNonzeroHyper K m,
            graphComponentPart Efinal u = i →
              graphComponentPart Efinal v = i → v ≠ u →
                graphAdj
                  (offDiagonalRelation
                    (manifoldNonzeroBridgeConsistent
                      (K := K) (F := F) (m := m) A))
                  u v) →
            ∃ P : MvPolynomial (Fin m) F, ∀ v : ManifoldNonzeroHyper K m,
              graphComponentPart Efinal v = i →
                manifoldNonzeroBridgeGlobalExplains
                  (K := K) (F := F) (m := m) A P v)
    (BadGeom BadPoly : ManifoldNonzeroBridgePairSample K F m → Prop)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / (Fintype.card F : ℝ) - τ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ :
      γ ≤ eventProb (oneHyperplaneSuccessEvent
        (manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A)))
    (hnonedge_bad :
      ∀ sample : ManifoldNonzeroBridgePairSample K F m,
        twoHyperplaneSuccessEvent
            (manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A) sample →
          ¬ offDiagonalRelation
              (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A)
              sample.2.1 sample.2.2 →
            BadPoly sample)
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly : eventProb BadPoly ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (2 * δ / ε ^ (2 : ℕ)) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly)) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation
          (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
        (manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A)
        δPair,
      ∃ P : MvPolynomial (Fin m) F,
        P ∈ cert.candidates ∧
          τ ≤ manifoldNonzeroBridgeGlobalDensity (F := F) B P := by
  have hH_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hrawBudget :
      (4 / δPair) *
          (1 / ((Fintype.card K : ℝ) * ε ^ (2 : ℕ))) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly) := by
    have hbudget_le :=
      subfieldLineSamplerBudget_le_two_delta_div_eps_sq_of_mrTheorem21
        (K := K) (F := F) (m := m) (d := d₀)
        hm hδ_bound hε_pos
    have hfactor_nonneg : 0 ≤ 4 / δPair := by
      positivity
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hbudget_le hfactor_nonneg) hBudget
  exact
    exists_heavy_candidate_of_offDiagonal_spotting_card_cliqueCandidates_mrSampler_onSuccess
      (Core := ManifoldNonzeroCore F)
      (Point := ManifoldAmbient F m)
      (V := ManifoldNonzeroHyper K m)
      (Candidate := MvPolynomial (Fin m) F)
      (K := F) (n := spotDim) (d := spotDeg)
      (success := manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A)
      (Consistent :=
        manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A)
      (pairExplains :=
        manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A)
      (density := fun P sample =>
        manifoldNonzeroBridgeSubfieldLineDensity (K := K) (F := F) B P sample)
      (global := fun P => manifoldNonzeroBridgeGlobalDensity (F := F) B P)
      (hsymmConsistent :=
        manifoldNonzeroBridgeConsistent_symm (K := K) (F := F) (m := m) A)
      BadAT spotPoint discrepancy
      hcoverAT hBadAT hpoint hdisc_ne hdisc_deg
      hα_nonneg hAT_budget hδPair_pos hδPair hcliqueCandidate
      BadGeom BadPoly hε_pos hH_pos hε_le hγ_nonneg hγ
      (by
        intro P sample hsuccess hexplains
        exact
          manifoldNonzeroBridgeSubfieldLineDensity_ge_inv_card_of_success_of_pairExplains
            (K := K) (F := F) (m := m) B A P sample hsuccess hexplains)
      hnonedge_bad hBadGeom hBadPoly hrawBudget
      (by
        intro P
        exact manifoldNonzeroBridgeSubfieldLineDensity_variance_le_inv_card
          (K := K) (F := F) (m := m) B P)

end ConcreteNonzeroBridge

end

end
end PCP.MRLowDegree
