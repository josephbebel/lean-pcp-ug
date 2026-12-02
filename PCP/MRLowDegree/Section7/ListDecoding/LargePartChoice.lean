import PCP.MRLowDegree.Section7.ListDecoding.FiniteTraceEndpoint

/-!
# Choosing candidates for the large parts of a partition

Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
gives, for each large clique separately, a global polynomial explaining that clique. The finite
list-decoding statement of Lemma 7.4 uses a function `candidateOfPart` assigning a candidate to
every part. This file makes that choice and states Lemma 7.4 with per-component existence
hypotheses: per large component
(`exists_hyperplanePairListCertificate_of_almostTransitive_largePartCandidates`), and per large
component that is a clique
(`exists_hyperplanePairListCertificate_of_almostTransitive_cliqueCandidates`).
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {V ι Candidate : Type*}

section Choice

variable [Fintype V] [Fintype ι] [Nonempty Candidate]

/--
If every large part (mass `≥ θ`) has a candidate explaining all its vertices, there is a
function `candidateOfPart` choosing such a candidate for every large part.
-/
theorem exists_candidateOfPart_of_largePart_candidate_exists
    (part : V → ι) (explains : Candidate → V → Prop) {θ : ℝ}
    (hlarge :
      ∀ i : ι, i ∈ largePartFinset part θ →
        ∃ c : Candidate, ∀ v : V, part v = i → explains c v) :
    ∃ candidateOfPart : ι → Candidate,
      ∀ (i : ι) (v : V), i ∈ largePartFinset part θ → part v = i →
        explains (candidateOfPart i) v := by
  classical
  let fallback : Candidate := Classical.choice inferInstance
  let candidateOfPart : ι → Candidate := fun i =>
    if hi : i ∈ largePartFinset part θ then
      Classical.choose (hlarge i hi)
    else
      fallback
  refine ⟨candidateOfPart, ?_⟩
  intro i v hi hv
  dsimp [candidateOfPart]
  rw [dite_eq_left hi]
  exact Classical.choose_spec (hlarge i hi) v hv

end Choice

section AlmostTransitiveListEndpoint

variable [Fintype V] [Nonempty V] [DecidableEq V]
variable [Nonempty Candidate] [DecidableEq Candidate]

omit [DecidableEq V] [Nonempty Candidate] [DecidableEq Candidate] in
/--
By the clique property of `ComponentGraphPartitionResult`, a statement producing an explaining
candidate for every large final component that is a clique of `E₀` gives an explaining
candidate for every large final component.
-/
theorem largePart_candidate_exists_of_componentResult_cliqueCandidate
    {E₀ Efinal : V → V → Prop} {α θ : ℝ}
    (R : ComponentGraphPartitionResult E₀ Efinal α)
    (explains : Candidate → V → Prop)
    (hcliqueCandidate :
      ∀ i : Finset V,
        i ∈ largePartFinset (graphComponentPart Efinal) θ →
        (∀ u v : V, graphComponentPart Efinal u = i →
          graphComponentPart Efinal v = i → v ≠ u → graphAdj E₀ u v) →
          ∃ c : Candidate, ∀ v : V,
            graphComponentPart Efinal v = i → explains c v) :
    ∀ i : Finset V,
      i ∈ largePartFinset (graphComponentPart Efinal) θ →
        ∃ c : Candidate, ∀ v : V,
          graphComponentPart Efinal v = i → explains c v := by
  intro i hi
  apply hcliqueCandidate i hi
  intro u v hu hv hne
  exact R.clique u v (hu.trans hv.symm) hne

/--
MR Lemma 7.4 certificate from per-large-component candidate existence.

As `exists_hyperplanePairListCertificate_of_almostTransitive`, but the hypothesis only asks,
for each large final component, for the existence of an explaining candidate; the function
`candidateOfPart` is chosen in the proof.
-/
theorem exists_hyperplanePairListCertificate_of_almostTransitive_largePartCandidates
    (E₀ : V → V → Prop) (explains : Candidate → V → Prop)
    {ε α δ : ℝ}
    (hAT : AlmostTransitive E₀ ε)
    (hsymm0 : GraphSymmetric E₀)
    (hloop0 : GraphAdjLoopless E₀)
    (hα_nonneg : 0 ≤ α) (hε_le : ε ≤ α ^ (2 : ℕ))
    (hδ_pos : 0 < δ) (hδ : 8 * α ≤ δ)
    (hlarge :
      ∀ Efinal : V → V → Prop,
        ConcreteGraphDeletionDescendant α E₀ Efinal →
        ComponentGraphPartitionResult E₀ Efinal α →
          ∀ i : Finset V,
            i ∈ largePartFinset (graphComponentPart Efinal) (δ / 4) →
              ∃ c : Candidate, ∀ v : V,
                graphComponentPart Efinal v = i → explains c v) :
    ∃ Efinal : V → V → Prop,
      ConcreteGraphDeletionDescendant α E₀ Efinal ∧
        ComponentGraphPartitionResult E₀ Efinal α ∧
          Nonempty (HyperplanePairListCertificate E₀ explains δ) := by
  apply exists_hyperplanePairListCertificate_of_almostTransitive
    (V := V) (Candidate := Candidate)
    E₀ explains hAT hsymm0 hloop0 hα_nonneg hε_le hδ_pos hδ
  intro Efinal hdesc hpart
  exact exists_candidateOfPart_of_largePart_candidate_exists
    (V := V) (ι := Finset V) (Candidate := Candidate)
    (part := graphComponentPart Efinal) explains
    (hlarge Efinal hdesc hpart)

/--
MR Lemma 7.4 certificate from a large-clique-to-candidate statement: if, for every reachable
final graph with a component partition, every large final component that is a clique of `E₀`
has a candidate explaining all its vertices, then there is a final graph whose large-component
candidates form a hyperplane-pair list certificate. This is the form in which Lemma 7.3 is
applied.
-/
theorem exists_hyperplanePairListCertificate_of_almostTransitive_cliqueCandidates
    (E₀ : V → V → Prop) (explains : Candidate → V → Prop)
    {ε α δ : ℝ}
    (hAT : AlmostTransitive E₀ ε)
    (hsymm0 : GraphSymmetric E₀)
    (hloop0 : GraphAdjLoopless E₀)
    (hα_nonneg : 0 ≤ α) (hε_le : ε ≤ α ^ (2 : ℕ))
    (hδ_pos : 0 < δ) (hδ : 8 * α ≤ δ)
    (hcliqueCandidate :
      ∀ (Efinal : V → V → Prop)
        (_hdesc : ConcreteGraphDeletionDescendant α E₀ Efinal)
        (_hpart : ComponentGraphPartitionResult E₀ Efinal α)
        (i : Finset V),
          i ∈ largePartFinset (graphComponentPart Efinal) (δ / 4) →
          (∀ u v : V, graphComponentPart Efinal u = i →
            graphComponentPart Efinal v = i → v ≠ u → graphAdj E₀ u v) →
            ∃ c : Candidate, ∀ v : V,
              graphComponentPart Efinal v = i → explains c v) :
    ∃ Efinal : V → V → Prop,
      ConcreteGraphDeletionDescendant α E₀ Efinal ∧
        ComponentGraphPartitionResult E₀ Efinal α ∧
          Nonempty (HyperplanePairListCertificate E₀ explains δ) := by
  apply exists_hyperplanePairListCertificate_of_almostTransitive_largePartCandidates
    (V := V) (Candidate := Candidate)
    E₀ explains hAT hsymm0 hloop0 hα_nonneg hε_le hδ_pos hδ
  intro Efinal hdesc hpart
  exact largePart_candidate_exists_of_componentResult_cliqueCandidate
    (V := V) (Candidate := Candidate)
    (E₀ := E₀) (Efinal := Efinal) (α := α) (θ := δ / 4)
    hpart explains (hcliqueCandidate Efinal hdesc hpart)

end AlmostTransitiveListEndpoint

end

end
end PCP.MRLowDegree
