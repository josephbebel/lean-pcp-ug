import PCP.LDT.GraphDeletion.FiniteTraceStageAccounting
import PCP.MRLowDegree.Section7.ListDecoding.GraphPartition

/-!
# Hyperplane-pair list decoding with a property of the candidates

The finite part of Lemma 7.4 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of
almost-linear size*, is proved in `PCP.MRLowDegree.Section7.ListDecoding.HyperplanePairs`; the
resulting certificate records only the list and its probability guarantees. Section 8 also uses
that every listed candidate satisfies the degree bound of Lemma 7.3.

This module proves the corresponding statement for an arbitrary property `Good`: if every large
part of the partition has an explaining candidate satisfying `Good`, there is a certificate all
of whose candidates satisfy `Good`. Section 8 takes `Good` to be the candidate-degree bound.
-/

namespace PCP.MRLowDegree
section


open PCP.Graph Probability

noncomputable section

variable {V ι Candidate : Type*}

section CandidateChoice

variable [Fintype V] [Fintype ι] [Nonempty Candidate]

/--
If every large part (mass `≥ θ`) has a candidate satisfying `Good` that explains all its
vertices, there is a choice `candidateOfPart` of such a candidate for every large part.
-/
theorem exists_candidateOfPart_of_largePart_candidate_exists_with_property
    (part : V → ι) (explains : Candidate → V → Prop) (Good : Candidate → Prop)
    {θ : ℝ}
    (hlarge :
      ∀ i : ι, i ∈ largePartFinset part θ →
        ∃ c : Candidate,
          Good c ∧ ∀ v : V, part v = i → explains c v) :
    ∃ candidateOfPart : ι → Candidate,
      (∀ i : ι, i ∈ largePartFinset part θ → Good (candidateOfPart i)) ∧
        ∀ (i : ι) (v : V), i ∈ largePartFinset part θ → part v = i →
          explains (candidateOfPart i) v := by
  classical
  let fallback : Candidate := Classical.choice inferInstance
  let candidateOfPart : ι → Candidate := fun i =>
    if hi : i ∈ largePartFinset part θ then
      Classical.choose (hlarge i hi)
    else
      fallback
  refine ⟨candidateOfPart, ?_, ?_⟩
  · intro i hi
    dsimp [candidateOfPart]
    rw [dite_eq_left hi]
    exact (Classical.choose_spec (hlarge i hi)).1
  · intro i v hi hv
    dsimp [candidateOfPart]
    rw [dite_eq_left hi]
    exact (Classical.choose_spec (hlarge i hi)).2 v hv

end CandidateChoice

section CandidateList

variable [Fintype V] [Fintype ι] [DecidableEq Candidate]

/--
Membership in the large-part image list preserves any property known for the
selected candidate of each large part.
-/
theorem good_of_mem_largePartCandidates
    (part : V → ι) (candidateOfPart : ι → Candidate) (Good : Candidate → Prop)
    {δ : ℝ}
    (hgood :
      ∀ i : ι, i ∈ largePartFinset part (δ / 4) → Good (candidateOfPart i)) :
    ∀ c : Candidate, c ∈ largePartCandidates part δ candidateOfPart → Good c := by
  classical
  intro c hc
  rcases Finset.mem_image.mp hc with ⟨i, hi, hic⟩
  rw [← hic]
  exact hgood i hi

end CandidateList

section PartitionCertificate

variable [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]
variable [Nonempty Candidate] [DecidableEq Candidate]

/--
MR Lemma 7.4 from a partition, keeping a property of the candidates: under the hypotheses of
`hyperplanePairListCertificateOfPartition`, with explaining candidates satisfying `Good`, there
is a hyperplane-pair list certificate all of whose candidates satisfy `Good`.
-/
theorem exists_hyperplanePairListCertificateOfPartition_with_property
    (E : V → V → Prop) (part : V → ι)
    (explains : Candidate → V → Prop) (Good : Candidate → Prop) {η δ : ℝ}
    (hδ_pos : 0 < δ)
    (hpartition :
      eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ η)
    (hη : η ≤ 3 * δ / 4)
    (hlarge :
      ∀ i : ι, i ∈ largePartFinset part (δ / 4) →
        ∃ c : Candidate,
          Good c ∧ ∀ v : V, part v = i → explains c v) :
    ∃ cert : HyperplanePairListCertificate E explains δ,
      ∀ c : Candidate, c ∈ cert.candidates → Good c := by
  classical
  rcases exists_candidateOfPart_of_largePart_candidate_exists_with_property
      (V := V) (ι := ι) (Candidate := Candidate)
      part explains Good hlarge with
    ⟨candidateOfPart, hgood, hexplains⟩
  let cert : HyperplanePairListCertificate E explains δ :=
    hyperplanePairListCertificateOfPartition
      (V := V) (ι := ι) (Candidate := Candidate)
      E part explains candidateOfPart hδ_pos hpartition hη hexplains
  refine ⟨cert, ?_⟩
  intro c hc
  exact good_of_mem_largePartCandidates part candidateOfPart Good hgood c hc

/--
MR Lemma 7.4 from a final-component graph partition (`ComponentGraphPartitionResult`), keeping a
property of the candidates: if every large final component has an explaining candidate
satisfying `Good`, there is a certificate all of whose candidates satisfy `Good`.
-/
theorem exists_hyperplanePairListCertificateOfComponentGraphPartitionResult_with_property
    [DecidableEq V]
    {E₀ Efinal : V → V → Prop} {α δ : ℝ}
    (R : ComponentGraphPartitionResult E₀ Efinal α)
    (explains : Candidate → V → Prop) (Good : Candidate → Prop)
    (hα_nonneg : 0 ≤ α) (hδ_pos : 0 < δ) (hδ : 8 * α ≤ δ)
    (hlarge :
      ∀ i : Finset V,
        i ∈ largePartFinset (graphComponentPart Efinal) (δ / 4) →
          ∃ c : Candidate,
            Good c ∧
              ∀ v : V, graphComponentPart Efinal v = i → explains c v) :
    ∃ cert : HyperplanePairListCertificate E₀ explains δ,
      ∀ c : Candidate, c ∈ cert.candidates → Good c := by
  exact
    exists_hyperplanePairListCertificateOfPartition_with_property
      (V := V) (ι := Finset V) (Candidate := Candidate)
      E₀ (graphComponentPart Efinal) explains Good hδ_pos
      (eventProb_partitionFailure_componentPart_le_of_componentResult
        (V := V) (E₀ := E₀) (Efinal := Efinal) (α := α) R)
      (five_mul_le_three_mul_delta_div_four_of_eight_mul_le hα_nonneg hδ)
      hlarge

end PartitionCertificate

section AlmostTransitiveCertificate

variable [Fintype V] [Nonempty V] [DecidableEq V]
variable [Nonempty Candidate] [DecidableEq Candidate]

/--
MR Lemma 7.4 from the finite deletion process, keeping a property of the candidates.

The analogue of `exists_hyperplanePairListCertificate_of_almostTransitive`: the finite
Raz–Safra deletion process constructs the final component partition, and the hypothesis
supplies an explaining candidate satisfying `Good` for each large final component; the resulting
certificate lists only candidates satisfying `Good`.
-/
theorem exists_hyperplanePairListCertificate_of_almostTransitive_with_property
    (E₀ : V → V → Prop) (explains : Candidate → V → Prop)
    (Good : Candidate → Prop) {ε α δ : ℝ}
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
              ∃ c : Candidate,
                Good c ∧
                  ∀ v : V, graphComponentPart Efinal v = i → explains c v) :
    ∃ Efinal : V → V → Prop,
      ConcreteGraphDeletionDescendant α E₀ Efinal ∧
        ComponentGraphPartitionResult E₀ Efinal α ∧
          ∃ cert : HyperplanePairListCertificate E₀ explains δ,
            ∀ c : Candidate, c ∈ cert.candidates → Good c := by
  rcases FiniteConcreteDeletionTrace.exists_componentGraphPartitionResult_of_almostTransitive
      (V := V) E₀ hAT hsymm0 hloop0 hα_nonneg hε_le with
    ⟨Efinal, hdesc, hpart⟩
  rcases
      exists_hyperplanePairListCertificateOfComponentGraphPartitionResult_with_property
        (V := V) (Candidate := Candidate)
        (E₀ := E₀) (Efinal := Efinal) (α := α) (δ := δ)
        hpart explains Good hα_nonneg hδ_pos hδ
        (hlarge Efinal hdesc hpart) with
    ⟨cert, hcert⟩
  exact ⟨Efinal, hdesc, hpart, cert, hcert⟩

end AlmostTransitiveCertificate

end

end
end PCP.MRLowDegree
