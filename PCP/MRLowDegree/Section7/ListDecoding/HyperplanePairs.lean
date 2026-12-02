import PCP.LDT.Graph.Partition

/-!
# Hyperplane-pair list decoding from a graph partition

This file formalizes the finite part of Lemma 7.4 of Moshkovitz–Raz (MR), *Sub-constant error
low degree test of almost-linear size*. Once the Raz–Safra graph partition is available, and
each large part has a polynomial (candidate) explaining all its vertices, the rest is finite
counting:

* collect the candidates of the large parts;
* bound the list size by `4 / δ`;
* prove that all but a `δ` fraction of ordered hyperplane pairs are nonedges or are explained
  by one candidate.

The large-clique-to-polynomial theorem (Lemma 7.3) is not proved here; it enters as the
`hexplains` hypothesis.
-/

namespace PCP.MRLowDegree
section


open PCP.Graph

open scoped BigOperators
open Probability

noncomputable section

variable {V ι Candidate : Type*}

/-- Candidate list obtained by selecting one candidate for each large part. -/
def largePartCandidates [Fintype V] [Fintype ι] [DecidableEq Candidate]
    (part : V → ι) (δ : ℝ) (candidateOfPart : ι → Candidate) :
    Finset Candidate :=
  (largePartFinset part (δ / 4)).image candidateOfPart

/-- The pair `uv` is an edge of `E` whose endpoints are not both explained by one candidate of
the list. -/
def edgeNotExplainedByCandidates
    (E : V → V → Prop) (explains : Candidate → V → Prop)
    (candidates : Finset Candidate) (uv : V × V) : Prop :=
  E uv.1 uv.2 ∧
    ¬ ∃ c : Candidate, c ∈ candidates ∧ explains c uv.1 ∧ explains c uv.2

/-- The pair `uv` is a nonedge of `E`, or both endpoints are explained by one candidate of the
list. -/
def nonedgeOrExplainedByCandidates
    (E : V → V → Prop) (explains : Candidate → V → Prop)
    (candidates : Finset Candidate) (uv : V × V) : Prop :=
  ¬ E uv.1 uv.2 ∨
    ∃ c : Candidate, c ∈ candidates ∧ explains c uv.1 ∧ explains c uv.2

/--
Finite certificate for MR hyperplane-vs-hyperplane list decoding: a list of at most `4/δ`
candidates such that a random ordered pair is an edge not explained by a common candidate with
probability `≤ δ`, and a nonedge or explained with probability `≥ 1 - δ`.
-/
structure HyperplanePairListCertificate
    [Fintype V] [Nonempty V]
    (E : V → V → Prop) (explains : Candidate → V → Prop) (δ : ℝ) where
  candidates : Finset Candidate
  card_bound : (candidates.card : ℝ) ≤ 4 / δ
  edge_unexplained_bound :
    eventProb (edgeNotExplainedByCandidates E explains candidates) ≤ δ
  nonedge_or_explained_bound :
    1 - δ ≤ eventProb (nonedgeOrExplainedByCandidates E explains candidates)

section CandidateList

variable [Fintype V] [Fintype ι] [DecidableEq Candidate]

/-- The selected large-part candidate list has size at most the number of large parts. -/
theorem largePartCandidates_card_le_largePartFinset_card
    (part : V → ι) (δ : ℝ) (candidateOfPart : ι → Candidate) :
    (largePartCandidates part δ candidateOfPart).card ≤
      (largePartFinset part (δ / 4)).card := by
  simpa [largePartCandidates] using
    (Finset.card_image_le :
      ((largePartFinset part (δ / 4)).image candidateOfPart).card ≤
        (largePartFinset part (δ / 4)).card)

/-- MR's `δ / 4` threshold gives the `4 / δ` list-size bound. -/
theorem largePartCandidates_card_le_four_div_delta
    [Nonempty V] [DecidableEq ι]
    (part : V → ι) (candidateOfPart : ι → Candidate) {δ : ℝ}
    (hδ_pos : 0 < δ) :
    ((largePartCandidates part δ candidateOfPart).card : ℝ) ≤ 4 / δ := by
  have hcard_nat :=
    largePartCandidates_card_le_largePartFinset_card part δ candidateOfPart
  have hcard : ((largePartCandidates part δ candidateOfPart).card : ℝ) ≤
      ((largePartFinset part (δ / 4)).card : ℝ) := by
    exact_mod_cast hcard_nat
  exact hcard.trans (largePartFinset_card_le_four_div_delta part hδ_pos)

/--
The large-part indexed bad event controls the bad event for the image candidate
list.
-/
theorem edgeNotExplainedBy_largePartCandidates_le_indexed
    (E : V → V → Prop) (part : V → ι) (explains : Candidate → V → Prop)
    (candidateOfPart : ι → Candidate) (δ : ℝ) :
    eventProb (edgeNotExplainedByCandidates E explains
        (largePartCandidates part δ candidateOfPart)) ≤
      eventProb (fun uv : V × V =>
        E uv.1 uv.2 ∧
          ¬ ∃ i : ι, i ∈ largePartFinset part (δ / 4) ∧
            explains (candidateOfPart i) uv.1 ∧
              explains (candidateOfPart i) uv.2) := by
  classical
  apply eventProb_mono
  intro uv huv
  rcases huv with ⟨hE, hnot⟩
  refine ⟨hE, ?_⟩
  intro hindexed
  rcases hindexed with ⟨i, hi, hleft, hright⟩
  have hmem : candidateOfPart i ∈ largePartCandidates part δ candidateOfPart := by
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  exact hnot ⟨candidateOfPart i, hmem, hleft, hright⟩

end CandidateList

section Complement

variable [Fintype V] [Nonempty V]

/--
Complement form: a bound on unexplained consistent edges gives the paper's
lower bound for the event "nonedge or explained".
-/
theorem nonedgeOrExplained_prob_ge_of_edgeNotExplained_le
    (E : V → V → Prop) (explains : Candidate → V → Prop)
    (candidates : Finset Candidate) {δ : ℝ}
    (hbad :
      eventProb (edgeNotExplainedByCandidates E explains candidates) ≤ δ) :
    1 - δ ≤ eventProb (nonedgeOrExplainedByCandidates E explains candidates) := by
  classical
  have hnot :
      eventProb (fun uv : V × V =>
        ¬ nonedgeOrExplainedByCandidates E explains candidates uv) =
        1 - eventProb (nonedgeOrExplainedByCandidates E explains candidates) :=
    eventProb_not_eq_one_sub
      (Ω := V × V)
      (E := nonedgeOrExplainedByCandidates E explains candidates)
  have hbad' :
      eventProb (fun uv : V × V =>
        ¬ nonedgeOrExplainedByCandidates E explains candidates uv) ≤ δ := by
    calc
      eventProb (fun uv : V × V =>
          ¬ nonedgeOrExplainedByCandidates E explains candidates uv)
          = eventProb (edgeNotExplainedByCandidates E explains candidates) := by
            apply congrArg eventProb
            funext uv
            simp [nonedgeOrExplainedByCandidates, edgeNotExplainedByCandidates, not_or]
      _ ≤ δ := hbad
  rw [hnot] at hbad'
  linarith

end Complement

section PartitionCertificate

variable [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]
variable [DecidableEq Candidate]

/-- MR Lemma 7.4 constant arithmetic: `δ ≥ 8α` implies `5α ≤ 3δ/4`. -/
theorem five_mul_le_three_mul_delta_div_four_of_eight_mul_le
    {α δ : ℝ} (hα_nonneg : 0 ≤ α) (hδ : 8 * α ≤ δ) :
    5 * α ≤ 3 * δ / 4 := by
  nlinarith

/--
MR Lemma 7.4, finite part. Given `0 < δ`, a partition-failure probability `≤ η` with
`η ≤ 3δ/4`, and a candidate for each large part (mass `≥ δ/4`) explaining all vertices of that
part, the candidates of the large parts form a hyperplane-pair list certificate.
-/
def hyperplanePairListCertificateOfPartition
    (E : V → V → Prop) (part : V → ι)
    (explains : Candidate → V → Prop)
    (candidateOfPart : ι → Candidate) {η δ : ℝ}
    (hδ_pos : 0 < δ)
    (hpartition :
      eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ η)
    (hη : η ≤ 3 * δ / 4)
    (hexplains :
      ∀ (i : ι) (v : V), i ∈ largePartFinset part (δ / 4) → part v = i →
        explains (candidateOfPart i) v) :
    HyperplanePairListCertificate E explains δ where
  candidates := largePartCandidates part δ candidateOfPart
  card_bound := largePartCandidates_card_le_four_div_delta part candidateOfPart hδ_pos
  edge_unexplained_bound := by
    have hindexed := eventProb_edge_not_largePart_explained_le_delta
      (V := V) (ι := ι) (Candidate := Candidate)
      E part explains candidateOfPart hδ_pos.le hpartition hη hexplains
    exact (edgeNotExplainedBy_largePartCandidates_le_indexed
      E part explains candidateOfPart δ).trans hindexed
  nonedge_or_explained_bound := by
    have hbad :
        eventProb (edgeNotExplainedByCandidates E explains
          (largePartCandidates part δ candidateOfPart)) ≤ δ := by
      have hindexed := eventProb_edge_not_largePart_explained_le_delta
        (V := V) (ι := ι) (Candidate := Candidate)
        E part explains candidateOfPart hδ_pos.le hpartition hη hexplains
      exact (edgeNotExplainedBy_largePartCandidates_le_indexed
        E part explains candidateOfPart δ).trans hindexed
    exact nonedgeOrExplained_prob_ge_of_edgeNotExplained_le
      E explains (largePartCandidates part δ candidateOfPart) hbad

/--
MR Lemma 7.4, finite part, with the paper constants. A partition loss
`≤ 5α` with `0 ≤ α` and `8α ≤ δ` suffice: the candidates of the large parts form a list of size
`≤ 4 / δ` such that all but a `δ` fraction of ordered pairs are nonedges or explained by one
candidate.
-/
def hyperplanePairListCertificateOfPartitionErrorAlpha
    (E : V → V → Prop) (part : V → ι)
    (explains : Candidate → V → Prop)
    (candidateOfPart : ι → Candidate) {α δ : ℝ}
    (hα_nonneg : 0 ≤ α) (hδ_pos : 0 < δ) (hδ : 8 * α ≤ δ)
    (hpartition :
      eventProb (partitionFailure (V := V) (ι := ι) E part) ≤ 5 * α)
    (hexplains :
      ∀ (i : ι) (v : V), i ∈ largePartFinset part (δ / 4) → part v = i →
        explains (candidateOfPart i) v) :
    HyperplanePairListCertificate E explains δ :=
  hyperplanePairListCertificateOfPartition
    E part explains candidateOfPart hδ_pos hpartition
    (five_mul_le_three_mul_delta_div_four_of_eight_mul_le hα_nonneg hδ)
    hexplains

end PartitionCertificate

end

end
end PCP.MRLowDegree
