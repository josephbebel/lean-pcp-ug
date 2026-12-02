import PCP.LDT.Graph.PartitionResult
import PCP.MRLowDegree.Section7.ListDecoding.HyperplanePairs

/-!
# From a component graph partition to the hyperplane-pair list decoder

`ComponentGraphPartitionResult` is the graph-theoretic output of the Raz–Safra deletion process
as used by Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*:
final components are cliques, nontrivial components are large, and almost every ordered original
edge stays inside one final component. `HyperplanePairListCertificate`
(`PCP.MRLowDegree.Section7.ListDecoding.HyperplanePairs`) is the finite list-decoder statement
of MR Lemma 7.4. This file derives the certificate from the partition result, given a candidate
for each large component (`hyperplanePairListCertificateOfComponentGraphPartitionResult`).
-/

namespace PCP.MRLowDegree
section


open PCP.Graph Probability

noncomputable section

variable {V Candidate : Type*}

section ComponentResult

variable [Fintype V] [Nonempty V] [DecidableEq V]
variable [DecidableEq Candidate]
variable {E₀ Efinal : V → V → Prop} {α : ℝ}

/--
Complement form of `ComponentGraphPartitionResult.good_pair_bound`.

The partition result says that with probability at least `1 - 5α` an ordered
pair is a nonedge or lies in one final component. Equivalently, the
partition-failure event for the final-component partition has
probability at most `5α`.
-/
theorem eventProb_partitionFailure_componentPart_le_of_componentResult
    (R : ComponentGraphPartitionResult E₀ Efinal α) :
    eventProb
        (partitionFailure (V := V) (ι := Finset V) E₀ (graphComponentPart Efinal)) ≤
      5 * α := by
  classical
  let good : V × V → Prop := nonedgeOrSameComponent E₀ Efinal
  let bad : V × V → Prop :=
    partitionFailure (V := V) (ι := Finset V) E₀ (graphComponentPart Efinal)
  have hbad_eq_not_good : bad = fun uv : V × V => ¬ good uv := by
    funext uv
    apply propext
    by_cases hE : E₀ uv.1 uv.2
    · by_cases hsame :
        graphComponentPart Efinal uv.1 = graphComponentPart Efinal uv.2
      · simp [bad, good, partitionFailure, nonedgeOrSameComponent, hE, hsame]
      · simp [bad, good, partitionFailure, nonedgeOrSameComponent, hE, hsame]
    · simp [bad, good, partitionFailure, nonedgeOrSameComponent, hE]
  have hnot :
      eventProb (fun uv : V × V => ¬ good uv) =
        1 - eventProb good := by
    exact eventProb_not_eq_one_sub (Ω := V × V) (E := good)
  have hbad_prob :
      eventProb bad = 1 - eventProb good := by
    rw [hbad_eq_not_good, hnot]
  have hgood :
      1 - 5 * α ≤ eventProb good := by
    simpa [good] using R.good_pair_bound
  rw [hbad_prob]
  linarith

/--
MR Lemma 7.4 certificate from a final-component graph partition.

Given `0 ≤ α`, `0 < δ`, `8α ≤ δ`, and a candidate for each large final component (mass
`≥ δ/4`) that explains all its vertices, these candidates form a
`HyperplanePairListCertificate` with parameter `δ`. The partition result contributes the `5α`
partition loss, and the small-component collision bound in
`PCP.MRLowDegree.Section7.ListDecoding.HyperplanePairs` the remaining `δ / 4`.
-/
def hyperplanePairListCertificateOfComponentGraphPartitionResult
    (R : ComponentGraphPartitionResult E₀ Efinal α)
    (explains : Candidate → V → Prop)
    (candidateOfPart : Finset V → Candidate)
    {δ : ℝ}
    (hα_nonneg : 0 ≤ α) (hδ_pos : 0 < δ) (hδ : 8 * α ≤ δ)
    (hexplains :
      ∀ (i : Finset V) (v : V),
        i ∈ largePartFinset (graphComponentPart Efinal) (δ / 4) →
        graphComponentPart Efinal v = i →
        explains (candidateOfPart i) v) :
    HyperplanePairListCertificate E₀ explains δ :=
  hyperplanePairListCertificateOfPartitionErrorAlpha
    (V := V) (ι := Finset V) (Candidate := Candidate)
    E₀ (graphComponentPart Efinal) explains candidateOfPart
    hα_nonneg hδ_pos hδ
    (eventProb_partitionFailure_componentPart_le_of_componentResult R)
    hexplains

end ComponentResult

end

end
end PCP.MRLowDegree
