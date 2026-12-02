import PCP.MRLowDegree.Section7.Selection.CliqueCandidate
import PCP.MRLowDegree.Section7.ListDecoding.LargePartProvenance
import PCP.MRLowDegree.Theorem21.BridgeCanonical

/-!
# Degree bounds for large-clique candidates

This module keeps the degree bound `≤ 2d` produced by the large-clique component theorem of
Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*, through the
finite large-part candidate list, and uses it to place heavy listed candidates in the canonical
candidate list of Theorem 21 (`manifoldNonzeroBridgeCanonicalCandidates`).
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller Codes.ReedMuller

noncomputable section

variable {K F V Direction Slice Rest : Type*}

namespace ComponentLargeClique

/--
The large-clique polynomial candidate theorem with its degree bound: for a large component `i`
that is a clique of the off-diagonal consistency graph, one polynomial `Q` of total degree
`≤ 2d` explains every vertex of `i`.

`exists_largeCliquePolynomialCandidate_for_component_from_offDiagonalClique` is the corollary
in the form of the `hcliqueCandidate` hypothesis of the off-diagonal list decoding; this version
also records `Q.totalDegree ≤ 2*d`, which the Theorem 21 argument needs.
-/
theorem exists_largeCliquePolynomialCandidate_for_component_from_offDiagonalClique_with_degree
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    (dir : Direction → Submodule K V)
    {Efinal : Direction × Slice → Direction × Slice → Prop}
    {i : Finset (Direction × Slice)} {d : ℕ} {δ : ℝ}
    (hthreshold :
      ((2 * d : ℕ) : ℝ) / (Fintype.card Slice : ℝ) +
          1 / (Fintype.card Direction : ℝ) < δ / 4)
    (hi : i ∈ largePartFinset (graphComponentPart Efinal) (δ / 4))
    (targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K)
    (Consistent : Direction × Slice → Direction × Slice → Prop)
    (hsymmConsistent :
      ∀ u v : Direction × Slice, Consistent u v → Consistent v u)
    (hdata :
      (∀ u v : Direction × Slice, u ∈ i → v ∈ i → u ≠ v → Consistent u v) →
        Nonempty (SelectedRichTransverseFamilies.CoordinateAgreementSource
          (K := K) (V := V) (Rest := Rest) dir i d targetPoly))
    (hclique :
      ∀ u v : Direction × Slice, graphComponentPart Efinal u = i →
        graphComponentPart Efinal v = i → v ≠ u →
          graphAdj (offDiagonalRelation Consistent) u v) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        ∀ v : Direction × Slice, graphComponentPart Efinal v = i →
          largeCliquePolynomialExplains (Rest := Rest) targetPoly Q v := by
  have hδ4_pos : 0 < δ / 4 :=
    delta_div_four_pos_of_largeClique_threshold
      (Direction := Direction) (Slice := Slice) (d := d) hthreshold
  have hraw :
      ∀ u v : Direction × Slice, u ∈ i → v ∈ i → u ≠ v → Consistent u v :=
    rawConsistency_of_offDiagonal_component_clique
      (Efinal := Efinal) (i := i) (θ := δ / 4)
      (Consistent := Consistent) hδ4_pos hi hsymmConsistent hclique
  exact exists_largeCliqueCandidate_of_component_coordinateAgreement
    (K := K) (V := V) (Direction := Direction) (Slice := Slice) (Rest := Rest)
    dir targetPoly (hdata hraw)

end ComponentLargeClique

section MR21Bridge

variable [Field K] [Field F] [Algebra K F]
variable {m d₀ : ℕ}

/--
A heavy candidate `P` (with `δ ≤ lowDegreeAgreementProb B P`) from the finite large-part list
belongs to the canonical candidate list of Theorem 21 of MR.

The hypotheses are the data the large-clique candidate list keeps: every large-part polynomial
has degree `≤ D`, below the nonzero-scalar interpolation threshold, and explains some nonzero
hyperplane (`manifoldNonzeroBridgeGlobalExplains`). So a listed heavy polynomial needs no
separate per-candidate witness.
-/
theorem canonical_mem_of_heavy_of_mem_largePartCandidates_bridgeExplainers
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    [Fintype V] [Fintype ι] [DecidableEq (MvPolynomial (Fin m) F)]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (part : V → ι)
    (candidateOfPart : ι → MvPolynomial (Fin m) F)
    {δ δPair : ℝ} {D : ℕ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d₀ ≤ δ)
    (hDcard : D < (nonzeroScalarFinset F).card)
    (hdeg :
      ∀ i : ι, i ∈ largePartFinset part (δPair / 4) →
        (candidateOfPart i).totalDegree ≤ D)
    (hbridge :
      ∀ i : ι, i ∈ largePartFinset part (δPair / 4) →
        ∃ h : ManifoldNonzeroHyper K m,
          manifoldNonzeroBridgeGlobalExplains
            (K := K) (F := F) (m := m) A (candidateOfPart i) h)
    {P : MvPolynomial (Fin m) F}
    (hPmem : P ∈ largePartCandidates part δPair candidateOfPart)
    (hheavy : δ ≤ lowDegreeAgreementProb B P) :
    P ∈ manifoldNonzeroBridgeCanonicalCandidates
        (K := K) (F := F) (m := m) (d₀ := d₀) B
        hδ_pos hδ_lt_two hm hδ_bound := by
  classical
  rcases Finset.mem_image.mp hPmem with ⟨i, hi, hiP⟩
  have hcard :
      P.totalDegree < (nonzeroScalarFinset F).card :=
    totalDegree_lt_nonzeroScalarCard_of_mem_largePartCandidates
      (V := V) (ι := ι) (σ := Fin m) (F := F)
      part candidateOfPart hDcard hdeg hPmem
  rcases hbridge i hi with ⟨h, hexplains_i⟩
  have hexplains :
      manifoldNonzeroBridgeGlobalExplains
        (K := K) (F := F) (m := m) A P h := by
    rw [← hiP]
    exact hexplains_i
  exact canonical_mem_of_heavy_of_bridgeGlobalExplains
    (K := K) (F := F) (m := m) (d₀ := d₀)
    B A P h hδ_pos hδ_lt_two hm hδ_bound hcard hexplains hheavy

end MR21Bridge

end

end
end PCP.MRLowDegree
