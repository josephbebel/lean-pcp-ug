import PCP.MRLowDegree.Section7.ListDecoding.LargePartChoice
import PCP.MRLowDegree.Section7.Selection.Averaging
import PCP.MRLowDegree.Theorem21.BridgeDegree

/-!
# Properties of the candidates in a large-part list

`largePartCandidates` is the finite candidate list of the hyperplane-pair decoder of
Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*. It is the image
of the large parts under the choice of candidates, so it does not record which part produced a
candidate. This file proves two facts about its members, used in the degree-reduction step of
MR Theorem 21 (`PCP.MRLowDegree.Theorem21.BridgeDegree`): each member explains at least one
vertex (`exists_explained_vertex_of_mem_largePartCandidates`), and a degree bound for the chosen
candidates passes to every member
(`totalDegree_lt_nonzeroScalarCard_of_mem_largePartCandidates`).
-/

namespace PCP.MRLowDegree
section

open PCP.Graph

noncomputable section

variable {V ι Candidate : Type*}

/--
If the chosen candidate of every large part explains all vertices of that part, then every
member of `largePartCandidates` explains some vertex (large parts have positive mass, hence are
nonempty).
-/
theorem exists_explained_vertex_of_mem_largePartCandidates
    [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq Candidate]
    (part : V → ι)
    (explains : Candidate → V → Prop)
    (candidateOfPart : ι → Candidate)
    {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hexplains :
      ∀ (i : ι) (v : V),
        i ∈ largePartFinset part (δ / 4) →
          part v = i →
            explains (candidateOfPart i) v)
    {c : Candidate}
    (hc : c ∈ largePartCandidates part δ candidateOfPart) :
    ∃ v : V, explains c v := by
  classical
  rcases Finset.mem_image.mp hc with ⟨i, hi, hic⟩
  have hmass : δ / 4 ≤ partMass part i := by
    exact (Finset.mem_filter.mp hi).2
  have hquarter_pos : 0 < δ / 4 := by
    positivity
  have hmass_pos : 0 < partMass part i := hquarter_pos.trans_le hmass
  rcases exists_of_eventProb_pos (E := fun v : V => part v = i) (by
      simpa [partMass] using hmass_pos) with
    ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [← hic]
  exact hexplains i v hi hv

/--
If the candidate chosen for every large part has total degree at most `D`, and
`D < |F \ {0}|` (the size of `nonzeroScalarFinset F`), then every member of
`largePartCandidates` has total degree `< |F \ {0}|`. Used in the degree-reduction step of
MR Theorem 21.
-/
theorem totalDegree_lt_nonzeroScalarCard_of_mem_largePartCandidates
    {σ F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype V] [Fintype ι] [DecidableEq (MvPolynomial σ F)]
    (part : V → ι)
    (candidateOfPart : ι → MvPolynomial σ F)
    {δ : ℝ} {D : ℕ}
    (hDcard : D < (nonzeroScalarFinset F).card)
    (hdeg :
      ∀ i : ι, i ∈ largePartFinset part (δ / 4) →
        (candidateOfPart i).totalDegree ≤ D)
    {P : MvPolynomial σ F}
    (hP : P ∈ largePartCandidates part δ candidateOfPart) :
    P.totalDegree < (nonzeroScalarFinset F).card := by
  classical
  rcases Finset.mem_image.mp hP with ⟨i, hi, hiP⟩
  rw [← hiP]
  exact Nat.lt_of_le_of_lt (hdeg i hi) hDcard

end

end
end PCP.MRLowDegree
