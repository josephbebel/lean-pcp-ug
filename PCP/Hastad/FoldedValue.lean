import PCP.Hastad.NoiseDecay

/-!
# Folded-proof value for the Håstad verifier

The unfolded `WeightedMax3Lin` instance in `PCP.Hastad.Max3Lin` does not quotient antipodal
long-code queries, so arbitrary assignments to that instance need not be folded.  This module
defines `foldedVerifierValue`, the optimum acceptance probability over folded long-code proofs,
and proves its completeness bound `1/2 + (1/2 - ρ)·G.value` and its soundness bound
`ρ·(value - 1/2)² ≤ G.value` for `0 < ρ ≤ 1/2`.  `PCP.Hastad.FoldedMax3Lin` identifies it with
the value of the folded-by-convention MAX-3LIN instance.
-/

namespace PCP.Hastad

noncomputable section

section

open Games

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [DecidableEq A] [DecidableEq B]

namespace InnerProof

/-- Inner proofs are pairs of families of Boolean functions on the long-code cubes. -/
def equivFns (G : ProjectionGame X Y A B) :
    InnerProof G ≃ (X → BoolCube A → Bool) × (Y → BoolCube B → Bool) where
  toFun P := (P.left, P.right)
  invFun p := { left := p.1, right := p.2 }
  left_inv := by
    intro P
    cases P
    rfl
  right_inv := by
    intro p
    cases p
    rfl

instance instFintype (G : ProjectionGame X Y A B) : Fintype (InnerProof G) :=
  Fintype.ofEquiv ((X → BoolCube A → Bool) × (Y → BoolCube B → Bool)) (equivFns G).symm

end InnerProof

/-- Folded inner proofs: every long-code function changes sign under antipodal cube negation. -/
abbrev FoldedProof (G : ProjectionGame X Y A B) :=
  {P : InnerProof G //
    (∀ u : X, BoolCube.Folded (P.left u)) ∧ (∀ v : Y, BoolCube.Folded (P.right v))}

instance instFoldedProofFintype (G : ProjectionGame X Y A B) : Fintype (FoldedProof G) := by
  classical
  infer_instance

instance instFoldedProofNonempty (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] :
    Nonempty (FoldedProof G) := by
  classical
  let σ : Strategy X Y A B :=
    (fun _ => Classical.choice inferInstance, fun _ => Classical.choice inferInstance)
  refine ⟨⟨InnerProof.dictator G σ, ?_⟩⟩
  exact ⟨InnerProof.dictator_left_folded G σ, InnerProof.dictator_right_folded G σ⟩

/-- Maximum acceptance probability over folded long-code proofs. -/
def foldedVerifierValue
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) : ℝ := by
  classical
  exact ((Finset.univ : Finset (FoldedProof G)).image
    (fun P : FoldedProof G => verifierAcceptance G P.1 ρ hρ)).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

omit [DecidableEq X] [DecidableEq Y] in
/-- Verifier acceptance is a probability, hence nonnegative. -/
theorem verifierAcceptance_nonneg
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1) :
    0 ≤ verifierAcceptance G P ρ hρ := by
  classical
  exact (sampleDist G ρ hρ).prob_nonneg fun s =>
    accepts G P s.edge.1 s.edge.2 s.x s.y s.z

omit [DecidableEq X] [DecidableEq Y] in
/-- Verifier acceptance is at most one. -/
theorem verifierAcceptance_le_one
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1) :
    verifierAcceptance G P ρ hρ ≤ 1 := by
  classical
  exact (sampleDist G ρ hρ).prob_le_one fun s =>
    accepts G P s.edge.1 s.edge.2 s.x s.y s.z

/-- The folded verifier value is nonnegative. -/
theorem foldedVerifierValue_nonneg
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (ρ : NNReal) (hρ : ρ ≤ 1) :
    0 ≤ foldedVerifierValue G ρ hρ := by
  classical
  unfold foldedVerifierValue
  have hmem :
      ((Finset.univ : Finset (FoldedProof G)).image
          (fun P : FoldedProof G => verifierAcceptance G P.1 ρ hρ)).max'
          (by
            rw [Finset.image_nonempty]
            exact Finset.univ_nonempty)
        ∈ ((Finset.univ : Finset (FoldedProof G)).image
          (fun P : FoldedProof G => verifierAcceptance G P.1 ρ hρ)) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨P, _hP, hP⟩
  rw [← hP]
  exact verifierAcceptance_nonneg G P.1 ρ hρ

/-- The folded verifier value is at most one. -/
theorem foldedVerifierValue_le_one
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (ρ : NNReal) (hρ : ρ ≤ 1) :
    foldedVerifierValue G ρ hρ ≤ 1 := by
  classical
  unfold foldedVerifierValue
  refine Finset.max'_le _ _ _ ?_
  intro value hvalue
  rcases Finset.mem_image.mp hvalue with ⟨P, _hP, rfl⟩
  exact verifierAcceptance_le_one G P.1 ρ hρ

/-- Any folded proof's acceptance is bounded by the folded-proof optimum. -/
theorem verifierAcceptance_le_foldedVerifierValue
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (P : InnerProof G) (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    verifierAcceptance G P ρ hρ ≤ foldedVerifierValue G ρ hρ := by
  classical
  unfold foldedVerifierValue
  exact Finset.le_max'
    (((Finset.univ : Finset (FoldedProof G)).image
      (fun P : FoldedProof G => verifierAcceptance G P.1 ρ hρ)))
    (verifierAcceptance G P ρ hρ)
    (Finset.mem_image.mpr ⟨⟨P, ⟨hleft, hright⟩⟩, Finset.mem_univ _, rfl⟩)

/-- Completeness for the folded verifier value: dictator proofs give
`1/2 + (1/2 - ρ)·G.value ≤ foldedVerifierValue G ρ`. -/
theorem foldedVerifierValue_ge_completeness
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    1 / 2 + (1 / 2 - (ρ : ℝ)) * G.value ≤ foldedVerifierValue G ρ hρ := by
  rcases exists_verifierAcceptance_dictator_eq_value (G := G) (ρ := ρ) hρ with ⟨σ, hσ⟩
  rw [← hσ]
  exact verifierAcceptance_le_foldedVerifierValue G (InnerProof.dictator G σ)
    (InnerProof.dictator_left_folded G σ) (InnerProof.dictator_right_folded G σ) ρ hρ

/-- Perfectly satisfiable outer games give folded verifier value at least `1 - ρ`. -/
theorem foldedVerifierValue_ge_one_sub_noise_of_value_one
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) (hval : G.value = 1) :
    1 - (ρ : ℝ) ≤ foldedVerifierValue G ρ hρ := by
  calc
    1 - (ρ : ℝ) = 1 / 2 + (1 / 2 - (ρ : ℝ)) * G.value := by
      rw [hval]
      ring
    _ ≤ foldedVerifierValue G ρ hρ := foldedVerifierValue_ge_completeness G ρ hρ

/-- Folded-verifier soundness in value form: for `0 < ρ ≤ 1/2`,
`ρ * (foldedVerifierValue - 1/2)^2 ≤ val(G)`. -/
theorem rho_mul_foldedVerifierValue_advantage_sq_le_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2) :
    (ρ : ℝ) * (foldedVerifierValue G ρ hρ - 1 / 2) ^ 2 ≤ G.value := by
  classical
  let S : Finset ℝ := ((Finset.univ : Finset (FoldedProof G)).image
    (fun P : FoldedProof G => verifierAcceptance G P.1 ρ hρ))
  have hS_nonempty : S.Nonempty := by
    dsimp [S]
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  have hmem : S.max' hS_nonempty ∈ S := Finset.max'_mem S hS_nonempty
  rcases Finset.mem_image.mp hmem with ⟨P, _hP, hP⟩
  unfold foldedVerifierValue
  change (ρ : ℝ) * (S.max' hS_nonempty - 1 / 2) ^ 2 ≤ G.value
  rw [← hP]
  exact rho_mul_verifierAdvantage_sq_le_value_of_folded
    G P.1 ρ hρ P.2.1 P.2.2 hρpos hρhalf

/-- If the outer projection game has value at most `ρ * δ^2` (with `0 < ρ ≤ 1/2`, `0 ≤ δ`), then
the folded verifier value is at most `1/2 + δ`. -/
theorem foldedVerifierValue_le_half_add_of_value_le
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (houter : G.value ≤ (ρ : ℝ) * δ ^ 2) :
    foldedVerifierValue G ρ hρ ≤ 1 / 2 + δ := by
  classical
  unfold foldedVerifierValue
  refine Finset.max'_le _ _ _ ?_
  intro value hvalue
  rcases Finset.mem_image.mp hvalue with ⟨P, _hP, rfl⟩
  exact verifierAcceptance_le_half_add_of_value_le_of_folded
    G P.1 ρ hρ P.2.1 P.2.2 hρpos hρhalf δ hδ houter

end

end

end PCP.Hastad
