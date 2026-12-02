import UniqueGames.ConstantRegime.GrassmannAgreement.AdjacentPairCover

/-!
# Vertexwise Grassmann list decoding from pair agreement

This file packages the weak vertexwise Grassmann list-decoding proof stack.
The finite plurality step, two-face gluing, and dense adjacent-pair cover are already proved in
the lower-level Grassmann files.  The only remaining sampler-specific geometry is kept explicit:
the diagonal decomposition and the dense explainer fibers for good adjacent pairs.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

/--
The clipped one-step Grassmann agreement parameter
`max 0 ((α^2 - Δ) / (1 - Δ))`.
-/
def grassmannBeta (diag α : ℝ) : ℝ :=
  descentAlpha diag α

lemma grassmannBeta_nonneg (diag α : ℝ) :
    0 ≤ grassmannBeta diag α := by
  exact descentAlpha_nonneg diag α

/--
High-consistency beta lower bound:
`β(1 - ξ) ≥ 1 - 2ξ / (1 - Δ)`.
-/
theorem one_sub_two_mul_div_le_grassmannBeta_one_sub
    {diag ξ : ℝ}
    (hdiag_lt_one : diag < 1) :
    1 - (2 * ξ) / (1 - diag) ≤ grassmannBeta diag (1 - ξ) := by
  unfold grassmannBeta descentAlpha
  apply le_trans ?_ (le_max_right _ _)
  have hden : 0 < 1 - diag := by
    linarith
  rw [le_div_iff₀ hden]
  field_simp [hden.ne']
  ring_nf
  nlinarith [sq_nonneg ξ]

/--
Pair agreement plus the diagonal/off-diagonal decomposition gives a lower bound on the mass of
good adjacent pairs.  This is the adjacent-pair step in the weak vertexwise list-decoding proof.
-/
theorem grassmannBeta_le_goodAdjacentPairMass_of_pairAgreement
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)]
    [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [DecidableEq (V →ₗ[𝔽] 𝔽)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [∀ W S, Decidable (grassmannGoodFace 𝔽 V (r := r) (k := k) f g W S)]
    [∀ W S T, Decidable (grassmannFaceConsistent 𝔽 V (r := r) (k := k) g W S T)]
    [DecidablePred (grassmannAdjacentPairGood 𝔽 V f g)]
    {α diag : ℝ}
    (hα0 : 0 ≤ α)
    (hdiag_lt_one : diag < 1)
    (hpair : α ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hmax :
      ∀ S (v : GrassmannFunctional 𝔽 V S),
        faceValueMass
            (GrassmannPatchOver 𝔽 V (k := k))
            (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
            (grassmannPatchRestriction 𝔽 V f) S v ≤
          faceValueMass
            (GrassmannPatchOver 𝔽 V (k := k))
            (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
            (grassmannPatchRestriction 𝔽 V f) S (g S))
    (hswap :
      dependentIncidenceAgreement
          (GrassmannPatchOver 𝔽 V (k := k))
          (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
          (grassmannPatchRestriction 𝔽 V f) g =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f g) W))
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k) g W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) *
          (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
            (grassmannAdjacentPairGood 𝔽 V f g)) :
    grassmannBeta diag α ≤
      (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
        (grassmannAdjacentPairGood 𝔽 V f g) := by
  have hdescend :
      (α ^ 2 - diag) / (1 - diag) ≤
        (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
          (grassmannAdjacentPairGood 𝔽 V f g) :=
    grassmann_pairAgreement_descend_of_plurality_geometry
      𝔽 V f g hα0 hdiag_lt_one hpair hmax hswap hdecomp
  have hmass_nonneg :
      0 ≤ (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
        (grassmannAdjacentPairGood 𝔽 V f g) := by
    unfold AdjacentPairCoverModel.adjacentPairMass
    exact @finitePredicateMass_nonneg
      ((grassmannAdjacentPairCoverModel 𝔽 V f g).AdjPair)
      (grassmannAdjacentPairCoverModel 𝔽 V f g).fintypeAdjPair
      (grassmannAdjacentPairCoverModel 𝔽 V f g).nonemptyAdjPair
      (grassmannAdjacentPairGood 𝔽 V f g)
      (fun a => Classical.propDecidable (grassmannAdjacentPairGood 𝔽 V f g a))
  simpa [grassmannBeta] using
    descentAlpha_le_of_descend hmass_nonneg hdescend

/--
The vertexwise Grassmann list-decoding theorem in the form needed by the compressed sampler.

The theorem says that pair agreement at least `α` gives a list of global linear functionals whose
patch-explained mass is at least `(1 - η) * β(α)`.  The list size is the dense-fiber hitting
bound `ceil (1 / (p * η)) + 1`; in the concrete q-ary application, `p` is the affine fiber
density, typically `q^{-r}`.
-/
theorem grassmannVertexwiseListDecode_of_pairAgreement
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)]
    [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [Fintype (V →ₗ[𝔽] 𝔽)] [Nonempty (V →ₗ[𝔽] 𝔽)] [DecidableEq (V →ₗ[𝔽] 𝔽)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [∀ W S, Decidable (grassmannGoodFace 𝔽 V (r := r) (k := k) f g W S)]
    [∀ W S T, Decidable (grassmannFaceConsistent 𝔽 V (r := r) (k := k) g W S T)]
    [DecidablePred (grassmannAdjacentPairGood 𝔽 V f g)]
    [Fintype (grassmannAdjacentPairCoverModel 𝔽 V f g).Label]
    [Nonempty (grassmannAdjacentPairCoverModel 𝔽 V f g).Label]
    [∀ a : GrassmannAdjacentPair 𝔽 V r k,
      DecidablePred ((grassmannAdjacentPairCoverModel 𝔽 V f g).pairExplained a)]
    {α diag p η : ℝ}
    (hα0 : 0 ≤ α)
    (hdiag_lt_one : diag < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hpair : α ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hmax :
      ∀ S (v : GrassmannFunctional 𝔽 V S),
        faceValueMass
            (GrassmannPatchOver 𝔽 V (k := k))
            (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
            (grassmannPatchRestriction 𝔽 V f) S v ≤
          faceValueMass
            (GrassmannPatchOver 𝔽 V (k := k))
            (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
            (grassmannPatchRestriction 𝔽 V f) S (g S))
    (hswap :
      dependentIncidenceAgreement
          (GrassmannPatchOver 𝔽 V (k := k))
          (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
          (grassmannPatchRestriction 𝔽 V f) g =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f g) W))
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k) g W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) *
          (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
            (grassmannAdjacentPairGood 𝔽 V f g))
    (hdense :
      ∀ a : GrassmannAdjacentPair 𝔽 V r k,
        grassmannAdjacentPairGood 𝔽 V f g a →
          p ≤
            (((Finset.univ : Finset (grassmannAdjacentPairCoverModel 𝔽 V f g).Label).filter
                ((grassmannAdjacentPairCoverModel 𝔽 V f g).pairExplained a)).card : ℝ) /
              (Fintype.card (grassmannAdjacentPairCoverModel 𝔽 V f g).Label : ℝ))
    (huniform : (grassmannAdjacentPairCoverModel 𝔽 V f g).HasUniformPatchMarginal) :
    ∃ Λ : Finset (V →ₗ[𝔽] 𝔽),
      (Λ.card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ) ∧
        (1 - η) * grassmannBeta diag α ≤
          (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplainedMass Λ := by
  have hbeta_mass :
      grassmannBeta diag α ≤
        (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
          (grassmannAdjacentPairGood 𝔽 V f g) :=
    grassmannBeta_le_goodAdjacentPairMass_of_pairAgreement
      𝔽 V f g hα0 hdiag_lt_one hpair hmax hswap hdecomp
  rcases grassmann_patchListCover_of_goodAdjacentPairDenseExplainersOn
      𝔽 V f g hp0 hp1 hη0 hη1 hdense huniform with
    ⟨Λ, hΛcard, hmass⟩
  have hcoef : 0 ≤ 1 - η := by
    linarith
  have htarget :
      (1 - η) * grassmannBeta diag α ≤
        (1 - η) *
          (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
            (grassmannAdjacentPairGood 𝔽 V f g) :=
    mul_le_mul_of_nonneg_left hbeta_mass hcoef
  exact ⟨Λ, hΛcard, le_trans htarget hmass⟩

/--
High-consistency corollary of `grassmannVertexwiseListDecode_of_pairAgreement`.

When pair agreement is at least `1 - ξ`, the patch-explained mass is at least
`(1 - η) * (1 - 2ξ / (1 - diag))`, under the same explicit geometry and dense-fiber hypotheses.
-/
theorem grassmannVertexwiseListDecode_of_highConsistency
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {r k : ℕ}
    [Fintype (GrassmannSubspace 𝔽 V r)] [Nonempty (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)] [Nonempty (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ S : GrassmannSubspace 𝔽 V r, Nonempty (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [∀ W : GrassmannSubspace 𝔽 V k, Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [Fintype (GrassmannAdjacentPair 𝔽 V r k)]
    [Nonempty (GrassmannAdjacentPair 𝔽 V r k)]
    [Fintype (V →ₗ[𝔽] 𝔽)] [Nonempty (V →ₗ[𝔽] 𝔽)] [DecidableEq (V →ₗ[𝔽] 𝔽)]
    [∀ S : GrassmannSubspace 𝔽 V r, DecidableEq (GrassmannFunctional 𝔽 V S)]
    (f : ∀ W : GrassmannSubspace 𝔽 V k, GrassmannFunctional 𝔽 V W)
    (g : ∀ S : GrassmannSubspace 𝔽 V r, GrassmannFunctional 𝔽 V S)
    [∀ W S, Decidable (grassmannGoodFace 𝔽 V (r := r) (k := k) f g W S)]
    [∀ W S T, Decidable (grassmannFaceConsistent 𝔽 V (r := r) (k := k) g W S T)]
    [DecidablePred (grassmannAdjacentPairGood 𝔽 V f g)]
    [Fintype (grassmannAdjacentPairCoverModel 𝔽 V f g).Label]
    [Nonempty (grassmannAdjacentPairCoverModel 𝔽 V f g).Label]
    [∀ a : GrassmannAdjacentPair 𝔽 V r k,
      DecidablePred ((grassmannAdjacentPairCoverModel 𝔽 V f g).pairExplained a)]
    {ξ diag p η : ℝ}
    (hξ1 : ξ ≤ 1)
    (hdiag_lt_one : diag < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hpair : 1 - ξ ≤ grassmannPairAgreement 𝔽 V (r := r) f)
    (hmax :
      ∀ S (v : GrassmannFunctional 𝔽 V S),
        faceValueMass
            (GrassmannPatchOver 𝔽 V (k := k))
            (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
            (grassmannPatchRestriction 𝔽 V f) S v ≤
          faceValueMass
            (GrassmannPatchOver 𝔽 V (k := k))
            (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
            (grassmannPatchRestriction 𝔽 V f) S (g S))
    (hswap :
      dependentIncidenceAgreement
          (GrassmannPatchOver 𝔽 V (k := k))
          (fun S : GrassmannSubspace 𝔽 V r => GrassmannFunctional 𝔽 V S)
          (grassmannPatchRestriction 𝔽 V f) g =
        Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
          incidenceDensity
            (GrassmannFaceUnder 𝔽 V (r := r))
            (grassmannGoodFace 𝔽 V f g) W))
    (hdecomp :
      Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
        Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
          Probability.avg (fun T : GrassmannFaceUnder 𝔽 V (r := r) W =>
            if grassmannFaceConsistent 𝔽 V (r := r) (k := k) g W S T then (1 : ℝ)
            else 0))) ≤
        diag + (1 - diag) *
          (grassmannAdjacentPairCoverModel 𝔽 V f g).adjacentPairMass
            (grassmannAdjacentPairGood 𝔽 V f g))
    (hdense :
      ∀ a : GrassmannAdjacentPair 𝔽 V r k,
        grassmannAdjacentPairGood 𝔽 V f g a →
          p ≤
            (((Finset.univ : Finset (grassmannAdjacentPairCoverModel 𝔽 V f g).Label).filter
                ((grassmannAdjacentPairCoverModel 𝔽 V f g).pairExplained a)).card : ℝ) /
              (Fintype.card (grassmannAdjacentPairCoverModel 𝔽 V f g).Label : ℝ))
    (huniform : (grassmannAdjacentPairCoverModel 𝔽 V f g).HasUniformPatchMarginal) :
    ∃ Λ : Finset (V →ₗ[𝔽] 𝔽),
      (Λ.card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ) ∧
        (1 - η) * (1 - (2 * ξ) / (1 - diag)) ≤
          (grassmannAdjacentPairCoverModel 𝔽 V f g).patchExplainedMass Λ := by
  rcases grassmannVertexwiseListDecode_of_pairAgreement
      𝔽 V f g (α := 1 - ξ) (diag := diag) (p := p) (η := η)
      (by linarith) hdiag_lt_one hp0 hp1 hη0 hη1 hpair
      hmax hswap hdecomp hdense huniform with
    ⟨Λ, hΛcard, hmass⟩
  have hbeta : 1 - (2 * ξ) / (1 - diag) ≤ grassmannBeta diag (1 - ξ) :=
    one_sub_two_mul_div_le_grassmannBeta_one_sub hdiag_lt_one
  have hcoef : 0 ≤ 1 - η := by
    linarith
  have htarget :
      (1 - η) * (1 - (2 * ξ) / (1 - diag)) ≤
        (1 - η) * grassmannBeta diag (1 - ξ) :=
    mul_le_mul_of_nonneg_left hbeta hcoef
  exact ⟨Λ, hΛcard, le_trans htarget hmass⟩

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
