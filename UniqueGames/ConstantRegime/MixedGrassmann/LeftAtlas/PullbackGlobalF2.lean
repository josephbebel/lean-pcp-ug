import UniqueGames.ConstantRegime.MixedGrassmann.LeftAtlas.PullbackF2

/-!
# Global left pullback-atlas robust decoding

This file globalizes the finite left pullback-atlas theorem.  A per-left-vertex exact atlas
detection theorem gives a finite robust constant at each vertex; because the left vertex set is
finite, the sum of those constants controls the uniform weighted left miss mass.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_leftPullbackAtlasGlobal : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_leftPullbackAtlasGlobal : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- A decoded assignment on all actual left pullback observations. -/
abbrev LeftPullbackGlobalAssignment :=
  ∀ u : G.U, LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u

/-- The quotient observation system at a left vertex induced by a global left assignment. -/
def leftPullbackVertexObservation
    (S : ∀ u : G.U, LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftPullbackGlobalAssignment (G := G) (r := r))
    (u : G.U) : QuotientObservationSystem 2 G.a r :=
  leftVertexObservation (G := G) (r := r) u (decoded u)
    ((S u).interAgreement (decoded u))

/-- Uniform weighted left inter agreement for the actual pullback observation systems. -/
def leftPullbackWeightedInterAgreement
    (S : ∀ u : G.U, LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftPullbackGlobalAssignment (G := G) (r := r)) : ℝ :=
  weightedConsistencyValue
    (fun u : G.U => uniformObservationWeight u)
    (leftPullbackVertexObservation (G := G) (r := r) S decoded)

/-- Uniform weighted singleton miss mass for the actual left pullback observations. -/
def leftPullbackWeightedMissMass
    (S : ∀ u : G.U, LeftInterStagedSampler (G := G) (r := r) u)
    (decoded : LeftPullbackGlobalAssignment (G := G) (r := r))
    (labU : G.LeftLabeling) : ℝ :=
  weightedMissMass
    (fun u : G.U => uniformObservationWeight u)
    (leftPullbackVertexObservation (G := G) (r := r) S decoded)
    labU

/--
Global left robust decoding from exact pullback-atlas detection at every left vertex.

The constant is finite because it is the sum of the per-vertex finite robust constants.
-/
theorem leftPullbackAtlas_robustDecode_global
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)]
    (S : ∀ u : G.U, LeftInterStagedSampler (G := G) (r := r) u)
    (hDetect : ∀ u : G.U, (S u).ExactlyDetectsAtlasAgreement) :
    ∃ CLeft : ℝ,
      0 ≤ CLeft ∧
      ∀ decoded : LeftPullbackGlobalAssignment (G := G) (r := r),
        ∃ labU : G.LeftLabeling,
          leftPullbackWeightedMissMass (G := G) (r := r) S decoded labU ≤
            CLeft * (1 - leftPullbackWeightedInterAgreement (G := G) (r := r) S decoded) := by
  classical
  have hlocal :
      ∀ u : G.U,
        ∃ CLeft_u : ℝ,
          0 ≤ CLeft_u ∧
          ∀ decoded :
              LeftInterStagedSampler.LeftPullbackObservationAssignment (G := G) (r := r) u,
            ∃ lam : AffineLabelSpace 2 G.a,
              (leftVertexObservation (G := G) (r := r) u decoded
                ((S u).interAgreement decoded)).missedMassBy
                  ({lam} : Finset (AffineLabelSpace 2 G.a))
                ≤ CLeft_u * (1 - (S u).interAgreement decoded) := by
    intro u
    exact leftPullbackAtlas_robustDecode_observation
      (G := G) (r := r) u (S u) (hDetect u)
  choose C hC_nonneg hC using hlocal
  let CLeft : ℝ := ∑ u : G.U, C u
  refine ⟨CLeft, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun u _ => hC_nonneg u)
  · intro decoded
    let Obs : G.U → QuotientObservationSystem 2 G.a r :=
      leftPullbackVertexObservation (G := G) (r := r) S decoded
    have hdecode :
        ∀ u : G.U,
          ∃ label : AffineLabelSpace 2 G.a,
            (Obs u).missedMassBy ({label} : Finset (AffineLabelSpace 2 G.a)) ≤
              CLeft * (1 - (Obs u).consistencyValue) := by
      intro u
      rcases hC u (decoded u) with ⟨lam, hmiss⟩
      refine ⟨lam, ?_⟩
      have hCu_le : C u ≤ CLeft :=
        Finset.single_le_sum (fun v _ => hC_nonneg v) (Finset.mem_univ u)
      have hdeficit_nonneg : 0 ≤ 1 - (S u).interAgreement (decoded u) := by
        exact sub_nonneg.mpr ((S u).interAgreement_le_one (decoded u))
      have hscale :
          C u * (1 - (S u).interAgreement (decoded u)) ≤
            CLeft * (1 - (S u).interAgreement (decoded u)) :=
        mul_le_mul_of_nonneg_right hCu_le hdeficit_nonneg
      exact le_trans hmiss hscale
    rcases weighted_vertexwiseQuotientDecode_F2
        (fun u : G.U => uniformObservationWeight u)
        (uniformObservationWeight_sum_eq_one (Patch := G.U))
        Obs
        hdecode with
      ⟨labU, hmiss⟩
    refine ⟨labU, ?_⟩
    simpa [leftPullbackWeightedMissMass, leftPullbackWeightedInterAgreement, Obs]
      using hmiss

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
