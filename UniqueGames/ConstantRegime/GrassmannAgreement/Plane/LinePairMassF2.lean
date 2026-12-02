import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.LiftF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairF2

/-!
# Plane-line-pair explained-mass bridge

This file connects the ordered plane-line-pair sampler to the direct Grassmann patch-explained
mass API.  It is the sampler marginal rewrite needed after the abstract planar BLR theorem has
produced an explained-mass statement over `PlaneLinePair`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section PlaneLinePairMass

variable (V : Type*) [AddCommGroup V] [Module F2 V]

local instance instFactNatPrimeTwo_planeLinePairMass : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_planeLinePairMass : NeZero 2 :=
  ⟨by decide⟩

/--
If the predicate on `PlaneLinePair` depends only on the underlying plane via
`grassmannPatchExplainedByList`, its mass is exactly the direct plane patch-explained mass.
-/
theorem planeLinePair_patchExplainedMass_eq_grassmannPatchExplainedMass
    [Fintype (GrassmannSubspace F2 V 2)] [Nonempty (GrassmannSubspace F2 V 2)]
    [∀ P : GrassmannSubspace F2 V 2,
      Fintype (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      Nonempty (GrassmannFaceUnder F2 V (r := 1) P)]
    [∀ P : GrassmannSubspace F2 V 2,
      DecidableEq (GrassmannFaceUnder F2 V (r := 1) P)]
    (f : ∀ P : GrassmannSubspace F2 V 2, GrassmannFunctional F2 V P)
    (Λ : Finset (V →ₗ[F2] F2))
    [DecidablePred (grassmannPatchExplainedByList f Λ)] :
    Probability.avg (fun p : PlaneLinePair V =>
      if grassmannPatchExplainedByList f Λ p.plane then (1 : ℝ) else 0) =
      grassmannPatchExplainedMass f Λ := by
  classical
  rw [planeLinePair_pushforward_plane_uniform V
    (fun P : GrassmannSubspace F2 V 2 =>
      if grassmannPatchExplainedByList f Λ P then (1 : ℝ) else 0)]
  rfl

end PlaneLinePairMass

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
