import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.DecodeExactF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LineChecksF2

/-!
# Planar decoding with the concrete point-pair BLR checks

This file connects the concrete `planeBLRLineCheck` predicate to the existing coarse planar
decoder.  The remaining quantitative input is the real distributional work: bounding the
three concrete line-check failure masses by the plane-pair agreement error.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section ConcretePlaneLineCheckDecode

variable {V : Type*}
  [Fact (Nat.Prime 2)] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
  [Fintype (Module.Dual F2 V)] [DecidableEq (Module.Dual F2 V)]

local instance instNeZeroTwo_planeLineCheckDecode : NeZero 2 :=
  ⟨by decide⟩

/--
Coarse planar endpoint specialized to the concrete point-pair BLR line checks.

This removes the abstract pointwise BLR hypothesis from
`exists_eval_explaining_planes_of_pairAgreement_and_lineChecks_coarse`; the only remaining
external input is the three failure-mass estimates for the concrete checks.
-/
theorem exists_eval_explaining_planes_of_pairAgreement_and_planeBLRLineChecks_coarse
    [Fintype (GrassmannSubspace F2 (Module.Dual F2 V) 1)]
    [Nonempty (GrassmannSubspace F2 (Module.Dual F2 V) 1)]
    [Fintype (GrassmannSubspace F2 (Module.Dual F2 V) 2)]
    [Nonempty (GrassmannSubspace F2 (Module.Dual F2 V) 2)]
    [∀ S : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      Fintype (GrassmannPatchOver F2 (Module.Dual F2 V) (k := 2) S)]
    [∀ S : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      Nonempty (GrassmannPatchOver F2 (Module.Dual F2 V) (k := 2) S)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      Fintype (GrassmannFaceUnder F2 (Module.Dual F2 V) (r := 1) P)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      Nonempty (GrassmannFaceUnder F2 (Module.Dual F2 V) (r := 1) P)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      DecidableEq (GrassmannFaceUnder F2 (Module.Dual F2 V) (r := 1) P)]
    [∀ L : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      Fintype (GrassmannFunctional F2 (Module.Dual F2 V) L)]
    [∀ L : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      Nonempty (GrassmannFunctional F2 (Module.Dual F2 V) L)]
    [∀ L : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      DecidableEq (GrassmannFunctional F2 (Module.Dual F2 V) L)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      DecidableEq (GrassmannFunctional F2 (Module.Dual F2 V) P)]
    (B : Pairing (Module.Dual F2 V)) (hB : B.flip.Nondegenerate)
    (f : ∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      GrassmannFunctional F2 (Module.Dual F2 V) P)
    [∀ ell : Module.Dual F2 V →ₗ[F2] F2,
      DecidablePred
        (grassmannPatchExplainedByList f
          ({ell} : Finset (Module.Dual F2 V →ₗ[F2] F2)))]
    [∀ P S,
      Decidable
        (grassmannGoodFace F2 (Module.Dual F2 V) (r := 1) (k := 2)
          f (grassmannPlurality F2 (Module.Dual F2 V) f) P S)]
    [∀ i x y,
      Decidable
        (planeBLRLineCheck (Module.Dual F2 V) f
          (grassmannPlurality F2 (Module.Dual F2 V) f) i x y)]
    {ε : ℝ}
    (hblr_fail :
      ∀ i : Fin 3,
        Probability.avg (fun x : Module.Dual F2 V =>
          Probability.avg (fun y : Module.Dual F2 V =>
            if planeBLRLineCheck (Module.Dual F2 V) f
                (grassmannPlurality F2 (Module.Dual F2 V) f) i x y then
              (0 : ℝ)
            else 1)) ≤ ε)
    (hpair : 1 - ε ≤
      grassmannPairAgreement F2 (Module.Dual F2 V) (r := 1) f) :
    ∃ v : V,
      1 - 14 * ε ≤
        grassmannPatchExplainedMass f
          ({dualEvalLinearF2 v} : Finset (Module.Dual F2 V →ₗ[F2] F2)) := by
  classical
  exact exists_eval_explaining_planes_of_pairAgreement_and_lineChecks_coarse
    (V := V) B hB f
    (planeBLRLineCheck (Module.Dual F2 V) f
      (grassmannPlurality F2 (Module.Dual F2 V) f))
    (by
      intro x y hchecks
      exact planeBLRLineCheck_all_implies_blr
        (Module.Dual F2 V) f (grassmannPlurality F2 (Module.Dual F2 V) f)
        x y hchecks)
    hblr_fail hpair

end ConcretePlaneLineCheckDecode

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
