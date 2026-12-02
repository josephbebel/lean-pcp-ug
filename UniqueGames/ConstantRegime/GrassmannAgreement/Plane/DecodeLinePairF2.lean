import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairExplainF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairMassF2
import UniqueGames.GrassmannAgreement.Plane.DecodeEvalF2

/-!
# Concrete plane-line-pair planar decoder

This file instantiates the abstract planar BLR decoder with the concrete binary
`PlaneLinePair` predicates.  The remaining hypotheses are exactly the distributional
failure-transfer estimates: three BLR line-check failure bounds, two sampled-line incidence
failure bounds, and the two close-point transfer bounds.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section ConcretePlaneDecode

variable {V : Type*}
  [Fact (Nat.Prime 2)] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
  [Fintype (Module.Dual F2 V)] [DecidableEq (Module.Dual F2 V)]

local instance instNeZeroTwo_concretePlaneDecode : NeZero 2 :=
  ⟨by decide⟩

/--
Concrete planar decoding over binary Grassmann planes, modulo the sampler failure-transfer
estimates.  The output is the direct Grassmann patch-explained mass for the singleton global
evaluation functional.
-/
theorem exists_eval_explaining_planes_of_planeLinePair_failure_bounds
    [Fintype (GrassmannSubspace F2 (Module.Dual F2 V) 2)]
    [Nonempty (GrassmannSubspace F2 (Module.Dual F2 V) 2)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      Fintype (GrassmannFaceUnder F2 (Module.Dual F2 V) (r := 1) P)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      Nonempty (GrassmannFaceUnder F2 (Module.Dual F2 V) (r := 1) P)]
    [∀ P : GrassmannSubspace F2 (Module.Dual F2 V) 2,
      DecidableEq (GrassmannFaceUnder F2 (Module.Dual F2 V) (r := 1) P)]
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
    (g : ∀ L : GrassmannSubspace F2 (Module.Dual F2 V) 1,
      GrassmannFunctional F2 (Module.Dual F2 V) L)
    (LineCheck : Fin 3 → Module.Dual F2 V → Module.Dual F2 V → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
    [∀ p : PlaneLinePair (Module.Dual F2 V),
      Decidable
        (grassmannGoodFace F2 (Module.Dual F2 V) (r := 1) (k := 2)
          f g p.plane p.line₁)]
    [∀ p : PlaneLinePair (Module.Dual F2 V),
      Decidable
        (grassmannGoodFace F2 (Module.Dual F2 V) (r := 1) (k := 2)
          f g p.plane p.line₂)]
    {ε : ℝ}
    (hblr_point :
      ∀ x y, (∀ i, LineCheck i x y) →
        pluralityLineFunction (Module.Dual F2 V) g x +
            pluralityLineFunction (Module.Dual F2 V) g y =
          pluralityLineFunction (Module.Dual F2 V) g (x + y))
    (hblr_fail :
      ∀ i : Fin 3,
        Probability.avg (fun x : Module.Dual F2 V => Probability.avg (fun y : Module.Dual F2 V =>
          if LineCheck i x y then (0 : ℝ) else 1)) ≤ ε)
    (hLine₁ :
      Probability.avg (fun p : PlaneLinePair (Module.Dual F2 V) =>
        if grassmannGoodFace F2 (Module.Dual F2 V) (r := 1) (k := 2)
            f g p.plane p.line₁ then (0 : ℝ) else 1) ≤ ε)
    (hLine₂ :
      Probability.avg (fun p : PlaneLinePair (Module.Dual F2 V) =>
        if grassmannGoodFace F2 (Module.Dual F2 V) (r := 1) (k := 2)
            f g p.plane p.line₂ then (0 : ℝ) else 1) ≤ ε)
    (hClose₁_transfer :
      ∀ F : Module.Dual F2 V →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass (pluralityLineFunction (Module.Dual F2 V) g) F →
          Probability.avg (fun p : PlaneLinePair (Module.Dual F2 V) =>
            if pluralityLineFunction (Module.Dual F2 V) g p.point₁ = F p.point₁
              then (0 : ℝ) else 1) ≤ 3 * ε)
    (hClose₂_transfer :
      ∀ F : Module.Dual F2 V →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass (pluralityLineFunction (Module.Dual F2 V) g) F →
          Probability.avg (fun p : PlaneLinePair (Module.Dual F2 V) =>
            if pluralityLineFunction (Module.Dual F2 V) g p.point₂ = F p.point₂
              then (0 : ℝ) else 1) ≤ 3 * ε) :
    ∃ v : V,
      1 - 8 * ε ≤
        grassmannPatchExplainedMass f
          ({dualEvalLinearF2 v} : Finset (Module.Dual F2 V →ₗ[F2] F2)) := by
  classical
  let X := Module.Dual F2 V
  let G : X → F2 := pluralityLineFunction X g
  let Explained : (X →ₗ[F2] F2) → PlaneLinePair X → Prop :=
    fun F p => f p.plane = GrassmannFunctional.globalRestrict F p.plane
  let Line₁ : PlaneLinePair X → Prop :=
    fun p => grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₁
  let Line₂ : PlaneLinePair X → Prop :=
    fun p => grassmannGoodFace F2 X (r := 1) (k := 2) f g p.plane p.line₂
  let Close₁ : (X →ₗ[F2] F2) → PlaneLinePair X → Prop :=
    fun F p => G p.point₁ = F p.point₁
  let Close₂ : (X →ₗ[F2] F2) → PlaneLinePair X → Prop :=
    fun F p => G p.point₂ = F p.point₂
  have hplane_point :
      ∀ F p, Line₁ p → Line₂ p → Close₁ F p → Close₂ F p → Explained F p := by
    intro F p h₁ h₂ hc₁ hc₂
    exact p.plane_eq_globalRestrict_of_two_good_close f g F h₁ h₂ hc₁ hc₂
  rcases exists_eval_explaining_planes_of_blrLineChecks_on_dual
      (V := V) (Plane := PlaneLinePair X)
      B hB G LineCheck Explained Line₁ Line₂ Close₁ Close₂
      hblr_point hblr_fail hplane_point hLine₁ hLine₂
      hClose₁_transfer hClose₂_transfer with
    ⟨v, hv⟩
  refine ⟨v, ?_⟩
  let ell : X →ₗ[F2] F2 := dualEvalLinearF2 v
  have hrewrite :
      Probability.avg (fun p : PlaneLinePair X =>
        if f p.plane = GrassmannFunctional.globalRestrict ell p.plane then (1 : ℝ) else 0) =
      Probability.avg (fun p : PlaneLinePair X =>
        if grassmannPatchExplainedByList f ({ell} : Finset (X →ₗ[F2] F2)) p.plane
          then (1 : ℝ) else 0) := by
    apply Probability.avg_eq_of_const
    intro p
    by_cases hp : f p.plane = GrassmannFunctional.globalRestrict ell p.plane
    · simp [grassmannPatchExplainedByList, hp, ell]
    · simp [grassmannPatchExplainedByList, hp, ell]
  have hv' :
      1 - 8 * ε ≤
        Probability.avg (fun p : PlaneLinePair X =>
          if grassmannPatchExplainedByList f ({ell} : Finset (X →ₗ[F2] F2)) p.plane
            then (1 : ℝ) else 0) := by
    have hv0 :
        1 - 8 * ε ≤
          Probability.avg (fun p : PlaneLinePair X =>
            if f p.plane = GrassmannFunctional.globalRestrict ell p.plane then (1 : ℝ) else 0) := by
      simpa [Explained, ell] using hv
    rw [hrewrite] at hv0
    exact hv0
  have hmass :=
    planeLinePair_patchExplainedMass_eq_grassmannPatchExplainedMass
      X f ({ell} : Finset (X →ₗ[F2] F2))
  rw [hmass] at hv'
  simpa [ell] using hv'

end ConcretePlaneDecode

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
