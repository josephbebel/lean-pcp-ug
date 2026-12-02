import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.DecodeLinePairF2
import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.LinePairCloseF2

/-!
# Concrete planar decoding with proved close-point transfer

This file composes the concrete plane-line-pair decoder with the proved sampled-line incidence
transfer and the honest all-points-to-nonzero-points close transfer.  The resulting endpoint has
constant `14` rather than the paper-facing `8`, because `f2LinearCloseMass` is currently an
all-point closeness statement while the plane-line sampler observes nonzero line points.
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

local instance instNeZeroTwo_concretePlaneDecodeClose : NeZero 2 :=
  ⟨by decide⟩

/--
Concrete planar decoding once the three BLR line-check failure bounds and the plane-line
incidence agreement are supplied.  Compared with
`exists_eval_explaining_planes_of_planeLinePair_failure_bounds`, this theorem proves the two
sampled-line incidence transfers and the two close-point transfers internally.

The close-point transfer uses the currently available all-point BLR close theorem, so it pays a
factor `2` for conditioning on nonzero line points and gives `1 - 14ε`.
-/
theorem exists_eval_explaining_planes_of_lineChecks_and_incidenceAgreement_coarse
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
    [∀ P S,
      Decidable
        (grassmannGoodFace F2 (Module.Dual F2 V) (r := 1) (k := 2) f g P S)]
    (LineCheck : Fin 3 → Module.Dual F2 V → Module.Dual F2 V → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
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
    (hinc : 1 - ε ≤
      grassmannIncidenceAgreement F2 (Module.Dual F2 V) (r := 1) f g) :
    ∃ v : V,
      1 - 14 * ε ≤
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
  have haccept :
      1 - 3 * ε ≤ blrAcceptanceF2 G :=
    blrAcceptance_ge_one_sub_three_mul_of_three_line_checks
      G LineCheck hblr_point hblr_fail
  rcases blr_linear_close_of_high_acceptance_F2 B hB G haccept with
    ⟨F, hFclose⟩
  have hLine₁ :
      Probability.avg (fun p : PlaneLinePair X =>
        if Line₁ p then (0 : ℝ) else 1) ≤ ε := by
    exact planeLinePair_line₁_failure_le_of_incidenceAgreement
      (V := X) f g hinc
  have hLine₂ :
      Probability.avg (fun p : PlaneLinePair X =>
        if Line₂ p then (0 : ℝ) else 1) ≤ ε := by
    exact planeLinePair_line₂_failure_le_of_incidenceAgreement
      (V := X) f g hinc
  have hClose₁ :
      Probability.avg (fun p : PlaneLinePair X =>
        if Close₁ F p then (0 : ℝ) else 1) ≤ 6 * ε := by
    have h :=
      planeLinePair_point₁_close_failure_le_two_mul
        (X := X) G F (δ := 3 * ε)
        (pluralityLineFunction_zero X g) hFclose
    nlinarith
  have hClose₂ :
      Probability.avg (fun p : PlaneLinePair X =>
        if Close₂ F p then (0 : ℝ) else 1) ≤ 6 * ε := by
    have h :=
      planeLinePair_point₂_close_failure_le_two_mul
        (X := X) G F (δ := 3 * ε)
        (pluralityLineFunction_zero X g) hFclose
    nlinarith
  have hplane_point :
      ∀ p, Line₁ p → Line₂ p → Close₁ F p → Close₂ F p → Explained F p := by
    intro p h₁ h₂ hc₁ hc₂
    exact p.plane_eq_globalRestrict_of_two_good_close f g F h₁ h₂ hc₁ hc₂
  have hpair_mass :
      1 - (2 * ε + 2 * (6 * ε)) ≤
        Probability.avg (fun p : PlaneLinePair X =>
          if Explained F p then (1 : ℝ) else 0) :=
    planeExplainedMass_ge_one_sub_two_line_two_close
      (Explained F) Line₁ Line₂ (Close₁ F) (Close₂ F)
      hplane_point hLine₁ hLine₂ hClose₁ hClose₂
  have hpair_mass' :
      1 - 14 * ε ≤
        Probability.avg (fun p : PlaneLinePair X =>
          if Explained F p then (1 : ℝ) else 0) := by
    nlinarith
  rcases dual_dual_eval_surjective_finiteDimensional F2 V F with ⟨v, hv⟩
  let ell : X →ₗ[F2] F2 := dualEvalLinearF2 v
  have hF_eq : F = ell := by
    ext x
    exact hv x
  refine ⟨v, ?_⟩
  have hrewrite :
      Probability.avg (fun p : PlaneLinePair X =>
        if Explained ell p then (1 : ℝ) else 0) =
      Probability.avg (fun p : PlaneLinePair X =>
        if grassmannPatchExplainedByList f ({ell} : Finset (X →ₗ[F2] F2)) p.plane
          then (1 : ℝ) else 0) := by
    apply Probability.avg_eq_of_const
    intro p
    by_cases hp : f p.plane = GrassmannFunctional.globalRestrict ell p.plane
    · simp [Explained, grassmannPatchExplainedByList, hp, ell]
    · simp [Explained, grassmannPatchExplainedByList, hp, ell]
  have hvpair :
      1 - 14 * ε ≤
        Probability.avg (fun p : PlaneLinePair X =>
          if grassmannPatchExplainedByList f ({ell} : Finset (X →ₗ[F2] F2)) p.plane
            then (1 : ℝ) else 0) := by
    have htmp :
        1 - 14 * ε ≤
          Probability.avg (fun p : PlaneLinePair X =>
            if Explained ell p then (1 : ℝ) else 0) := by
      simpa [hF_eq, ell] using hpair_mass'
    rw [hrewrite] at htmp
    exact htmp
  have hmass :=
    planeLinePair_patchExplainedMass_eq_grassmannPatchExplainedMass
      X f ({ell} : Finset (X →ₗ[F2] F2))
  rw [hmass] at hvpair
  simpa [ell] using hvpair

end ConcretePlaneDecode

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
