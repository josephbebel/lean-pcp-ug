import UniqueGames.ConstantRegime.GrassmannAgreement.Plane.DecodeCloseF2

/-!
# Concrete planar decoding with exact nonzero-point conditioning

The coarse concrete planar endpoint loses a factor `2` when passing from BLR closeness on all
points to the nonzero points sampled by binary Grassmann lines.  This file keeps the exact
cardinality ratio `|X| / |X \ {0}|` instead.  It records the precise remaining mismatch between
the current all-point BLR close theorem and the paper-facing nonzero-line sampler.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement
open Boolean

section ExactCloseTransfer

variable {X : Type*} [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X]
  [Fintype X] [DecidableEq X]

local instance instFactNatPrimeTwo_exactCloseTransfer : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_exactCloseTransfer : NeZero 2 :=
  ⟨by decide⟩

/--
Exact all-points-to-nonzero-points close transfer for the first sampled line point.

The factor is exactly `|X| / |X \ {0}|`; the earlier coarse endpoint bounds this ratio by `2`.
-/
theorem planeLinePair_point₁_close_failure_le_cardRatio_mul
    [Fintype (GrassmannSubspace F2 X 1)] [Nonempty (GrassmannSubspace F2 X 1)]
    [Fintype (GrassmannSubspace F2 X 2)] [Nonempty (GrassmannSubspace F2 X 2)]
    [∀ S : GrassmannSubspace F2 X 1,
      Fintype (GrassmannPatchOver F2 X (k := 2) S)]
    [∀ S : GrassmannSubspace F2 X 1,
      Nonempty (GrassmannPatchOver F2 X (k := 2) S)]
    [∀ P : GrassmannSubspace F2 X 2,
      Fintype (GrassmannFaceUnder F2 X (r := 1) P)]
    [∀ P : GrassmannSubspace F2 X 2,
      Nonempty (GrassmannFaceUnder F2 X (r := 1) P)]
    [∀ P : GrassmannSubspace F2 X 2,
      DecidableEq (GrassmannFaceUnder F2 X (r := 1) P)]
    (G : X → F2) (F : X →ₗ[F2] F2)
    {δ : ℝ} (hG0 : G 0 = 0)
    (hclose : 1 - δ ≤ f2LinearCloseMass G F) :
    Probability.avg (fun p : PlaneLinePair X =>
      if G p.point₁ = F p.point₁ then (0 : ℝ) else 1) ≤
        ((Fintype.card X : ℝ) / (Fintype.card {x : X // x ≠ 0} : ℝ)) * δ := by
  classical
  have hcardX : 1 < Fintype.card X := by
    rcases (inferInstance : Nonempty (GrassmannSubspace F2 X 1)) with ⟨L⟩
    exact Fintype.one_lt_card_iff.mpr
      ⟨0, grassmannLinePoint X L, by
        exact (grassmannLinePoint_ne_zero X L).symm⟩
  change
    Probability.avg (fun p : PlaneLinePair X =>
      if G (grassmannLinePoint X p.line₁.1) = F (grassmannLinePoint X p.line₁.1) then
        (0 : ℝ)
      else 1) ≤
        ((Fintype.card X : ℝ) / (Fintype.card {x : X // x ≠ 0} : ℝ)) * δ
  rw [planeLinePair_line₁_subspace_uniform
    (V := X)
    (fun L : GrassmannSubspace F2 X 1 =>
      if G (grassmannLinePoint X L) = F (grassmannLinePoint X L) then (0 : ℝ) else 1)]
  rw [avg_grassmannLinePoint_eq_avg_nonzero X
    (fun x => if G x = F x then (0 : ℝ) else 1)]
  have hcond :
      Probability.avg (fun x : {x : X // x ≠ 0} =>
        if G x.1 = F x.1 then (0 : ℝ) else 1) =
        ((Fintype.card X : ℝ) / (Fintype.card {x : X // x ≠ 0} : ℝ)) *
          Probability.avg (fun x : X => if G x = F x then (0 : ℝ) else 1) :=
    avg_subtype_ne_eq_card_ratio_mul_avg (0 : X) hcardX
      (fun x : X => if G x = F x then (0 : ℝ) else 1)
      (by simp [hG0])
  rw [hcond]
  have hfail := f2LinearCloseFailureMass_le_of_closeMass G F hclose
  have hratio_nonneg :
      0 ≤ (Fintype.card X : ℝ) / (Fintype.card {x : X // x ≠ 0} : ℝ) := by
    positivity
  exact mul_le_mul_of_nonneg_left hfail hratio_nonneg

/--
Exact all-points-to-nonzero-points close transfer for the second sampled line point.
-/
theorem planeLinePair_point₂_close_failure_le_cardRatio_mul
    [Fintype (GrassmannSubspace F2 X 1)] [Nonempty (GrassmannSubspace F2 X 1)]
    [Fintype (GrassmannSubspace F2 X 2)] [Nonempty (GrassmannSubspace F2 X 2)]
    [∀ S : GrassmannSubspace F2 X 1,
      Fintype (GrassmannPatchOver F2 X (k := 2) S)]
    [∀ S : GrassmannSubspace F2 X 1,
      Nonempty (GrassmannPatchOver F2 X (k := 2) S)]
    [∀ P : GrassmannSubspace F2 X 2,
      Fintype (GrassmannFaceUnder F2 X (r := 1) P)]
    [∀ P : GrassmannSubspace F2 X 2,
      Nonempty (GrassmannFaceUnder F2 X (r := 1) P)]
    [∀ P : GrassmannSubspace F2 X 2,
      DecidableEq (GrassmannFaceUnder F2 X (r := 1) P)]
    (G : X → F2) (F : X →ₗ[F2] F2)
    {δ : ℝ} (hG0 : G 0 = 0)
    (hclose : 1 - δ ≤ f2LinearCloseMass G F) :
    Probability.avg (fun p : PlaneLinePair X =>
      if G p.point₂ = F p.point₂ then (0 : ℝ) else 1) ≤
        ((Fintype.card X : ℝ) / (Fintype.card {x : X // x ≠ 0} : ℝ)) * δ := by
  classical
  have hcardX : 1 < Fintype.card X := by
    rcases (inferInstance : Nonempty (GrassmannSubspace F2 X 1)) with ⟨L⟩
    exact Fintype.one_lt_card_iff.mpr
      ⟨0, grassmannLinePoint X L, by
        exact (grassmannLinePoint_ne_zero X L).symm⟩
  change
    Probability.avg (fun p : PlaneLinePair X =>
      if G (grassmannLinePoint X p.line₂.1) = F (grassmannLinePoint X p.line₂.1) then
        (0 : ℝ)
      else 1) ≤
        ((Fintype.card X : ℝ) / (Fintype.card {x : X // x ≠ 0} : ℝ)) * δ
  rw [planeLinePair_line₂_subspace_uniform
    (V := X)
    (fun L : GrassmannSubspace F2 X 1 =>
      if G (grassmannLinePoint X L) = F (grassmannLinePoint X L) then (0 : ℝ) else 1)]
  rw [avg_grassmannLinePoint_eq_avg_nonzero X
    (fun x => if G x = F x then (0 : ℝ) else 1)]
  have hcond :
      Probability.avg (fun x : {x : X // x ≠ 0} =>
        if G x.1 = F x.1 then (0 : ℝ) else 1) =
        ((Fintype.card X : ℝ) / (Fintype.card {x : X // x ≠ 0} : ℝ)) *
          Probability.avg (fun x : X => if G x = F x then (0 : ℝ) else 1) :=
    avg_subtype_ne_eq_card_ratio_mul_avg (0 : X) hcardX
      (fun x : X => if G x = F x then (0 : ℝ) else 1)
      (by simp [hG0])
  rw [hcond]
  have hfail := f2LinearCloseFailureMass_le_of_closeMass G F hclose
  have hratio_nonneg :
      0 ≤ (Fintype.card X : ℝ) / (Fintype.card {x : X // x ≠ 0} : ℝ) := by
    positivity
  exact mul_le_mul_of_nonneg_left hfail hratio_nonneg

end ExactCloseTransfer

section AbstractExactPlanar

/--
Abstract planar decoder with a separate close-transfer budget.

This is the same route as `exists_eval_explaining_planes_of_blrLineChecks_on_dual`, but the two
close-check failure masses are bounded by an explicit `δ` instead of being forced to `3ε`.
-/
theorem exists_eval_explaining_planes_of_blrLineChecks_on_dual_two_line_two_close
    {V Plane : Type*}
    [Fact (Nat.Prime 2)] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [Fintype (Module.Dual F2 V)] [DecidableEq (Module.Dual F2 V)]
    [Fintype Plane] [Nonempty Plane]
    (B : Pairing (Module.Dual F2 V)) (hB : B.flip.Nondegenerate)
    (G : Module.Dual F2 V → F2)
    (LineCheck : Fin 3 → Module.Dual F2 V → Module.Dual F2 V → Prop)
    (Explained : (Module.Dual F2 V →ₗ[F2] F2) → Plane → Prop)
    (Line₁ Line₂ : Plane → Prop)
    (Close₁ Close₂ : (Module.Dual F2 V →ₗ[F2] F2) → Plane → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
    [∀ F, DecidablePred (Explained F)]
    [DecidablePred Line₁] [DecidablePred Line₂]
    [∀ F, DecidablePred (Close₁ F)] [∀ F, DecidablePred (Close₂ F)]
    {ε δ : ℝ}
    (hblr_point :
      ∀ x y, (∀ i, LineCheck i x y) → G x + G y = G (x + y))
    (hblr_fail :
      ∀ i : Fin 3,
        Probability.avg (fun x => Probability.avg (fun y =>
          if LineCheck i x y then (0 : ℝ) else 1)) ≤ ε)
    (hplane_point :
      ∀ F P, Line₁ P → Line₂ P → Close₁ F P → Close₂ F P → Explained F P)
    (hLine₁ :
      Probability.avg (fun P => if Line₁ P then (0 : ℝ) else 1) ≤ ε)
    (hLine₂ :
      Probability.avg (fun P => if Line₂ P then (0 : ℝ) else 1) ≤ ε)
    (hClose₁_transfer :
      ∀ F : Module.Dual F2 V →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass G F →
          Probability.avg (fun P => if Close₁ F P then (0 : ℝ) else 1) ≤ δ)
    (hClose₂_transfer :
      ∀ F : Module.Dual F2 V →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass G F →
          Probability.avg (fun P => if Close₂ F P then (0 : ℝ) else 1) ≤ δ) :
    ∃ v : V,
      1 - (2 * ε + 2 * δ) ≤
        Probability.avg (fun P => if Explained (dualEvalLinearF2 v) P then (1 : ℝ) else 0) := by
  have : Nonempty (Module.Dual F2 V) := ⟨0⟩
  have haccept :
      1 - 3 * ε ≤ blrAcceptanceF2 G :=
    blrAcceptance_ge_one_sub_three_mul_of_three_line_checks
      G LineCheck hblr_point hblr_fail
  rcases blr_linear_close_of_high_acceptance_F2 B hB G haccept with ⟨F, hclose⟩
  have hmass :
      1 - (2 * ε + 2 * δ) ≤
        Probability.avg (fun P => if Explained F P then (1 : ℝ) else 0) :=
    planeExplainedMass_ge_one_sub_two_line_two_close
      (Explained F) Line₁ Line₂ (Close₁ F) (Close₂ F)
      (hplane_point F) hLine₁ hLine₂
      (hClose₁_transfer F hclose)
      (hClose₂_transfer F hclose)
  rcases dual_dual_eval_surjective_finiteDimensional F2 V F with ⟨v, hv⟩
  have hF_eq : F = dualEvalLinearF2 v := by
    ext x
    exact hv x
  refine ⟨v, ?_⟩
  simpa [hF_eq] using hmass

end AbstractExactPlanar

section ConcretePlaneDecode

variable {V : Type*}
  [Fact (Nat.Prime 2)] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
  [Fintype (Module.Dual F2 V)] [DecidableEq (Module.Dual F2 V)]

local instance instNeZeroTwo_concretePlaneDecodeExact : NeZero 2 :=
  ⟨by decide⟩

/--
Concrete planar decoder with the exact nonzero-conditioning ratio.

The displayed loss is `2ε + 2ρ(3ε)`, where
`ρ = |V*| / |V* \ {0}|`.  The coarse `1 - 14ε` theorem is the immediate consequence of bounding
`ρ ≤ 2`.
-/
theorem exists_eval_explaining_planes_of_lineChecks_and_incidenceAgreement_cardRatio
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
      1 - (2 * ε + 2 *
        (((Fintype.card (Module.Dual F2 V) : ℝ) /
            (Fintype.card {x : Module.Dual F2 V // x ≠ 0} : ℝ)) * (3 * ε))) ≤
        grassmannPatchExplainedMass f
          ({dualEvalLinearF2 v} : Finset (Module.Dual F2 V →ₗ[F2] F2)) := by
  classical
  let X := Module.Dual F2 V
  let ρ : ℝ :=
    (Fintype.card X : ℝ) / (Fintype.card {x : X // x ≠ 0} : ℝ)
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
      ∀ F : X →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass G F →
          Probability.avg (fun p : PlaneLinePair X =>
            if Close₁ F p then (0 : ℝ) else 1) ≤ ρ * (3 * ε) := by
    intro F hFclose
    exact planeLinePair_point₁_close_failure_le_cardRatio_mul
      (X := X) G F (δ := 3 * ε)
      (pluralityLineFunction_zero X g) hFclose
  have hClose₂ :
      ∀ F : X →ₗ[F2] F2,
        1 - 3 * ε ≤ f2LinearCloseMass G F →
          Probability.avg (fun p : PlaneLinePair X =>
            if Close₂ F p then (0 : ℝ) else 1) ≤ ρ * (3 * ε) := by
    intro F hFclose
    exact planeLinePair_point₂_close_failure_le_cardRatio_mul
      (X := X) G F (δ := 3 * ε)
      (pluralityLineFunction_zero X g) hFclose
  have hplane_point :
      ∀ F p, Line₁ p → Line₂ p → Close₁ F p → Close₂ F p → Explained F p := by
    intro F p h₁ h₂ hc₁ hc₂
    exact p.plane_eq_globalRestrict_of_two_good_close f g F h₁ h₂ hc₁ hc₂
  rcases exists_eval_explaining_planes_of_blrLineChecks_on_dual_two_line_two_close
      (V := V) (Plane := PlaneLinePair X)
      B hB G LineCheck Explained Line₁ Line₂ Close₁ Close₂
      hblr_point hblr_fail hplane_point hLine₁ hLine₂ hClose₁ hClose₂ with
    ⟨v, hv⟩
  let ell : X →ₗ[F2] F2 := dualEvalLinearF2 v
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
      1 - (2 * ε + 2 * (ρ * (3 * ε))) ≤
        Probability.avg (fun p : PlaneLinePair X =>
          if grassmannPatchExplainedByList f ({ell} : Finset (X →ₗ[F2] F2)) p.plane
            then (1 : ℝ) else 0) := by
    rw [hrewrite] at hv
    exact hv
  have hmass :=
    planeLinePair_patchExplainedMass_eq_grassmannPatchExplainedMass
      X f ({ell} : Finset (X →ₗ[F2] F2))
  rw [hmass] at hvpair
  simpa [ρ, ell] using hvpair

/--
Planar decoding from plane-pair agreement, with the exact nonzero-conditioning ratio and the
three BLR line-check failure transfers left explicit.

This is the plurality-specialized version of
`exists_eval_explaining_planes_of_lineChecks_and_incidenceAgreement_cardRatio`: pair agreement of
the plane family supplies the line-incidence agreement with the plurality line function.
-/
theorem exists_eval_explaining_planes_of_pairAgreement_and_lineChecks_cardRatio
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
    (LineCheck : Fin 3 → Module.Dual F2 V → Module.Dual F2 V → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
    {ε : ℝ}
    (hblr_point :
      ∀ x y, (∀ i, LineCheck i x y) →
        pluralityLineFunction (Module.Dual F2 V)
              (grassmannPlurality F2 (Module.Dual F2 V) f) x +
            pluralityLineFunction (Module.Dual F2 V)
              (grassmannPlurality F2 (Module.Dual F2 V) f) y =
          pluralityLineFunction (Module.Dual F2 V)
            (grassmannPlurality F2 (Module.Dual F2 V) f) (x + y))
    (hblr_fail :
      ∀ i : Fin 3,
        Probability.avg (fun x : Module.Dual F2 V => Probability.avg (fun y : Module.Dual F2 V =>
          if LineCheck i x y then (0 : ℝ) else 1)) ≤ ε)
    (hpair : 1 - ε ≤
      grassmannPairAgreement F2 (Module.Dual F2 V) (r := 1) f) :
    ∃ v : V,
      1 - (2 * ε + 2 *
        (((Fintype.card (Module.Dual F2 V) : ℝ) /
            (Fintype.card {x : Module.Dual F2 V // x ≠ 0} : ℝ)) * (3 * ε))) ≤
        grassmannPatchExplainedMass f
          ({dualEvalLinearF2 v} : Finset (Module.Dual F2 V →ₗ[F2] F2)) := by
  classical
  let X := Module.Dual F2 V
  let g : ∀ L : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X L :=
    grassmannPlurality F2 X f
  have hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 X (r := 1) f g := by
    exact le_trans hpair
      (grassmannPlurality_incidenceAgreement_ge_pairAgreement F2 X f)
  exact exists_eval_explaining_planes_of_lineChecks_and_incidenceAgreement_cardRatio
    B hB f g LineCheck hblr_point hblr_fail hinc

/--
Coarse plurality-specialized planar endpoint.

This is the downstream-friendly `1 - 14ε` corollary from plane pair agreement plus the three BLR
line-check failure transfers.  The exact cardinal-ratio theorem above records the sharper
constant information.
-/
theorem exists_eval_explaining_planes_of_pairAgreement_and_lineChecks_coarse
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
    (LineCheck : Fin 3 → Module.Dual F2 V → Module.Dual F2 V → Prop)
    [∀ i x y, Decidable (LineCheck i x y)]
    {ε : ℝ}
    (hblr_point :
      ∀ x y, (∀ i, LineCheck i x y) →
        pluralityLineFunction (Module.Dual F2 V)
              (grassmannPlurality F2 (Module.Dual F2 V) f) x +
            pluralityLineFunction (Module.Dual F2 V)
              (grassmannPlurality F2 (Module.Dual F2 V) f) y =
          pluralityLineFunction (Module.Dual F2 V)
            (grassmannPlurality F2 (Module.Dual F2 V) f) (x + y))
    (hblr_fail :
      ∀ i : Fin 3,
        Probability.avg (fun x : Module.Dual F2 V => Probability.avg (fun y : Module.Dual F2 V =>
          if LineCheck i x y then (0 : ℝ) else 1)) ≤ ε)
    (hpair : 1 - ε ≤
      grassmannPairAgreement F2 (Module.Dual F2 V) (r := 1) f) :
    ∃ v : V,
      1 - 14 * ε ≤
        grassmannPatchExplainedMass f
          ({dualEvalLinearF2 v} : Finset (Module.Dual F2 V →ₗ[F2] F2)) := by
  classical
  let X := Module.Dual F2 V
  let g : ∀ L : GrassmannSubspace F2 X 1, GrassmannFunctional F2 X L :=
    grassmannPlurality F2 X f
  have hinc : 1 - ε ≤ grassmannIncidenceAgreement F2 X (r := 1) f g := by
    exact le_trans hpair
      (grassmannPlurality_incidenceAgreement_ge_pairAgreement F2 X f)
  exact exists_eval_explaining_planes_of_lineChecks_and_incidenceAgreement_coarse
    B hB f g LineCheck hblr_point hblr_fail hinc

end ConcretePlaneDecode

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
