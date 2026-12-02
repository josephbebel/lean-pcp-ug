import UniqueGames.ConstantRegime.InfluenceList.TailAware.Availability
import UniqueGames.ConstantRegime.InfluenceList.Borell.CompactCalculus
import UniqueGames.ConstantRegime.InfluenceList.NoCommonExistence

/-!
# Tail-aware Doob existence endpoint

This file is the public endpoint for the corrected Doob/Lindeberg route.  It
replaces the obsolete variance-profile endpoint: the analytic input is now the
tail-aware low/high Doob package, together with the common-influence fiber
replacement theorem and the q-ary low-degree `L² → L⁴` estimate.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/--
Fiber-replacement availability for selected regularized-Borell scalars.

This is the compact Borell input needed by the tail-aware route, stated
directly for `TailAwareDoobNoCommonScalars` so the corrected endpoint does not
go through the obsolete variance-profile structures.
-/
def TailAwareDoobFiberReplacementAvailableAtScalars
    (q : ℕ) [NeZero q] (rhoPrime delta C : ℝ) : Prop :=
  ∀ {rho eps : ℝ} (params : TailAwareDoobNoCommonScalars q rho eps),
    params.rhoPrime = rhoPrime →
    params.delta = delta →
      ∀ {R : ℕ} [NeZero R],
        ∀ (π : Equiv.Perm (Fin R))
          (f g : LongCodeRealFunc q R),
          (∀ x : LongCodePoint q R, 0 ≤ f x) →
          (∀ x : LongCodePoint q R, f x ≤ 1) →
          (∀ x : LongCodePoint q R, 0 ≤ g x) →
          (∀ x : LongCodePoint q R, g x ≤ 1) →
            LongCodeDoobFiberReplacementStep params.rhoPrime params.delta C
              params.rhoPrime_unit
              (longCodeNoise (q := q) (R := R) params.lam f)
              (longCodeNoise (q := q) (R := R) params.lam
                (longCodePermuteRealFunc (q := q) (R := R) π g))

/--
Selected-scalar fiber replacement follows from compact unit-square pointwise
Borell controls.
-/
theorem exists_tailAwareDoobFiberReplacementAvailableAtScalars_of_unitSquarePointwiseTaylorControls
    {q : ℕ} [NeZero q] {rhoPrime delta C₃ c₀ : ℝ}
    (hrhoPrime_pos : 0 < rhoPrime)
    (hrhoPrime_lt : rhoPrime < 1)
    (hdelta_pos : 0 < delta)
    (hdelta_lt : delta < 1 / 2)
    (hcontrols :
      RegularizedBorellUnitSquarePointwiseTaylorConcavityControls
        rhoPrime delta C₃ c₀) :
    ∃ C : ℝ,
      0 < C ∧
        TailAwareDoobFiberReplacementAvailableAtScalars
          q rhoPrime delta C := by
  rcases exists_borellJRegularizedMixedXY_upperBound
      (ρ := rhoPrime) (δ := delta) hdelta_pos hdelta_lt with
    ⟨Cxy, hCxy, hCxy_bound⟩
  let C : ℝ := oneCoordinateReplacementConstant C₃ (q : ℝ) c₀ (Cxy * rhoPrime)
  refine ⟨C, ?_, ?_⟩
  · exact oneCoordinateReplacementConstant_pos_of_C3_K_pos
      hcontrols.C3_pos (by exact_mod_cast Nat.pos_of_neZero q)
  · intro rho eps params hparamsRho hparamsDelta R _instR π f g hf0 hf1 hg0 hg1
    let gπ : LongCodeRealFunc q R :=
      longCodePermuteRealFunc (q := q) (R := R) π g
    let F : LongCodeRealFunc q R :=
      longCodeNoise (q := q) (R := R) params.lam f
    let G : LongCodeRealFunc q R :=
      longCodeNoise (q := q) (R := R) params.lam gπ
    have hgπ0 : ∀ x : LongCodePoint q R, 0 ≤ gπ x := by
      simpa [gπ] using
        longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0
    have hgπ1 : ∀ x : LongCodePoint q R, gπ x ≤ 1 := by
      simpa [gπ] using
        longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1
    have hFmem : ∀ x : LongCodePoint q R, F x ∈ Set.Icc (0 : ℝ) 1 := by
      intro x
      exact longCodeNoise_mem_unitInterval_of_unitInterval
        (q := q) (R := R) params.lam_unit.1 params.lam_unit.2
        hf0 hf1 x
    have hGmem : ∀ x : LongCodePoint q R, G x ∈ Set.Icc (0 : ℝ) 1 := by
      intro x
      exact longCodeNoise_mem_unitInterval_of_unitInterval
        (q := q) (R := R) params.lam_unit.1 params.lam_unit.2
        hgπ0 hgπ1 x
    have hlocal :
        ∀ k : ℕ, k < R →
          ∀ xy : LongCodePoint q R × LongCodePoint q R,
            RegularizedBorellLocalPointwiseTaylorConcavityControls
              params.rhoPrime params.delta C₃ c₀
              (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
              (longCodeDoobFiberBase (q := q) (R := R) k G xy.2) := by
      intro k hk xy
      have hx :
          longCodeDoobFiberBase (q := q) (R := R) k F xy.1
            ∈ Set.Icc (0 : ℝ) 1 :=
        longCodeDoobReveal_mem_Icc
          (q := q) (R := R) k F hFmem xy.1
      have hy :
          longCodeDoobFiberBase (q := q) (R := R) k G xy.2
            ∈ Set.Icc (0 : ℝ) 1 :=
        longCodeDoobReveal_mem_Icc
          (q := q) (R := R) k G hGmem xy.2
      simpa [hparamsRho, hparamsDelta] using
        hcontrols.controls
          (longCodeDoobFiberBase (q := q) (R := R) k F xy.1)
          (longCodeDoobFiberBase (q := q) (R := R) k G xy.2)
          hx hy
    exact
      longCodeDoobFiberReplacementStep_of_uniformBorellPointwiseTaylorControls
        (q := q) (R := R) (ρ := params.rhoPrime)
        (δ := params.delta) (C := C)
        (C₃ := C₃) (c₀ := c₀) (Cxy := Cxy)
        params.rhoPrime_unit
        (by rwa [hparamsRho])
        (by rwa [hparamsRho])
        (by rwa [hparamsDelta])
        (by rwa [hparamsDelta])
        (le_of_lt hcontrols.C3_pos) hcontrols.c0_pos hCxy
        (by
          rw [hparamsRho])
        (by
          intro x y hx hy
          simpa [hparamsRho, hparamsDelta] using hCxy_bound x y hx hy)
        F G hFmem hGmem hlocal

/--
Compact regularized-Borell calculus supplies one replacement constant for each
selected `rhoPrime, delta` pair.
-/
theorem exists_tailAwareDoobFiberReplacementAvailableAtScalars
    {q : ℕ} [NeZero q] {rhoPrime delta : ℝ}
    (hrhoPrime : 0 < rhoPrime ∧ rhoPrime < 1)
    (hdelta_pos : 0 < delta)
    (hdelta_lt : delta < 1 / 2) :
    ∃ C : ℝ,
      0 < C ∧
        TailAwareDoobFiberReplacementAvailableAtScalars
          q rhoPrime delta C := by
  rcases exists_regularizedBorellCompactDerivativeControls
      (ρ := rhoPrime) (δ := delta)
      hrhoPrime.1 hrhoPrime.2 hdelta_pos hdelta_lt with
    ⟨C₃, c₀, hcompact⟩
  have hpointwise :
      RegularizedBorellUnitSquarePointwiseTaylorConcavityControls
        rhoPrime delta C₃ c₀ :=
    regularizedBorellCompactPointwiseCalculus
      hrhoPrime hdelta_pos hdelta_lt hcompact
  exact
    exists_tailAwareDoobFiberReplacementAvailableAtScalars_of_unitSquarePointwiseTaylorControls
      (q := q) (rhoPrime := rhoPrime) (delta := delta)
      (C₃ := C₃) (c₀ := c₀)
      hrhoPrime.1 hrhoPrime.2 hdelta_pos hdelta_lt hpointwise

/-- Scalar data for the tail-aware q-ary Doob theorem, before adding the
compact Borell fiber-replacement proof. -/
structure TailAwareDoobQaryScalarPackage
    (q : ℕ) [NeZero q] (rho eps : ℝ) : Type where
  params : TailAwareDoobNoCommonScalars q rho eps
  d : ℕ
  theta : ℝ
  Ccommon : ℝ
  theta_bound : UniformQaryTheta24Bound (q : ℝ) theta
  theta_pos : 0 < theta
  K_dom : qaryHypercontractive24K theta d ≤ params.K
  Ccommon_nonneg : 0 ≤ Ccommon
  C_dom : Ccommon * ((q : ℝ) / (1 - params.rhoPrime)) ≤ params.C
  tau_pos : 0 < params.tau
  tailBudget :
    2 * (params.lam ^ (2 : ℕ)) ^ (d + 1) ≤ params.Rtail

/--
Selected scalar and analytic data for the tail-aware q-ary Doob theorem.

The `commonFiber` field is deliberately the only remaining local Borell
replacement input.  The low-degree fourth-moment estimate and the last-support
tail budget are the concrete hypercontractive/high-degree data used by the
new route, so the old full-increment variance-profile contract is not exposed.
-/
structure TailAwareDoobQaryAnalyticPackage
    (q : ℕ) [NeZero q] (rho eps : ℝ) : Type
    extends TailAwareDoobQaryScalarPackage q rho eps where
  commonFiber :
    ∀ {R : ℕ} [NeZero R],
      ∀ (π : Equiv.Perm (Fin R))
        (f g : LongCodeRealFunc q R),
        (∀ x : LongCodePoint q R, 0 ≤ f x) →
        (∀ x : LongCodePoint q R, f x ≤ 1) →
        (∀ x : LongCodePoint q R, 0 ≤ g x) →
        (∀ x : LongCodePoint q R, g x ≤ 1) →
          LongCodeDoobFiberReplacementStep
            params.rhoPrime params.delta Ccommon params.rhoPrime_unit
            (longCodeNoise (q := q) (R := R) params.lam f)
            (longCodeNoise (q := q) (R := R) params.lam
              (longCodePermuteRealFunc (q := q) (R := R) π g))

namespace TailAwareDoobQaryScalarPackage

/--
Add a selected-scalar compact Borell fiber-replacement theorem to a scalar
package, producing the analytic package consumed by the no-common endpoint.
-/
def toAnalyticPackage
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    (S : TailAwareDoobQaryScalarPackage q rho eps)
    (fiberAvailable :
      TailAwareDoobFiberReplacementAvailableAtScalars
        q S.params.rhoPrime S.params.delta S.Ccommon) :
    TailAwareDoobQaryAnalyticPackage q rho eps where
  toTailAwareDoobQaryScalarPackage := S
  commonFiber := by
    intro R _instR π f g hf0 hf1 hg0 hg1
    exact fiberAvailable S.params rfl rfl π f g hf0 hf1 hg0 hg1

end TailAwareDoobQaryScalarPackage

namespace TailAwareDoobQaryAnalyticPackage

/--
The bundled tail-aware analytic package gives the paper-facing two-function
no-common theorem at its selected degree and influence threshold.
-/
theorem twoFunctionNoCommon
    {q : ℕ} [NeZero q] {rho eps : ℝ}
    (S : TailAwareDoobQaryAnalyticPackage q rho eps) :
    TwoFunctionNoCommonInfluenceInvarianceQary q rho
      (longCodeBorellFiberBenchmark q rho eps) S.d S.params.tau := by
  exact
    twoFunctionNoCommon_of_commonFiber_and_qaryHypercontractive
      (q := q) (rho := rho) (eps := eps) S.params
      (θ := S.theta) (Ccommon := S.Ccommon) S.d
      S.theta_bound S.theta_pos S.K_dom
      S.Ccommon_nonneg S.C_dom S.commonFiber S.tailBudget

end TailAwareDoobQaryAnalyticPackage

/--
Existential availability of the corrected q-ary Doob analytic package for every
requested local error.
-/
def TailAwareDoobQaryAnalyticPackagesAvailable
    (q : ℕ) [NeZero q] (rho : ℝ) : Prop :=
  ∀ {eps : ℝ}, 0 < eps →
    Nonempty (TailAwareDoobQaryAnalyticPackage q rho eps)

/--
Tail-aware analytic package availability implies the standard existential
two-function no-common theorem consumed by the verifier/list-soundness layer.
-/
theorem twoFunctionNoCommonExistence_of_tailAwareDoobQaryAnalyticPackages
    {q : ℕ} [NeZero q] {rho : ℝ}
    (H : TailAwareDoobQaryAnalyticPackagesAvailable q rho) :
    TwoFunctionNoCommonInfluenceInvarianceExistsQary q rho := by
  intro eps heps
  rcases H heps with ⟨S⟩
  exact
    ⟨S.d, S.params.tau, S.tau_pos,
      TailAwareDoobQaryAnalyticPackage.twoFunctionNoCommon S⟩

section
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Final folded-verifier YES/NO gap from the corrected tail-aware Doob analytic
endpoint, with the actual Borell partition margin.

The remaining non-analytic input is the outer bounded-list soundness hypothesis
`G.ListSound`, supplied at use sites by the external PCP/reduction layer.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_tailAwareDoobQaryAnalyticPackages_actualBorellMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (H : TailAwareDoobQaryAnalyticPackagesAvailable q (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q
        (longCodeRhoOfAlpha α) epsLocal / 2) :
    0 < longCodeBorellPartitionMargin q
        (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ θ : ℝ,
        0 < θ ∧
          ∀ {N : ℕ},
            G.ListSound N ν →
            ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
              (∃ F : G.FoldedProofFamily q,
                  1 - epsFinal ≤
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                (∀ F : G.FoldedProofFamily q,
                  G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                    ≤
                  1 - longCodeBorellPartitionMargin q
                    (longCodeRhoOfAlpha α) epsLocal / 2) := by
  exact
    G.exists_degree_threshold_gapBounds_of_twoFunctionNoCommon_actualMargin
      (q := q) (α := α) (epsLocal := epsLocal) (ν := ν)
      (epsOut := epsOut) (epsFinal := epsFinal)
      (twoFunctionNoCommonExistence_of_tailAwareDoobQaryAnalyticPackages
        (q := q) (rho := longCodeRhoOfAlpha α) H)
      hq hα hepsLocal_pos hepsLocal_lt_gap hOuterComplete
      hepsOut hCompleteBudget hν_nonneg hν

end

end

end UniqueGames.ConstantRegime
