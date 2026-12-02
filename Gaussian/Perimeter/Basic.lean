import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Gaussian.Measure.Basic

/-!
# Gaussian divergence and Gaussian perimeter

This file sets up the functional definition of Gaussian perimeter used in the robust Borell
formalization (Mossel–Neeman, *Robust optimality of Gaussian noise stability*): the Euclidean and
Gaussian divergences `euclideanDiv` and `gaussianDiv`, the admissible test fields
`GaussianTestField`, the boundary functional `gaussianBoundaryFunctional`, and the perimeter
`gaussianPerimeter` as a supremum of that functional over test fields. It proves only basic
algebraic lemmas; the Gauss–Green and coarea statements are in the other modules under
`Gaussian.Perimeter`.
-/

namespace Gaussian

open scoped BigOperators
open Filter Topology
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The standard Gaussian probability measure on `Fin n → ℝ`. -/
local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-!
## Gaussian divergence

For a (sufficiently regular) vector field `F : ℝⁿ → ℝⁿ`, the Gaussian divergence is

`div_γ F(x) = div F(x) - ⟪x, F(x)⟫`.

This is the divergence adjoint to the Gaussian measure and is the correct object for a Gaussian
Gauss–Green formula.
-/

/-- Euclidean divergence of a vector field `F : (Fin n → ℝ) → (Fin n → ℝ)` at a point.

We define it as the sum of directional derivatives along the standard basis vectors `e_i`,
avoiding any topology on the space of (non-continuous) linear maps.
-/
def euclideanDiv (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ((fderiv ℝ F x) (Pi.single i 1)) i

/-- Gaussian divergence `div_γ F(x) = div F(x) - ⟪x, F(x)⟫`. -/
def gaussianDiv (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  euclideanDiv (n := n) F x - ∑ i : Fin n, x i * (F x) i

lemma euclideanDiv_zero (x : Fin n → ℝ) : euclideanDiv (n := n) (fun _ : Fin n → ℝ => (0 : Fin n → ℝ)) x = 0 := by
  simp [euclideanDiv]

lemma gaussianDiv_zero (x : Fin n → ℝ) :
    gaussianDiv (n := n) (fun _ : Fin n → ℝ => (0 : Fin n → ℝ)) x = 0 := by
  simp [gaussianDiv, euclideanDiv_zero]

lemma continuous_euclideanDiv {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContDiff ℝ 1 F) :
    Continuous fun x : Fin n → ℝ => euclideanDiv (n := n) F x := by
  have hderiv : Continuous fun x => fderiv ℝ F x :=
    hF.continuous_fderiv (by decide)
  unfold euclideanDiv
  apply continuous_finsetSum
  intro i _
  have heval : Continuous fun x => (fderiv ℝ F x) (Pi.single i 1) :=
    hderiv.clm_apply continuous_const
  exact (continuous_apply i).comp heval

lemma continuous_gaussianDiv {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContDiff ℝ 1 F) :
    Continuous fun x : Fin n → ℝ => gaussianDiv (n := n) F x := by
  have hdiv : Continuous fun x : Fin n → ℝ => euclideanDiv (n := n) F x :=
    continuous_euclideanDiv (n := n) hF
  have hsum :
      Continuous fun x : Fin n → ℝ => ∑ i : Fin n, x i * (F x) i := by
    refine continuous_finsetSum Finset.univ (fun i _ => ?_)
    have hx : Continuous fun x : Fin n → ℝ => x i := (continuous_apply i)
    have hFx : Continuous fun x : Fin n → ℝ => (F x) i :=
      (continuous_apply i).comp hF.continuous
    exact hx.mul hFx
  exact hdiv.sub hsum

lemma gaussianDiv_eq_zero_of_eventuallyEq_zero
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} (h : F =ᶠ[𝓝 x] 0) :
    gaussianDiv (n := n) F x = 0 := by
  -- `fderiv F x = 0` since `F` is locally constant `0`.
  have hderiv : fderiv ℝ F x = 0 := by
    have hiff :=
      (Filter.EventuallyEq.hasFDerivAt_iff (𝕜 := ℝ) (f₀ := F) (f₁ := 0) (x := x) h (f' := 0))
    have hconst :
        HasFDerivAt (𝕜 := ℝ) (fun _ : Fin n → ℝ => (0 : Fin n → ℝ))
          (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x := by
      simpa using (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := (0 : Fin n → ℝ)))
    have hF : HasFDerivAt (𝕜 := ℝ) F (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x := (hiff.2 hconst)
    simpa using hF.fderiv
  -- Also `F x = 0`.
  have hx : F x = 0 := h.eq_of_nhds
  simp [gaussianDiv, euclideanDiv, hderiv, hx]

lemma hasCompactSupport_gaussianDiv
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : HasCompactSupport F) :
    HasCompactSupport fun x : Fin n → ℝ => gaussianDiv (n := n) F x := by
  -- It suffices to show `tsupport (gaussianDiv F) ⊆ tsupport F`.
  have hsupport :
      Function.support (fun x : Fin n → ℝ => gaussianDiv (n := n) F x) ⊆ tsupport F := by
    intro x hx
    by_contra hxF
    have hEv : F =ᶠ[𝓝 x] 0 := (notMem_tsupport_iff_eventuallyEq).1 hxF
    have hzero : gaussianDiv (n := n) F x = 0 := gaussianDiv_eq_zero_of_eventuallyEq_zero (n := n) hEv
    exact hx (by simp [hzero])
  have htsupport :
      tsupport (fun x : Fin n → ℝ => gaussianDiv (n := n) F x) ⊆ tsupport F := by
    simpa [tsupport] using closure_mono hsupport
  -- Now compactness follows since `tsupport F` is compact and closed.
  exact
    IsCompact.of_isClosed_subset hF
      (isClosed_tsupport (f := fun x : Fin n → ℝ => gaussianDiv (n := n) F x)) htsupport

lemma integrable_gaussianDiv_of_contDiff_hasCompactSupport
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hFdiff : ContDiff ℝ 1 F) (hF : HasCompactSupport F) :
    MeasureTheory.Integrable (fun x : Fin n → ℝ => gaussianDiv (n := n) F x) γn := by
  have hcont : Continuous fun x : Fin n → ℝ => gaussianDiv (n := n) F x :=
    continuous_gaussianDiv (n := n) hFdiff
  have hcomp : HasCompactSupport fun x : Fin n → ℝ => gaussianDiv (n := n) F x :=
    hasCompactSupport_gaussianDiv (n := n) hF
  exact hcont.integrable_of_hasCompactSupport hcomp

lemma euclideanDiv_neg (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    euclideanDiv (n := n) (-F) x = -euclideanDiv (n := n) F x := by
  simp [euclideanDiv, fderiv_neg]

lemma euclideanDiv_add (F G : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (n := n) (F + G) x = euclideanDiv (n := n) F x + euclideanDiv (n := n) G x := by
  simp [euclideanDiv, fderiv_add hF hG, Finset.sum_add_distrib]

lemma euclideanDiv_smul (c : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hF : DifferentiableAt ℝ F x) :
    euclideanDiv (n := n) (c • F) x = c * euclideanDiv (n := n) F x := by
  simp [euclideanDiv, fderiv_const_smul hF, Finset.mul_sum]

lemma gaussianDiv_neg (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    gaussianDiv (n := n) (-F) x = -gaussianDiv (n := n) F x := by
  simp [gaussianDiv, euclideanDiv_neg, sub_eq_add_neg, add_comm, mul_comm]

lemma gaussianDiv_add (F G : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    gaussianDiv (n := n) (F + G) x = gaussianDiv (n := n) F x + gaussianDiv (n := n) G x := by
  simp [gaussianDiv, euclideanDiv_add (n := n) (F := F) (G := G) (x := x) hF hG,
    sub_eq_add_neg, add_assoc, add_left_comm, add_comm, Finset.sum_add_distrib, mul_add]

lemma gaussianDiv_smul (c : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hF : DifferentiableAt ℝ F x) :
    gaussianDiv (n := n) (c • F) x = c * gaussianDiv (n := n) F x := by
  simp [gaussianDiv, euclideanDiv_smul (n := n) (c := c) (F := F) (x := x) hF,
    sub_eq_add_neg, Finset.mul_sum, mul_add,
    mul_left_comm, mul_comm]

/-!
## Admissible test fields

We model Gaussian perimeter as a supremum over a class of bounded, regular vector fields: `C¹`,
compactly supported, with pointwise Euclidean norm at most one.
-/

/-- Explicit Euclidean (ℓ2) norm on `Fin n → ℝ`, written in a way that does not depend on the
ambient `Norm` instance (which on `Fin n → ℝ` is the sup norm). -/
def l2Norm (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (v i) ^ 2)

lemma l2Norm_nonneg (v : Fin n → ℝ) : 0 ≤ l2Norm (n := n) v := by
  simp [l2Norm]

lemma continuous_l2Norm : Continuous (fun v : Fin n → ℝ => l2Norm (n := n) v) := by
  -- `l2Norm` is `sqrt` of a polynomial function.
  have hpoly : Continuous fun v : Fin n → ℝ => (∑ i : Fin n, (v i) ^ 2) := by
    simpa using continuous_finsetSum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => (continuous_apply i).pow 2)
  exact Real.continuous_sqrt.comp hpoly

lemma measurable_l2Norm : Measurable (fun v : Fin n → ℝ => l2Norm (n := n) v) :=
  continuous_l2Norm (n := n) |>.measurable

lemma l2Norm_neg (v : Fin n → ℝ) : l2Norm (n := n) (-v) = l2Norm (n := n) v := by
  -- `(-v i)^2 = (v i)^2`.
  simp [l2Norm, pow_two, mul_comm]

lemma l2Norm_smul (c : ℝ) (v : Fin n → ℝ) :
    l2Norm (n := n) (c • v) = |c| * l2Norm (n := n) v := by
  classical
  -- Expand definitions and compute the sum of squares.
  unfold l2Norm
  have hsum :
      (∑ i : Fin n, (c * v i) ^ 2) = (c ^ 2) * (∑ i : Fin n, (v i) ^ 2) := by
    -- `(c*v i)^2 = c^2 * (v i)^2`, then factor out `c^2`.
    simp [pow_two, mul_left_comm, mul_comm, Finset.mul_sum]
  -- Take square roots.
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hS0 : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := by
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    Real.sqrt (∑ i : Fin n, ((c • v) i) ^ 2)
        = Real.sqrt (∑ i : Fin n, (c * v i) ^ 2) := by simp [Pi.smul_apply]
    _ = Real.sqrt ((c ^ 2) * (∑ i : Fin n, (v i) ^ 2)) := by simp [hsum]
    _ = Real.sqrt (c ^ 2) * Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
          simp [Real.sqrt_mul, hc0]
    _ = |c| * Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
          simp [Real.sqrt_sq_eq_abs]
    _ = |c| * l2Norm (n := n) v := by simp [l2Norm]

lemma abs_coord_le_l2Norm (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ l2Norm (n := n) v := by
  -- `v i ^ 2 ≤ ∑ j, v j ^ 2`, then take square roots.
  have hsq : (v i) ^ 2 ≤ ∑ j : Fin n, (v j) ^ 2 := by
    simpa using (Finset.single_le_sum (fun _ _ => sq_nonneg _) (by simp))
  -- `Real.abs_le_sqrt` expects a nonnegative RHS.
  have : |v i| ≤ Real.sqrt (∑ j : Fin n, (v j) ^ 2) := by
    simpa using (Real.abs_le_sqrt hsq)
  simpa [l2Norm] using this

lemma l2Norm_le_sqrt_card_mul_norm (v : Fin n → ℝ) :
    l2Norm (n := n) v ≤ Real.sqrt n * ‖v‖ := by
  classical
  -- Bound the sum of squares by `n * ‖v‖^2` using `|v i| ≤ ‖v‖` (sup norm).
  have hsq (i : Fin n) : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
    have habs : |v i| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (f := v) i)
    -- square both sides
    have habs0 : 0 ≤ |v i| := abs_nonneg (v i)
    have hnorm0 : 0 ≤ ‖v‖ := norm_nonneg v
    have : |v i| * |v i| ≤ ‖v‖ * ‖v‖ :=
      mul_le_mul habs habs habs0 hnorm0
    -- rewrite `|v i| * |v i| = (v i)^2` and `‖v‖ * ‖v‖ = ‖v‖^2`.
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
  have hsum : (∑ i : Fin n, (v i) ^ 2) ≤ n * (‖v‖ ^ 2) := by
    -- `∑ ≤ card • max`
    have h' :
        (∑ i : Fin n, (v i) ^ 2) ≤ (Fintype.card (Fin n) : ℕ) • (‖v‖ ^ 2) := by
      simpa using
        (Finset.sum_le_card_nsmul (s := (Finset.univ : Finset (Fin n)))
          (f := fun i : Fin n => (v i) ^ 2) (n := (‖v‖ ^ 2)) (by
            intro i hi
            exact hsq i))
    simpa [Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using h'
  -- Take square roots.
  have hnonneg : 0 ≤ ∑ i : Fin n, (v i) ^ 2 := by
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnonneg' : 0 ≤ (n : ℝ) * (‖v‖ ^ 2) := by
    have : 0 ≤ (n : ℝ) := by positivity
    exact mul_nonneg this (sq_nonneg _)
  have := Real.sqrt_le_sqrt hsum
  -- `sqrt (n * ‖v‖^2) = sqrt n * ‖v‖`.
  have hsqrt_mul : Real.sqrt ((n : ℝ) * (‖v‖ ^ 2)) = Real.sqrt n * ‖v‖ := by
    -- `sqrt (a*b^2) = sqrt a * b` for `b ≥ 0`.
    have hnorm : 0 ≤ ‖v‖ := norm_nonneg _
    -- `‖v‖^2 = ‖v‖ * ‖v‖`.
    simp [pow_two, Real.sqrt_mul, hnorm]
  simpa [l2Norm, hsqrt_mul] using this

lemma l2Norm_le_sqrt_card_of_abs_le_one {v : Fin n → ℝ} (hv : ∀ i : Fin n, |v i| ≤ (1 : ℝ)) :
    l2Norm (n := n) v ≤ Real.sqrt n := by
  -- `l2Norm v ≤ sqrt n * ‖v‖` and `‖v‖ ≤ 1`.
  have hnorm : ‖v‖ ≤ (1 : ℝ) := by
    -- Work in `NNReal` using the definitional formula for the `Pi` norm.
    have hsup : (Finset.univ.sup fun i : Fin n => ‖v i‖₊) ≤ (1 : NNReal) := by
      refine Finset.sup_le_iff.2 ?_
      intro i hi
      have : ‖v i‖ ≤ (1 : ℝ) := by
        simpa [Real.norm_eq_abs] using hv i
      exact_mod_cast this
    have : (‖v‖ : ℝ) ≤ (1 : ℝ) := by
      -- `Pi.norm_def` identifies `‖v‖` with the supremum of coordinate `NNReal` norms.
      simpa [Pi.norm_def] using (show ((Finset.univ.sup fun i : Fin n => ‖v i‖₊ : NNReal) : ℝ) ≤ 1 from
        by exact_mod_cast hsup)
    simpa using this
  calc
    l2Norm (n := n) v ≤ Real.sqrt n * ‖v‖ := l2Norm_le_sqrt_card_mul_norm (n := n) v
    _ ≤ Real.sqrt n * 1 := by gcongr
    _ = Real.sqrt n := by simp

/-- An admissible test vector field for Gaussian perimeter: a `C¹`, compactly supported field
`ℝⁿ → ℝⁿ` whose pointwise Euclidean norm is at most one. -/
structure GaussianTestField (n : ℕ) where
  /-- The vector field. -/
  field : (Fin n → ℝ) → (Fin n → ℝ)
  /-- The field is `C¹`. -/
  contDiff : ContDiff ℝ 1 field
  /-- Compact support (so all Gaussian integrals are trivially finite). -/
  hasCompactSupport : HasCompactSupport field
  /-- Pointwise bound in the explicit ℓ2 norm: `sqrt (∑ i, (F(x) i)^2) ≤ 1`. -/
  l2Norm_le_one : ∀ x, l2Norm (n := n) (field x) ≤ 1

namespace GaussianTestField

instance : CoeFun (GaussianTestField n) (fun _ => (Fin n → ℝ) → (Fin n → ℝ)) :=
  ⟨GaussianTestField.field⟩

/-- The negation `-F` of an admissible test field, again admissible. -/
def neg (F : GaussianTestField n) : GaussianTestField n where
  field := -F.field
  contDiff := F.contDiff.neg
  hasCompactSupport := F.hasCompactSupport.neg
  l2Norm_le_one := by
    intro x
    -- `l2Norm (-v) = l2Norm v`.
    have : l2Norm (n := n) (-(F.field x)) = l2Norm (n := n) (F.field x) := by
      simp [l2Norm, pow_two, mul_comm]
    simpa [this] using (F.l2Norm_le_one x)

@[simp] lemma neg_apply (F : GaussianTestField n) (x : Fin n → ℝ) : (neg F).field x = -(F.field x) := rfl

lemma gaussianDiv_apply (F : GaussianTestField n) (x : Fin n → ℝ) :
    gaussianDiv (n := n) (F.field) x = gaussianDiv (n := n) (F : (Fin n → ℝ) → (Fin n → ℝ)) x := by
  rfl

end GaussianTestField

/-!
## Gaussian perimeter (functional definition)

We define the (Gaussian) perimeter of a measurable set `A` as the supremum of

`∫ 1_A(x) * div_γ F(x) dγ(x)`

over admissible test fields `F` bounded by 1. This is the standard functional definition of
perimeter adapted to the Gaussian reference measure.
-/

/-- The boundary functional `∫ 1_A * div_γ F dγ`. -/
def gaussianBoundaryFunctional (A : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → (Fin n → ℝ)) : ℝ :=
  ∫ x, (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) * gaussianDiv (n := n) F x ∂γn

-- The boundary-functional lemmas carry measurability or integrability hypotheses
-- explicitly. The lemma below obtains integrability from continuity and compact support
-- of the divergence; it does not derive these properties from regularity of F.

lemma integrable_gaussianDiv_of_hasCompactSupport
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : Continuous fun x : Fin n → ℝ => gaussianDiv (n := n) F x)
    (hFcomp : HasCompactSupport fun x : Fin n → ℝ => gaussianDiv (n := n) F x) :
    MeasureTheory.Integrable (fun x : Fin n → ℝ => gaussianDiv (n := n) F x) γn := by
  exact (hF.integrable_of_hasCompactSupport hFcomp)

lemma gaussianBoundaryFunctional_empty (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    gaussianBoundaryFunctional (n := n) (A := (∅ : Set (Fin n → ℝ))) F = 0 := by
  simp [gaussianBoundaryFunctional]

lemma gaussianBoundaryFunctional_add_of_measurable
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (F G : (Fin n → ℝ) → (Fin n → ℝ))
    (hFdiff : ContDiff ℝ 1 F) (hGdiff : ContDiff ℝ 1 G)
    (hFcomp : HasCompactSupport F) (hGcomp : HasCompactSupport G) :
    gaussianBoundaryFunctional (n := n) (A := A) (F + G) =
      gaussianBoundaryFunctional (n := n) (A := A) F + gaussianBoundaryFunctional (n := n) (A := A) G := by
  have hF : Integrable (A.indicator fun x : Fin n → ℝ => gaussianDiv (n := n) F x) γn :=
    (integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n) (hFdiff := hFdiff) hFcomp).indicator hA
  have hG : Integrable (A.indicator fun x : Fin n → ℝ => gaussianDiv (n := n) G x) γn :=
    (integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n) (hFdiff := hGdiff) hGcomp).indicator hA
  have hFG : Integrable (A.indicator fun x : Fin n → ℝ => gaussianDiv (n := n) (F + G) x) γn := by
    have hdiff : ContDiff ℝ 1 (F + G) := hFdiff.add hGdiff
    have hcomp : HasCompactSupport (F + G) := hFcomp.add hGcomp
    exact
      (integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n) (hFdiff := hdiff) hcomp).indicator hA
  -- Pointwise: `div (F+G) = div F + div G`.
  have hpoint :
      A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) (F + G) x) =
        fun x : Fin n → ℝ =>
          A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) F x) x +
            A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) G x) x := by
    funext x
    have hFx : DifferentiableAt ℝ F x := (hFdiff.differentiable (by simp)).differentiableAt
    have hGx : DifferentiableAt ℝ G x := (hGdiff.differentiable (by simp)).differentiableAt
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem, hx,
        gaussianDiv_add (n := n) (F := F) (G := G) (x := x) hFx hGx]
    · simp [Set.indicator_of_notMem, hx]
  -- rewrite the product form into an indicator form, then integrate.
  have hrewrite (H : (Fin n → ℝ) → (Fin n → ℝ)) :
      (fun x : Fin n → ℝ =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) * gaussianDiv (n := n) H x) =
        A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) H x) := by
    funext x
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem, hx]
    · simp [Set.indicator_of_notMem, hx]
  simp [gaussianBoundaryFunctional, hrewrite, hpoint, integral_add hF hG]

lemma gaussianBoundaryFunctional_smul_of_measurable
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (c : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hFdiff : ContDiff ℝ 1 F) (hFcomp : HasCompactSupport F) :
    gaussianBoundaryFunctional (n := n) (A := A) (c • F) =
      c * gaussianBoundaryFunctional (n := n) (A := A) F := by
  have hF : Integrable (A.indicator fun x : Fin n → ℝ => gaussianDiv (n := n) F x) γn :=
    (integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n) (hFdiff := hFdiff) hFcomp).indicator hA
  have hCF : Integrable (A.indicator fun x : Fin n → ℝ => gaussianDiv (n := n) (c • F) x) γn := by
    have hdiff : ContDiff ℝ 1 (c • F) := contDiff_const.smul hFdiff
    have hcomp : HasCompactSupport (c • F) := hFcomp.comp_left (g := fun y : Fin n → ℝ => c • y) (by simp)
    exact
      (integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n) (hFdiff := hdiff) hcomp).indicator hA
  have hpoint :
      A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) (c • F) x) =
        fun x : Fin n → ℝ =>
          c * (A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) F x) x) := by
    funext x
    have hFx : DifferentiableAt ℝ F x := (hFdiff.differentiable (by simp)).differentiableAt
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem, hx,
        gaussianDiv_smul (n := n) (c := c) (F := F) (x := x) hFx]
    · simp [Set.indicator_of_notMem, hx]
  have hrewrite (H : (Fin n → ℝ) → (Fin n → ℝ)) :
      (fun x : Fin n → ℝ =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) * gaussianDiv (n := n) H x) =
        A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) H x) := by
    funext x
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem, hx]
    · simp [Set.indicator_of_notMem, hx]
  have hmul :
      ∫ x : Fin n → ℝ, c * A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) F x) x ∂γn =
        c * ∫ x : Fin n → ℝ, A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) F x) x ∂γn := by
    simpa using (MeasureTheory.integral_const_mul
      (r := c) (f := fun x : Fin n → ℝ => A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) F x) x)
      (μ := γn))
  simp [gaussianBoundaryFunctional, hrewrite, hpoint, hmul]

lemma gaussianBoundaryFunctional_neg_of_measurable
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hFdiff : ContDiff ℝ 1 F) (hFcomp : HasCompactSupport F) :
    gaussianBoundaryFunctional (n := n) (A := A) (-F) =
      -gaussianBoundaryFunctional (n := n) (A := A) F := by
  have hF :
      Integrable (A.indicator fun x : Fin n → ℝ => gaussianDiv (n := n) F x) γn :=
    (integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n) (hFdiff := hFdiff) hFcomp).indicator hA
  have hFneg :
      Integrable (A.indicator fun x : Fin n → ℝ => gaussianDiv (n := n) (-F) x) γn := by
    have hdiff : ContDiff ℝ 1 (-F) := hFdiff.neg
    have hcomp : HasCompactSupport (-F) := hFcomp.neg
    exact
      (integrable_gaussianDiv_of_contDiff_hasCompactSupport (n := n) (hFdiff := hdiff) hcomp).indicator hA
  have hpoint :
      A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) (-F) x) =
        fun x : Fin n → ℝ => -A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) F x) x := by
    funext x
    have hFx : DifferentiableAt ℝ F x := (hFdiff.differentiable (by simp)).differentiableAt
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem, hx, gaussianDiv_neg (n := n) (F := F) (x := x)]
    · simp [Set.indicator_of_notMem, hx]
  have hrewrite (H : (Fin n → ℝ) → (Fin n → ℝ)) :
      (fun x : Fin n → ℝ =>
          (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) * gaussianDiv (n := n) H x) =
        A.indicator (fun x : Fin n → ℝ => gaussianDiv (n := n) H x) := by
    funext x
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem, hx]
    · simp [Set.indicator_of_notMem, hx]
  simp [gaussianBoundaryFunctional, hrewrite, hpoint, MeasureTheory.integral_neg]

lemma gaussianBoundaryFunctional_sub_of_measurable
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (F G : (Fin n → ℝ) → (Fin n → ℝ))
    (hFdiff : ContDiff ℝ 1 F) (hGdiff : ContDiff ℝ 1 G)
    (hFcomp : HasCompactSupport F) (hGcomp : HasCompactSupport G) :
    gaussianBoundaryFunctional (n := n) (A := A) (F - G) =
      gaussianBoundaryFunctional (n := n) (A := A) F - gaussianBoundaryFunctional (n := n) (A := A) G := by
  simp [sub_eq_add_neg,
    gaussianBoundaryFunctional_add_of_measurable (n := n) (A := A) hA (F := F) (G := -G)
      (hFdiff := hFdiff) (hGdiff := hGdiff.neg) (hFcomp := hFcomp) (hGcomp := hGcomp.neg),
    gaussianBoundaryFunctional_neg_of_measurable (n := n) (A := A) hA (F := G)
      (hFdiff := hGdiff) (hFcomp := hGcomp)]

/-- The Gaussian perimeter of a set: the supremum, in `ENNReal`, of
`ENNReal.ofReal (gaussianBoundaryFunctional A F)` over admissible test fields `F` (and `0`). -/
def gaussianPerimeter (A : Set (Fin n → ℝ)) : ENNReal :=
  sSup
    ({I : ENNReal |
        ∃ F : GaussianTestField n,
          I = ENNReal.ofReal
            (gaussianBoundaryFunctional (n := n) (A := A)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ))))} ∪ {0})

/-- A set has finite Gaussian perimeter if `gaussianPerimeter A ≠ ⊤`. -/
def HasFiniteGaussianPerimeter (A : Set (Fin n → ℝ)) : Prop :=
  gaussianPerimeter (n := n) A ≠ ⊤

lemma gaussianPerimeter_empty : gaussianPerimeter (n := n) (∅ : Set (Fin n → ℝ)) = 0 := by
  unfold gaussianPerimeter
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    intro I hI
    rcases hI with hI | hI
    · rcases hI with ⟨F, rfl⟩
      simp [gaussianBoundaryFunctional_empty]
    · rcases Set.mem_singleton_iff.mp hI with rfl
      simp
  · exact le_sSup (Or.inr rfl)

lemma zero_le_gaussianPerimeter (A : Set (Fin n → ℝ)) : (0 : ENNReal) ≤ gaussianPerimeter (n := n) A := by
  exact bot_le

lemma ofReal_gaussianBoundaryFunctional_le_gaussianPerimeter
    (A : Set (Fin n → ℝ)) (F : GaussianTestField n) :
    ENNReal.ofReal
        (gaussianBoundaryFunctional (n := n) (A := A)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))) ≤
      gaussianPerimeter (n := n) A := by
  classical
  -- This is immediate from the definition as a supremum over admissible test fields.
  unfold gaussianPerimeter
  refine le_csSup ?_ ?_
  · refine ⟨⊤, ?_⟩
    intro I hI
    exact le_top
  · -- exhibit membership in the defining set
    exact Or.inl ⟨F, rfl⟩

lemma gaussianBoundaryFunctional_le_gaussianPerimeter_toReal
    (A : Set (Fin n → ℝ)) (F : GaussianTestField n)
    (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    gaussianBoundaryFunctional (n := n) (A := A)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) ≤
      (gaussianPerimeter (n := n) A).toReal := by
  have h :=
    ofReal_gaussianBoundaryFunctional_le_gaussianPerimeter (n := n) (A := A) F
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h

end

end Gaussian
