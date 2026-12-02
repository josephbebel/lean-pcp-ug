import Gaussian.Measure.Range01.Affine
import Gaussian.Isoperimetry.Bobkov.Unconditional
import Gaussian.Isoperimetry.Euclidean.EGradIterates
import Gaussian.Isoperimetry.Euclidean.FourthDerivBound
import Gaussian.Isoperimetry.BasicLemmas
import Gaussian.Isoperimetry.Mollify
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Support
open Finset

/-!
# Approximation tools for Bobkov's inequality for Lipschitz functions

Cutoffs, mollification and convergence estimates used to pass from Bobkov's inequality for
smooth functions (`bobkov_functional_inequality_smooth_unconditional`) to Lipschitz functions
with values in `[0,1]`: the Lipschitz cutoffs `cutoffLip`, the contraction of Lipschitz constants
by the Ornstein–Uhlenbeck semigroup, the hypothesis bundle `BobkovHardAnalysisData` for smooth
functions that are constant outside a compact set, and a.e. convergence of the gradients of
mollified cutoffs. The approximation preserves the `[0,1]` range. The Lipschitz theorem
`bobkov_functional_inequality_lipschitz_unconditional` is in
`Gaussian.Isoperimetry.LipschitzEndpoint`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics
open scoped Convolution

open Classical

variable {n : ℕ}

local notation "E" => GaussianSpaceEuc n

/-! ## Basic helpers -/

/-- The `i`-th standard basis vector of `GaussianSpaceEuc n`. -/
noncomputable def basisVec (i : Fin n) : E :=
  WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ))

lemma basisVec_ofLp (i j : Fin n) :
    (basisVec (n := n) i).ofLp j = Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ) j := by
  simp only [basisVec, Pi.single_apply]

set_option backward.isDefEq.respectTransparency false
lemma norm_basisVec (i : Fin n) : ‖basisVec (n := n) i‖ = 1 := by
  -- `basisVec i` is the standard basis vector in `ℝⁿ` with L2 norm 1.
  rw [PiLp.norm_eq_of_L2]
  simp only [basisVec, PiLp.toLp_single, PiLp.single_apply, norm_eq_abs, sq_abs,
    ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sqrt_one]

lemma exists_bound_norm_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    {g : E → F} (hg : HasCompactSupport g) (hg_cont : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := by
  classical
  have hcomp : IsCompact (Set.range g) := hg.isCompact_range hg_cont
  have hbounded : Bornology.IsBounded (Set.range g) := hcomp.isBounded
  rcases hbounded.subset_closedBall (0 : F) with ⟨R, hR⟩
  refine ⟨R, ?_, ?_⟩
  · -- `R` must be nonnegative since the closed ball contains a point.
    have hx0 : g 0 ∈ Metric.closedBall (0 : F) R := hR ⟨0, rfl⟩
    have hx0' : ‖g 0‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx0
    exact le_trans (norm_nonneg _) hx0'
  · intro x
    have hx' : g x ∈ Metric.closedBall (0 : F) R := hR ⟨x, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx'

lemma iteratedFDeriv_succ_sub_const (g : E → ℝ) (c : ℝ) (n : ℕ) :
    iteratedFDeriv ℝ (n + 1) (fun x => g x - c) = iteratedFDeriv ℝ (n + 1) g := by
  funext x
  simp only [iteratedFDeriv_succ_eq_comp_right, Nat.succ_eq_add_one, fderiv_sub_const,
    Function.comp_apply]

lemma lineDeriv_congr_of_eqOn_ball {f g : E → ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hfg : Set.EqOn f g (Metric.ball x r)) (v : E) :
    lineDeriv ℝ f x v = lineDeriv ℝ g x v := by
  classical
  set s : Set E := Metric.ball x r
  have hx : x ∈ s := by
    have : dist x x < r := by simpa using hr
    simpa [s, Metric.mem_ball] using this
  have hxfg : f x = g x := hfg (by simpa [s] using hx)
  have hwithin :
      lineDerivWithin ℝ f s x v = lineDerivWithin ℝ g s x v :=
    lineDerivWithin_congr (f₁ := f) (f := g) (s := s) (x := x) (v := v) hfg hxfg
  have hsopen : IsOpen s := by simp only [Metric.isOpen_ball, s]
  have hf_within : lineDerivWithin ℝ f s x v = lineDeriv ℝ f x v :=
    lineDerivWithin_of_isOpen (x := x) (v := v) hsopen hx
  have hg_within : lineDerivWithin ℝ g s x v = lineDeriv ℝ g x v :=
    lineDerivWithin_of_isOpen (x := x) (v := v) hsopen hx
  simpa [hf_within, hg_within] using hwithin

lemma fderiv_basisVec_eq_eGrad {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (i : Fin n) :
    fderiv ℝ f x (basisVec (n := n) i) = eGrad f x i := by
  -- Expand `Df` in the coordinate basis and evaluate at the basis vector.
  have hsum := fderiv_eq_sum_eGrad (n := n) f x hf (basisVec (n := n) i)
  simpa [basisVec, Pi.single_apply] using hsum

lemma abs_le_eGradNorm {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n)
    (i : Fin n) :
    |eGrad f x i| ≤ eGradNorm f x := by
  -- `|a_i| ≤ √(∑ a_j²)` for finite vectors.
  have hsq :
      (eGrad f x i) ^ 2 ≤ ∑ j : Fin n, (eGrad f x j) ^ 2 := by
    simpa using
      (Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin n => (eGrad f x j) ^ 2)
        (by intro j _; exact sq_nonneg _) (Finset.mem_univ i))
  have hsqrt := Real.sqrt_le_sqrt hsq
  simpa [eGradNorm, Real.sqrt_sq_eq_abs] using hsqrt

lemma HasBoundedEGrad.of_lipschitzWith_contDiff {n : ℕ} {f : GaussianSpaceEuc n → ℝ} {L : NNReal}
    (hf_lip : LipschitzWith L f) (hf_diff : ContDiff ℝ 1 f) :
    HasBoundedEGrad (n := n) f := by
  classical
  refine ⟨(L : ℝ), (by positivity : 0 ≤ (L : ℝ)), ?_⟩
  intro i x
  have hdiff : DifferentiableAt ℝ f x :=
    (hf_diff.differentiable (by simp)).differentiableAt
  have h_op : ‖fderiv ℝ f x‖ ≤ (L : ℝ) := by
    simpa using (norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hf_lip)
  have h_gradNorm : eGradNorm f x ≤ (L : ℝ) := by
    -- `eGradNorm = ‖fderiv‖` in Euclidean space.
    simpa [eGradNorm_eq_norm_fderiv' (n := n) f x hdiff] using h_op
  have h_comp : |eGrad f x i| ≤ eGradNorm f x := abs_le_eGradNorm (n := n) f x i
  exact le_trans h_comp h_gradNorm

/-! ## Explicit Lipschitz cutoffs -/

/-- A 1-Lipschitz cutoff `x ↦ max 0 (min 1 (R + 1 - ‖x‖))`: equal to `1` on the closed ball of
radius `R` and to `0` outside the open ball of radius `R + 1`. -/
noncomputable def cutoffLip (R : ℝ) : E → ℝ :=
  fun x => max 0 (min 1 (R + 1 - ‖x‖))

lemma cutoffLip_range (R : ℝ) (x : E) : 0 ≤ cutoffLip (n := n) R x ∧ cutoffLip (n := n) R x ≤ 1 := by
  constructor
  · simp only [cutoffLip, le_sup_left]
  · have : min 1 (R + 1 - ‖x‖) ≤ (1 : ℝ) := min_le_left _ _
    have : max 0 (min 1 (R + 1 - ‖x‖)) ≤ (1 : ℝ) := max_le (by norm_num) this
    simp only [cutoffLip, sup_le_iff, zero_le_one, inf_le_left, and_self]

lemma lipschitzWith_cutoffLip (R : ℝ) : LipschitzWith 1 (cutoffLip (n := n) R) := by
  classical
  -- `x ↦ ‖x‖` is 1-Lipschitz; `r ↦ R+1-r` is 1-Lipschitz; `min`/`max` preserve 1-Lipschitz.
  have hnorm : LipschitzWith 1 (norm : E → ℝ) := by
    simpa using (lipschitzWith_one_norm : LipschitzWith 1 (norm : E → ℝ))
  have hsub : LipschitzWith 1 fun r : ℝ => R + 1 - r := by
    refine LipschitzWith.mk_one (fun r s => ?_)
    simp only [sub_eq_add_neg, add_comm, add_left_comm, dist_add_left, dist_add_right, dist_neg_neg,
      dist_eq, le_refl]
  have h_aff : LipschitzWith 1 fun x : E => R + 1 - ‖x‖ := by
    simpa [Function.comp_def, one_mul] using hsub.comp hnorm
  have hmin : LipschitzWith 1 fun x : E => min (1 : ℝ) (R + 1 - ‖x‖) :=
    h_aff.const_min 1
  change LipschitzWith 1 (fun x : E => max 0 (min 1 (R + 1 - ‖x‖)))
  exact hmin.const_max 0

lemma cutoffLip_eq_one_of_norm_le {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) :
    cutoffLip (n := n) R x = 1 := by
  have hge : (1 : ℝ) ≤ R + 1 - ‖x‖ := by linarith
  simp only [cutoffLip, min_eq_left hge, zero_le_one, sup_of_le_right]

lemma cutoffLip_eq_zero_of_le_norm {R : ℝ} {x : E} (hx : R + 1 ≤ ‖x‖) :
    cutoffLip (n := n) R x = 0 := by
  have hle : R + 1 - ‖x‖ ≤ 0 := by linarith
  have hle' : R + 1 - ‖x‖ ≤ (1 : ℝ) := le_trans hle (by norm_num)
  simp only [cutoffLip, min_eq_right hle', max_eq_left hle]

lemma hasCompactSupport_cutoffLip (R : ℝ) : HasCompactSupport (cutoffLip (n := n) R) := by
  classical
  -- `cutoffLip R` vanishes outside the closed ball `closedBall 0 (R+1)`.
  refine HasCompactSupport.intro' (K := Metric.closedBall (0 : E) (R + 1)) ?_ ?_ ?_
  · simpa using (isCompact_closedBall (0 : E) (R + 1))
  · simpa using (Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0 : E) (R + 1)))
  · intro x hx
    have hx' : R + 1 ≤ ‖x‖ := by
      have : ¬‖x‖ ≤ R + 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hx
      exact le_of_not_ge this
    simpa using cutoffLip_eq_zero_of_le_norm (n := n) (R := R) (x := x) hx'

/-! ## Ornstein–Uhlenbeck semigroup: Lipschitz contraction -/

/-- The Ornstein–Uhlenbeck semigroup multiplies Lipschitz constants by at most `exp(-t)`: if
`f` is bounded and `L`-Lipschitz, then `P_t f` is `exp(-t) * L`-Lipschitz.

The metric is the Euclidean one, since `GaussianSpaceEuc n = EuclideanSpace ℝ (Fin n)`.
-/
lemma lipschitzWith_ornsteinUhlenbeckEuc_of_lipschitzWith {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    {L : NNReal} (hf : LipschitzWith L f) (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) (t : ℝ) :
    LipschitzWith (⟨Real.exp (-t), le_of_lt (Real.exp_pos (-t))⟩ * L) (ornsteinUhlenbeckEuc n t f) := by
  classical
  -- Lipschitz bound under the integral in the Mehler formula
  set ρ : ℝ := Real.exp (-t)
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hρ_nonneg : 0 ≤ ρ := le_of_lt (Real.exp_pos _)
  let ρnn : NNReal := ⟨ρ, hρ_nonneg⟩
  have hρnn : (ρnn : ℝ) = ρ := rfl
  let μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsProbabilityMeasure μn := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  -- Mehler formula for `ornsteinUhlenbeckEuc`
  have hPt (x : GaussianSpaceEuc n) :
      ornsteinUhlenbeckEuc n t f x =
        ∫ z : Fin n → ℝ,
          f (WithLp.toLp 2 (fun i =>
            ρ * (WithLp.ofLp x i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)) ∂μn := by
    simp only [ornsteinUhlenbeckEuc, ornsteinUhlenbeck', gaussianNoiseOp, μn, ρ]

  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  let Fx : (Fin n → ℝ) → ℝ := fun z =>
    f (WithLp.toLp 2 (fun i =>
      ρ * (WithLp.ofLp x i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
  let Fy : (Fin n → ℝ) → ℝ := fun z =>
    f (WithLp.toLp 2 (fun i =>
      ρ * (WithLp.ofLp y i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
  have hFx_meas : Measurable Fx := by
    have hf_meas : Measurable f := hf.continuous.measurable
    have h_aff : Measurable fun z : Fin n → ℝ =>
        (WithLp.toLp 2 (fun i =>
          ρ * (WithLp.ofLp x i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)) := by
      refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp ?_
      refine Measurable.of_eval (fun i => ?_)
      exact (measurable_const.mul measurable_const).add (measurable_const.mul (measurable_pi_apply i))
    exact hf_meas.comp h_aff
  have hFy_meas : Measurable Fy := by
    have hf_meas : Measurable f := hf.continuous.measurable
    have h_aff : Measurable fun z : Fin n → ℝ =>
        (WithLp.toLp 2 (fun i =>
          ρ * (WithLp.ofLp y i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)) := by
      refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp ?_
      refine Measurable.of_eval (fun i => ?_)
      exact (measurable_const.mul measurable_const).add (measurable_const.mul (measurable_pi_apply i))
    exact hf_meas.comp h_aff

  have hFx_int : Integrable Fx μn := by
    rcases hf_bdd with ⟨M, hM⟩
    have hbound : ∀ z, ‖Fx z‖ ≤ M := by
      intro z
      have := hM (WithLp.toLp 2 (fun i =>
        ρ * (WithLp.ofLp x i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
      simpa [Fx, Real.norm_eq_abs] using this
    exact (integrable_const M).mono' hFx_meas.aestronglyMeasurable (ae_of_all _ hbound)

  have hFy_int : Integrable Fy μn := by
    rcases hf_bdd with ⟨M, hM⟩
    have hbound : ∀ z, ‖Fy z‖ ≤ M := by
      intro z
      have := hM (WithLp.toLp 2 (fun i =>
        ρ * (WithLp.ofLp y i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
      simpa [Fy, Real.norm_eq_abs] using this
    exact (integrable_const M).mono' hFy_meas.aestronglyMeasurable (ae_of_all _ hbound)

  have hsub_int : Integrable (fun z => Fx z - Fy z) μn := hFx_int.sub hFy_int

  have habs :
      |ornsteinUhlenbeckEuc n t f x - ornsteinUhlenbeckEuc n t f y| ≤
        (L : ℝ) * ρ * dist x y := by
    have hx : ornsteinUhlenbeckEuc n t f x = ∫ z, Fx z ∂μn := by
      simp only [hPt, Fx]
    have hy : ornsteinUhlenbeckEuc n t f y = ∫ z, Fy z ∂μn := by
      simp only [hPt, Fy]
    -- `|∫ Fx - ∫ Fy| = |∫ (Fx-Fy)| ≤ ∫ |Fx-Fy| ≤ ∫ const`.
    have h1 : |(∫ z, Fx z ∂μn) - (∫ z, Fy z ∂μn)| = |∫ z, (Fx z - Fy z) ∂μn| := by
      simp only [integral_sub hFx_int hFy_int]
    have h2 : |∫ z, (Fx z - Fy z) ∂μn| ≤ ∫ z, |Fx z - Fy z| ∂μn :=
      MeasureTheory.abs_integral_le_integral_abs (μ := μn) (f := fun z => Fx z - Fy z)
    -- Pointwise Lipschitz bound.
    have hpoint : ∀ z, |Fx z - Fy z| ≤ (L : ℝ) * ρ * dist x y := by
      intro z
      -- the two affine arguments are at distance ρ · dist x y
      have hdist :
          dist (WithLp.toLp 2 (fun i =>
                  ρ * (WithLp.ofLp x i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
               (WithLp.toLp 2 (fun i =>
                  ρ * (WithLp.ofLp y i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
            = ρ * dist x y := by
        -- translation cancels
        have hrewx :
            WithLp.toLp 2 (fun i =>
                ρ * (WithLp.ofLp x i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)
              = ρ • x + Real.sqrt (1 - Real.exp (-t) ^ 2) • (WithLp.toLp 2 z) := by
          ext i
          simp only [add_comm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hrewy :
            WithLp.toLp 2 (fun i =>
                ρ * (WithLp.ofLp y i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)
              = ρ • y + Real.sqrt (1 - Real.exp (-t) ^ 2) • (WithLp.toLp 2 z) := by
          ext i
          simp only [add_comm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc
          dist (WithLp.toLp 2 (fun i =>
                  ρ * (WithLp.ofLp x i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
               (WithLp.toLp 2 (fun i =>
                  ρ * (WithLp.ofLp y i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
              = dist (ρ • x) (ρ • y) := by
                  simp only [hrewx, hrewy, dist_add_right]
          _ = ‖ρ‖ * dist x y := by
                simpa using (dist_smul₀ ρ x y)
          _ = ρ * dist x y := by simp only [Real.norm_eq_abs, abs_of_nonneg hρ_nonneg]
      have hL := hf.dist_le_mul
        (WithLp.toLp 2 (fun i =>
          ρ * (WithLp.ofLp x i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
        (WithLp.toLp 2 (fun i =>
          ρ * (WithLp.ofLp y i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
      have : |Fx z - Fy z| ≤ (L : ℝ) * (ρ * dist x y) := by
        have hL' : |Fx z - Fy z| ≤ (L : ℝ) *
            dist (WithLp.toLp 2 (fun i =>
                  ρ * (WithLp.ofLp x i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i))
                (WithLp.toLp 2 (fun i =>
                  ρ * (WithLp.ofLp y i) + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)) := by
          simpa [Fx, Fy, Real.dist_eq, abs_sub_comm] using hL
        simpa [hdist, mul_assoc] using hL'
      nlinarith
    have hmono :
        ∫ z, |Fx z - Fy z| ∂μn ≤ ∫ _z : Fin n → ℝ, (L : ℝ) * ρ * dist x y ∂μn := by
      refine MeasureTheory.integral_mono_of_nonneg (μ := μn)
        (Filter.Eventually.of_forall fun _ => by positivity)
        (integrable_const ((L : ℝ) * ρ * dist x y))
        (Filter.Eventually.of_forall fun z => hpoint z)
    have hconst : (∫ _z : Fin n → ℝ, (L : ℝ) * ρ * dist x y ∂μn) = (L : ℝ) * ρ * dist x y := by
      simp
    have : |∫ z, (Fx z - Fy z) ∂μn| ≤ (L : ℝ) * ρ * dist x y := by
      have hmono' : ∫ z, |Fx z - Fy z| ∂μn ≤ (L : ℝ) * ρ * dist x y := by
        simpa [hconst] using hmono
      exact le_trans h2 hmono'
    simpa [hx, hy, h1] using this

  have : dist (ornsteinUhlenbeckEuc n t f x) (ornsteinUhlenbeckEuc n t f y) ≤
      ((ρnn * L : NNReal) : ℝ) * dist x y := by
    simpa [Real.dist_eq, hρnn, NNReal.coe_mul, mul_assoc, mul_left_comm, mul_comm] using habs
  simpa [ρnn] using this

/-- A constant bound gives a polynomial growth bound of exponent zero. -/
lemma le_const_growth_of_le {a M : ℝ} (r : ℝ) (hM : 0 ≤ M) (ha : a ≤ M) :
    a ≤ (M + 1) * (1 + r ^ (0 : ℝ)) := by
  rw [Real.rpow_zero]
  linarith only [hM, ha]

/-- A `C⁵` function `g` with uniform interior bounds `δ ≤ g ≤ 1 - δ` such that `g - ε` has
compact support satisfies all the hypotheses `BobkovHardAnalysisData g`. -/
noncomputable def bobkov_hard_analysis_data_of_compactSupport {n : ℕ}
    (g : GaussianSpaceEuc n → ℝ) (ε : ℝ)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_uniform_interior : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ x, δ ≤ g x ∧ g x ≤ 1 - δ)
    (hg5 : ContDiff ℝ 5 g)
    (hg_sub_comp : HasCompactSupport (fun x => g x - ε)) :
    BobkovHardAnalysisData g := by
  have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y, ‖g y‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) := by
    refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    intro y
    have hy := hg_range y
    have hy_norm : ‖g y‖ ≤ 1 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hy.1] using hy.2
    simpa [Real.rpow_zero] using le_trans hy_norm
      (by norm_num : (1 : ℝ) ≤ 1 * (1 + ‖y.ofLp‖ ^ (0 : ℝ)))
  have hg_sub_smooth : ContDiff ℝ 5 (fun y => g y - ε) := by
    simpa [sub_eq_add_neg] using hg5.sub contDiff_const
  have hbound (j : ℕ) (hj : j ≤ 4) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ j (fun y => g y - ε) x‖ ≤ M := by
    have hj5 : (j : WithTop ℕ∞) ≤ 5 := by
      exact_mod_cast le_trans hj (by norm_num : (4 : ℕ) ≤ 5)
    have hcont : Continuous (fun x => iteratedFDeriv ℝ j (fun y => g y - ε) x) :=
      hg_sub_smooth.continuous_iteratedFDeriv hj5
    have hcomp : HasCompactSupport (fun x => iteratedFDeriv ℝ j (fun y => g y - ε) x) :=
      hg_sub_comp.iteratedFDeriv (𝕜 := ℝ) j
    exact exists_bound_norm_of_hasCompactSupport hcomp hcont
  have hb1 := hbound 1 (by norm_num)
  have hb2 := hbound 2 (by norm_num)
  have hb3 := hbound 3 (by norm_num)
  have hb4 := hbound 4 (by norm_num)
  let M1 : ℝ := Classical.choose hb1
  let M2 : ℝ := Classical.choose hb2
  let M3 : ℝ := Classical.choose hb3
  let M4 : ℝ := Classical.choose hb4
  have hM1 : 0 ≤ M1 := (Classical.choose_spec hb1).1
  have hM2 : 0 ≤ M2 := (Classical.choose_spec hb2).1
  have hM3 : 0 ≤ M3 := (Classical.choose_spec hb3).1
  have hM4 : 0 ≤ M4 := (Classical.choose_spec hb4).1
  have hM1bound : ∀ x, ‖iteratedFDeriv ℝ 1 (fun y => g y - ε) x‖ ≤ M1 :=
    (Classical.choose_spec hb1).2
  have hM2bound : ∀ x, ‖iteratedFDeriv ℝ 2 (fun y => g y - ε) x‖ ≤ M2 :=
    (Classical.choose_spec hb2).2
  have hM3bound : ∀ x, ‖iteratedFDeriv ℝ 3 (fun y => g y - ε) x‖ ≤ M3 :=
    (Classical.choose_spec hb3).2
  have hM4bound : ∀ x, ‖iteratedFDeriv ℝ 4 (fun y => g y - ε) x‖ ≤ M4 :=
    (Classical.choose_spec hb4).2
  have hg_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad g y i‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) := by
    refine ⟨M1 + 1, 0, by linarith [hM1], by norm_num, ?_⟩
    intro i y
    have hdiff : DifferentiableAt ℝ g y :=
      (hg5.differentiable (by simp)).differentiableAt
    have hle : |eGrad g y i| ≤ ‖fderiv ℝ g y‖ :=
      eGrad_le_fderiv_norm (n := n) (f := g) y i hdiff
    have hiter : iteratedFDeriv ℝ 1 g = iteratedFDeriv ℝ 1 (fun x => g x - ε) := by
      simp only [iteratedFDeriv_succ_sub_const (n := n) (g := g) (c := ε) 0, Nat.reduceAdd]
    have hfd : ‖fderiv ℝ g y‖ ≤ M1 := by
      have h1 : ‖iteratedFDeriv ℝ 1 g y‖ ≤ M1 := by simpa [hiter] using hM1bound y
      simpa only [_root_.norm_iteratedFDeriv_one] using h1
    have hgrad : |eGrad g y i| ≤ M1 := le_trans hle hfd
    rw [Real.norm_eq_abs]
    exact le_const_growth_of_le _ hM1 hgrad
  have hg_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y,
        ‖eGrad (fun z => eGrad g z i) y j‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) := by
    refine ⟨M2 + 1, 0, by linarith [hM2], by norm_num, ?_⟩
    intro i j y
    have hg2 : ContDiff ℝ 2 g := hg5.of_le (by norm_num)
    have hle : |eHess g y i j| ≤ ‖iteratedFDeriv ℝ 2 g y‖ :=
      eHess_le_iteratedFDeriv_norm (n := n) (f := g) hg2 y i j
    have h2eq : iteratedFDeriv ℝ 2 g = iteratedFDeriv ℝ 2 (fun x => g x - ε) := by
      simp only [iteratedFDeriv_succ_sub_const (n := n) (g := g) (c := ε) 1, Nat.reduceAdd]
    have hbd : ‖iteratedFDeriv ℝ 2 g y‖ ≤ M2 := by simpa [h2eq] using hM2bound y
    have heq : eGrad (fun z => eGrad g z i) y j = eHess g y i j := by
      simpa using (eGrad_eGrad_eq_eHess (n := n) (f := g) (x := y) i j)
    have hgrad : |eGrad (fun z => eGrad g z i) y j| ≤ M2 := by
      simpa [heq] using le_trans hle hbd
    rw [Real.norm_eq_abs]
    exact le_const_growth_of_le _ hM2 hgrad
  have hg_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j l y,
        ‖eGrad (fun z => eGrad (fun w => eGrad g w i) z j) y l‖ ≤
          C * (1 + ‖y.ofLp‖ ^ m) := by
    refine ⟨M3 + 1, 0, by linarith [hM3], by norm_num, ?_⟩
    intro i j l y
    have hg3 : ContDiff ℝ 3 g := hg5.of_le (by norm_num)
    have hle : |eThirdDeriv g y i j l| ≤ ‖iteratedFDeriv ℝ 3 g y‖ :=
      eThirdDeriv_le_iteratedFDeriv_norm (n := n) (f := g) hg3 y i j l
    have h3eq : iteratedFDeriv ℝ 3 g = iteratedFDeriv ℝ 3 (fun x => g x - ε) := by
      simp only [iteratedFDeriv_succ_sub_const (n := n) (g := g) (c := ε) 2, Nat.reduceAdd]
    have hbd : ‖iteratedFDeriv ℝ 3 g y‖ ≤ M3 := by simpa [h3eq] using hM3bound y
    have heq : eGrad (fun z => eGrad (fun w => eGrad g w i) z j) y l =
        eThirdDeriv g y i j l := by
      simpa using (eGrad_eGrad_eGrad_eq_eThirdDeriv (n := n) (f := g) (x := y) i j l)
    have hgrad : |eGrad (fun z => eGrad (fun w => eGrad g w i) z j) y l| ≤ M3 := by
      simpa [heq] using le_trans hle hbd
    rw [Real.norm_eq_abs]
    exact le_const_growth_of_le _ hM3 hgrad
  have hg_fourth_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j l m' y,
        ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad g v i) w j) z l) y m'‖ ≤
          C * (1 + ‖y.ofLp‖ ^ m) := by
    refine ⟨M4 + 1, 0, by linarith [hM4], by norm_num, ?_⟩
    intro i j l m' y
    have heq : eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad g v i) w j) z l) y m' =
        eFourthDeriv g y i j l m' := by
      simpa using (eGrad_fourth_eq_eFourthDeriv (n := n) (f := g) (x := y) i j l m')
    have h4eq : ‖iteratedFDeriv ℝ 4 g y‖ = ‖iteratedFDeriv ℝ 4 (fun x => g x - ε) y‖ := by
      simp only [iteratedFDeriv_succ_sub_const (n := n) (g := g) (c := ε) 3, Nat.reduceAdd]
    have hbd : ‖iteratedFDeriv ℝ 4 g y‖ ≤ M4 := by simpa [h4eq] using hM4bound y
    have hg4 : ContDiff ℝ 4 g := hg5.of_le (by norm_num)
    have hle : |eFourthDeriv g y i j l m'| ≤ ‖iteratedFDeriv ℝ 4 g y‖ :=
      eFourthDeriv_le_iteratedFDeriv_norm (n := n) (f := g) hg4 y i j l m'
    have hgrad : |eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad g v i) w j) z l) y m'| ≤ M4 := by
      simpa [heq] using le_trans hle hbd
    rw [Real.norm_eq_abs]
    exact le_const_growth_of_le _ hM4 hgrad
  have hf1 : ∀ x, ‖iteratedFDeriv ℝ 1 g x‖ ≤ (M1 + 1) * (1 + ‖x‖ ^ (0 : ℝ)) := by
    intro x
    have h1eq : ‖iteratedFDeriv ℝ 1 g x‖ = ‖iteratedFDeriv ℝ 1 (fun y => g y - ε) x‖ := by
      simp only [_root_.norm_iteratedFDeriv_one, iteratedFDeriv_succ_sub_const (n := n) (g := g) (c := ε) 0,
        Nat.reduceAdd]
    have h1 : ‖iteratedFDeriv ℝ 1 g x‖ ≤ M1 := by simpa [h1eq] using hM1bound x
    exact le_const_growth_of_le _ hM1 h1
  have hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ (M2 + 1) * (1 + ‖x‖ ^ (0 : ℝ)) := by
    intro x
    have h2eq : ‖iteratedFDeriv ℝ 2 g x‖ = ‖iteratedFDeriv ℝ 2 (fun y => g y - ε) x‖ := by
      simp only [iteratedFDeriv_succ_sub_const (n := n) (g := g) (c := ε) 1, Nat.reduceAdd]
    have h2 : ‖iteratedFDeriv ℝ 2 g x‖ ≤ M2 := by simpa [h2eq] using hM2bound x
    exact le_const_growth_of_le _ hM2 h2
  have hf3 : ∀ x, ‖iteratedFDeriv ℝ 3 g x‖ ≤ (M3 + 1) * (1 + ‖x‖ ^ (0 : ℝ)) := by
    intro x
    have h3eq : ‖iteratedFDeriv ℝ 3 g x‖ = ‖iteratedFDeriv ℝ 3 (fun y => g y - ε) x‖ := by
      simp only [iteratedFDeriv_succ_sub_const (n := n) (g := g) (c := ε) 2, Nat.reduceAdd]
    have h3 : ‖iteratedFDeriv ℝ 3 g x‖ ≤ M3 := by simpa [h3eq] using hM3bound x
    exact le_const_growth_of_le _ hM3 h3
  have hInterior : BobkovUniformInteriorData g := BobkovUniformInteriorData.ofExists hg_uniform_interior
  have hSmoothGrowth : BobkovSmoothGrowthData g :=
    { smooth := hg5
      derivativeGrowth :=
        { growth := hg_growth
          grad_growth := hg_grad_growth
          hess_growth := hg_hess_growth
          third_growth := hg_third_growth
          fourth_growth := hg_fourth_growth } }
  have hIter : BobkovIteratedFDerivGrowthData g :=
    { C₁ := M1 + 1
      C₂ := M2 + 1
      C₃ := M3 + 1
      m := 0
      C₁_pos := by linarith [hM1]
      C₂_pos := by linarith [hM2]
      C₃_pos := by linarith [hM3]
      m_nonneg := by norm_num
      bound1 := hf1
      bound2 := hf2
      bound3 := hf3 }
  let hData : BobkovHardAnalysisData g :=
    { differentiation :=
        { uniformInterior := hInterior
          smoothGrowth := hSmoothGrowth }
      iteratedGrowth := hIter }
  exact hData

lemma lipschitzWith_cutoffLip_mul {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (L : NNReal) (R : ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_lip : LipschitzWith L f) :
    LipschitzWith (L + 1) (fun x => cutoffLip (n := n) R x * f x) := by
  let cx : GaussianSpaceEuc n → ℝ := cutoffLip (n := n) R
  have hcut_lip : LipschitzWith 1 cx := by
    simpa [cx] using (lipschitzWith_cutoffLip (n := n) (R := R))
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  have hcx : |cx x| ≤ 1 := by
    have hx := cutoffLip_range (n := n) (R := R) x
    simpa [cx, abs_of_nonneg hx.1] using hx.2
  have hfy : |f y| ≤ 1 := by
    have hy := hf_range y
    simpa [abs_of_nonneg hy.1] using hy.2
  have hfxy : |f x - f y| ≤ (L : ℝ) * dist x y := by
    simpa [Real.dist_eq] using hf_lip.dist_le_mul x y
  have hcxy : |cx x - cx y| ≤ dist x y := by
    simpa [cx, Real.dist_eq, one_mul] using hcut_lip.dist_le_mul x y
  have hab :
      |cx x * f x - cx y * f y| ≤ |f x - f y| + |cx x - cx y| := by
    have hdecomp :
        cx x * f x - cx y * f y = cx x * (f x - f y) + (cx x - cx y) * f y := by
      ring
    calc
      |cx x * f x - cx y * f y|
          = |cx x * (f x - f y) + (cx x - cx y) * f y| := by simp only [hdecomp]
      _ ≤ |cx x * (f x - f y)| + |(cx x - cx y) * f y| := by
        simpa using abs_add_le (cx x * (f x - f y)) ((cx x - cx y) * f y)
      _ = |cx x| * |f x - f y| + |cx x - cx y| * |f y| := by
        simp only [abs_mul, mul_comm]
      _ ≤ 1 * |f x - f y| + |cx x - cx y| * 1 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right hcx (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left hfy (abs_nonneg _)
      _ = |f x - f y| + |cx x - cx y| := by ring
  have hdist : 0 ≤ dist x y := dist_nonneg
  have hab' : |cx x * f x - cx y * f y| ≤ ((L : ℝ) + 1) * dist x y := by
    have hsum : |f x - f y| + |cx x - cx y| ≤ ((L : ℝ) + 1) * dist x y := by
      have hsum' : |f x - f y| + |cx x - cx y| ≤ (L : ℝ) * dist x y + dist x y :=
        add_le_add hfxy hcxy
      nlinarith [hsum']
    exact le_trans hab hsum
  simpa [cx, Real.dist_eq, NNReal.coe_add, add_mul] using hab'

/-- For a Lipschitz `f` with values in `[0,1]`, the line derivatives along each basis vector of
the mollified cutoffs `mollify k (cutoffLip k * f)` converge to those of `f`, for almost every
`x` under the Gaussian measure. -/
lemma ae_tendsto_lineDeriv_cutoff_mollify {n : ℕ}
    (f : GaussianSpaceEuc n → ℝ) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (L : NNReal) (hfL : LipschitzWith L f) :
    ∀ i : Fin n, ∀ᵐ x ∂gaussianMeasureEuc n,
      Filter.Tendsto
        (fun k : ℕ =>
          lineDeriv ℝ
            (mollify (n := n) k
              (fun y => cutoffLip (n := n) (R := (k : ℝ)) y * f y))
            x (basisVec (n := n) i))
        Filter.atTop (nhds (lineDeriv ℝ f x (basisVec (n := n) i))) := by
  let μ : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
  let h : ℕ → GaussianSpaceEuc n → ℝ :=
    fun k x => cutoffLip (n := n) (R := (k : ℝ)) x * f x
  let u : ℕ → GaussianSpaceEuc n → ℝ := fun k => mollify (n := n) k (h k)
  have hh_lip : ∀ k : ℕ, LipschitzWith (L + 1) (h k) := by
    intro k
    simpa [h] using
      (lipschitzWith_cutoffLip_mul (n := n) f L (k : ℝ) hf_range hfL)
  have hrOut_le_one : ∀ k : ℕ, (mollifierBump (n := n) k).rOut ≤ (1 : ℝ) := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith
    have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / 1 := by
      simpa [div_eq_mul_inv] using
        (one_div_le_one_div_of_le (a := (1 : ℝ)) (b := (k : ℝ) + 1)
          (by norm_num) hk1)
    simpa [mollifierBump_rOut, mollifierRadius] using hle
  have h_lineDeriv :
      ∀ i : Fin n, ∀ᵐ x ∂μ,
        Filter.Tendsto (fun k : ℕ => lineDeriv ℝ (u k) x (basisVec (n := n) i)) Filter.atTop
          (nhds (lineDeriv ℝ f x (basisVec (n := n) i))) := by
    intro i
    let v : GaussianSpaceEuc n := basisVec (n := n) i
    have hf_line_locInt :
        LocallyIntegrable (fun x : GaussianSpaceEuc n => lineDeriv ℝ f x v) (volume : Measure (GaussianSpaceEuc n)) :=
      hfL.locallyIntegrable_lineDeriv (μ := (volume : Measure (GaussianSpaceEuc n))) v
    have h_ae_moll_line :
        ∀ᵐ x ∂μ,
          Filter.Tendsto (fun k : ℕ => mollify (n := n) k (fun y : (GaussianSpaceEuc n) => lineDeriv ℝ f y v) x)
            Filter.atTop (nhds (lineDeriv ℝ f x v)) :=
      ae_tendsto_mollify_of_locallyIntegrable_gaussian (n := n) (f := fun y : (GaussianSpaceEuc n) => lineDeriv ℝ f y v) hf_line_locInt
    have h_eventually_eq :
        ∀ x : (GaussianSpaceEuc n), ∀ᶠ k : ℕ in Filter.atTop,
          lineDeriv ℝ (u k) x v = mollify (n := n) k (fun y : (GaussianSpaceEuc n) => lineDeriv ℝ f y v) x := by
      intro x
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖x‖ + 2 ≤ (N : ℝ) := exists_nat_ge (‖x‖ + 2)
      refine Filter.eventually_atTop.2 ⟨N, ?_⟩
      intro k hk
      have hk' : ‖x‖ + 2 ≤ (k : ℝ) := le_trans hN (by exact_mod_cast hk)
      have hrOut_pos : 0 < (mollifierBump (n := n) k).rOut := by
        simpa [mollifierBump_rOut] using mollifierRadius_pos k
      -- First commute mollification and line derivative.
      have hcomm :
          lineDeriv ℝ (u k) x v =
            mollify (n := n) k (fun y : (GaussianSpaceEuc n) => lineDeriv ℝ (h k) y v) x := by
        simpa [u] using (lineDeriv_mollify_eq_mollify_lineDeriv (n := n) (f := h k) (hf := hh_lip k) k x v)
      -- Then replace `lineDeriv (h k)` by `lineDeriv f` on the mollifier neighborhood.
      have hEqOn_hf :
          Set.EqOn (h k) f (Metric.ball x (2 * (mollifierBump (n := n) k).rOut)) := by
        intro y hy
        have hyx : ‖y - x‖ < 2 * (mollifierBump (n := n) k).rOut := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy
        have hyx2 : ‖y - x‖ < (2 : ℝ) := by
          have : 2 * (mollifierBump (n := n) k).rOut ≤ 2 := by
            have := (mul_le_mul_of_nonneg_left (hrOut_le_one k) (by norm_num : (0 : ℝ) ≤ 2))
            simpa [mul_one] using this
          exact lt_of_lt_of_le hyx this
        have hy_le : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          -- `y = (y - x) + x`
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using (norm_add_le (y - x) x)
        have hy0 : ‖y‖ ≤ (k : ℝ) := by
          have : ‖y‖ ≤ ‖x‖ + 2 := by
            have : ‖y‖ < ‖x‖ + 2 := lt_of_le_of_lt hy_le (by linarith)
            exact le_of_lt (by simpa [add_comm, add_left_comm, add_assoc] using this)
          exact le_trans this hk'
        have hcut : cutoffLip (n := n) (R := (k : ℝ)) y = 1 :=
          cutoffLip_eq_one_of_norm_le (n := n) (R := (k : ℝ)) (x := y) hy0
        simp only [hcut, one_mul, h]
      have hEqOn_line :
          Set.EqOn (fun y => lineDeriv ℝ (h k) y v) (fun y => lineDeriv ℝ f y v)
            (Metric.ball x ((mollifierBump (n := n) k).rOut)) := by
        intro y hy
        -- `h k = f` on `ball y rOut` since this ball is included in `ball x (2*rOut)`.
        have hsub : Metric.ball y ((mollifierBump (n := n) k).rOut) ⊆
            Metric.ball x (2 * (mollifierBump (n := n) k).rOut) := by
          intro z hz
          have hzy : dist z y < (mollifierBump (n := n) k).rOut := by
            simpa [Metric.mem_ball] using hz
          have hyx : dist y x < (mollifierBump (n := n) k).rOut := by
            simpa [Metric.mem_ball] using hy
          have hzx : dist z x ≤ dist z y + dist y x := dist_triangle z y x
          have : dist z y + dist y x < (mollifierBump (n := n) k).rOut + (mollifierBump (n := n) k).rOut :=
            add_lt_add hzy hyx
          have : dist z x < 2 * (mollifierBump (n := n) k).rOut := by
            have : dist z x < (mollifierBump (n := n) k).rOut + (mollifierBump (n := n) k).rOut :=
              lt_of_le_of_lt hzx this
            simpa [two_mul] using this
          simpa [Metric.mem_ball] using this
        have hEqOn_y : Set.EqOn (h k) f (Metric.ball y ((mollifierBump (n := n) k).rOut)) :=
          fun z hz => hEqOn_hf (hsub hz)
        simpa using
          (lineDeriv_congr_of_eqOn_ball (n := n) (f := h k) (g := f) (x := y)
            (r := (mollifierBump (n := n) k).rOut) (hr := hrOut_pos) hEqOn_y v)
      have hmoll :
          mollify (n := n) k (fun y => lineDeriv ℝ (h k) y v) x =
            mollify (n := n) k (fun y => lineDeriv ℝ f y v) x := by
        simpa using
          (mollify_congr_of_eqOn_ball (n := n) (k := k)
            (f := fun y => lineDeriv ℝ (h k) y v)
            (g := fun y => lineDeriv ℝ f y v) (x := x) hEqOn_line)
      simp only [hcomm, hmoll]
    filter_upwards [h_ae_moll_line] with x hx
    exact hx.congr' ((h_eventually_eq x).mono fun k hk => hk.symm)

  simpa only [μ, h, u] using h_lineDeriv

/-- If the line derivatives of `u k` along every basis vector converge a.e. to those of `f`,
each `u k` is differentiable and `f` is a.e. differentiable, then the gradient norms `eGradNorm (u k)` converge a.e. to
`eGradNorm f`. -/
lemma ae_tendsto_eGradNorm_of_lineDeriv_tendsto {n : ℕ}
    (μ : Measure (GaussianSpaceEuc n)) (f : GaussianSpaceEuc n → ℝ)
    (u : ℕ → GaussianSpaceEuc n → ℝ)
    (hf_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x)
    (hu_diff : ∀ k x, DifferentiableAt ℝ (u k) x)
    (h_line :
      ∀ᵐ x ∂μ, ∀ i : Fin n,
        Filter.Tendsto
          (fun k : ℕ => lineDeriv ℝ (u k) x (basisVec (n := n) i)) Filter.atTop
          (nhds (lineDeriv ℝ f x (basisVec (n := n) i)))) :
    ∀ᵐ x ∂μ,
      Filter.Tendsto (fun k : ℕ => eGradNorm (u k) x) Filter.atTop
        (nhds (eGradNorm f x)) := by
  filter_upwards [hf_diff, h_line] with x hx_diff hx_line
  have h_eGrad_u : ∀ i : Fin n,
      Filter.Tendsto (fun k : ℕ => eGrad (u k) x i) Filter.atTop (nhds (eGrad f x i)) := by
    intro i
    have h_line_u : ∀ k : ℕ,
        lineDeriv ℝ (u k) x (basisVec (n := n) i) = eGrad (u k) x i := by
      intro k
      have hdu := hu_diff k x
      calc
        lineDeriv ℝ (u k) x (basisVec (n := n) i)
            = fderiv ℝ (u k) x (basisVec (n := n) i) := by
                simpa using (hdu.lineDeriv_eq_fderiv (v := basisVec (n := n) i))
        _ = eGrad (u k) x i := by
            simpa using (fderiv_basisVec_eq_eGrad (n := n) (f := u k) (x := x) hdu i)
    have h_line_f :
        lineDeriv ℝ f x (basisVec (n := n) i) = eGrad f x i := by
      calc
        lineDeriv ℝ f x (basisVec (n := n) i)
            = fderiv ℝ f x (basisVec (n := n) i) := by
                simpa using (hx_diff.lineDeriv_eq_fderiv (v := basisVec (n := n) i))
        _ = eGrad f x i := by
            simpa using (fderiv_basisVec_eq_eGrad (n := n) (f := f) (x := x) hx_diff i)
    have ht :
        Filter.Tendsto (fun k : ℕ => lineDeriv ℝ (u k) x (basisVec (n := n) i)) Filter.atTop
          (nhds (eGrad f x i)) := by
      simpa [h_line_f] using (hx_line i)
    exact ht.congr' (Filter.Eventually.of_forall fun k => h_line_u k)
  have hvec :
      Filter.Tendsto (fun k : ℕ => fun i : Fin n => eGrad (u k) x i) Filter.atTop
        (nhds (fun i : Fin n => eGrad f x i)) := by
    refine tendsto_pi_nhds.2 ?_
    intro i
    simpa using h_eGrad_u i
  let Fnorm : (Fin n → ℝ) → ℝ := fun w => Real.sqrt (∑ i : Fin n, (w i) ^ 2)
  have hF_cont : Continuous Fnorm := by
    have hsum :
        Continuous (fun w : (Fin n → ℝ) => ∑ i : Fin n, (w i) ^ 2) := by
      simpa using
        (continuous_finsetSum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i : Fin n => fun w : Fin n → ℝ => (w i) ^ 2)
          (fun i _ => (continuous_apply i).pow 2))
    simpa [Fnorm, Function.comp_def] using (continuous_sqrt.comp hsum)
  have ht :
      Filter.Tendsto (fun k : ℕ => Fnorm (fun i : Fin n => eGrad (u k) x i)) Filter.atTop
        (nhds (Fnorm (fun i : Fin n => eGrad f x i))) :=
    hF_cont.continuousAt.tendsto.comp hvec
  simpa [Fnorm, eGradNorm] using ht
end Gaussian
