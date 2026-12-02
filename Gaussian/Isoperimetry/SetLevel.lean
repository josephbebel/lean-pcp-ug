import Gaussian.Isoperimetry.Minkowski
import Gaussian.Isoperimetry.LipschitzApprox
import Gaussian.Isoperimetry.LipschitzEndpoint
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Topology.Instances.EReal.Lemmas
open Finset

/-!
# Gaussian isoperimetry for sets

This file derives the set form of the Gaussian isoperimetric inequality from Bobkov's functional
inequality. It defines the Gaussian surface area `gaussianSurfaceArea` (outer Minkowski content),
computes it for halfspaces, proves `I(μ(A)) ≤ gaussianSurfaceArea A` with `I = φ ∘ Φ⁻¹`, and
integrates this along the enlargements of `A` to obtain the thickening bound
`μ(A_s) ≥ Φ(Φ⁻¹(μ(A)) + s)`, first in the Euclidean metric and then in the coordinate (sup)
metric on `Fin n → ℝ`.

## Main results

* `gaussianSurfaceArea_halfspace`: halfspaces attain equality in the isoperimetric inequality.
* `gaussianSurfaceArea_isoperimetric`: `I(μ(A)) ≤ gaussianSurfaceArea A`.
* `gaussian_isoperimetric_inequality_euc`: the thickening bound in `GaussianSpaceEuc n`.
* `gaussian_isoperimetric_inequality`: the thickening bound for `Fin n → ℝ`.
* `gaussian_isoperimetric_halfspace`: the case `μ(A) ≥ 1/2`, giving `μ(A_s) ≥ Φ(s)`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-! ## From Bobkov's inequality to set isoperimetry (thickenings) -/

/-- The Gaussian surface area (outer Minkowski content) of `A ⊆ ℝⁿ`:
`liminf_{ε → 0⁺} (γₙ(A_ε) - γₙ(A)) / ε` in `EReal`, where `A_ε = Metric.thickening ε A` is the
Euclidean `ε`-enlargement. This is the boundary measure that connects Bobkov's functional
inequality with the set form of Gaussian isoperimetry. -/
noncomputable def gaussianSurfaceArea {n : ℕ} (A : Set (GaussianSpaceEuc n)) : EReal :=
  Filter.liminf
    (fun ε : ℝ =>
      ( (((gaussianMeasureEuc n).real (Metric.thickening ε A) - (gaussianMeasureEuc n).real A) / ε : ℝ)
          : EReal))
    (nhdsWithin 0 (Set.Ioi 0))

/-- For a unit vector `v`, the halfspace `H = {x | ⟨v, x⟩ ≤ t}` has Gaussian surface area
exactly `I(μ(H)) = φ(t)`. -/
theorem gaussianSurfaceArea_halfspace {n : ℕ} (v : Fin n → ℝ) (hv : ∑ i, (v i)^2 = 1) (t : ℝ) :
    let μ := gaussianMeasureEuc n
    let H : Set (GaussianSpaceEuc n) := {x | ∑ i, v i * (WithLp.ofLp x i) ≤ t}
    gaussianSurfaceArea (n := n) H = (gaussianIsoProfile (μ.real H) : EReal) := by
  /-
  Proof outline:
  1. Use the explicit thickening formula for halfspaces in EuclideanSpace
     (`halfspace_thickening_measure_euclidean`): `H_ε = {⟨v,x⟩ < t+ε}` and `μ(H_ε)=Φ(t+ε)`.
  2. Compute the Minkowski quotient:
       (μ(H_ε) - μ(H))/ε = (Φ(t+ε) - Φ(t))/ε → φ(t)
     using differentiability of `stdNormalCDF` (derivative = `stdNormalPDF`).
  3. Show `μ(H)=Φ(t)` and therefore `φ(t)=I(μ(H))` because `Φ⁻¹(Φ(t))=t`.
  4. Identify the `Filter.liminf` in the definition with this limit.
  -/
  intro μ H
  classical
  have hμ_eq : μ = gaussianPiEuclidean n := rfl
  -- Halfspace measure: μ(H) = Φ(t)
  have hμH : μ.real H = stdNormalCDF t := by
    have hs : (0 : ℝ) < (1 : ℝ) := by norm_num
    simpa [hμ_eq, H] using (halfspace_thickening_measure_euclidean (n := n) v hv t 1 hs).1

  -- The quotient (μ(thickening ε H) - μ(H))/ε equals (Φ(t+ε) - Φ(t))/ε for ε > 0.
  let q : ℝ → ℝ := fun ε =>
    ((μ.real (Metric.thickening ε H) - μ.real H) / ε)
  have hq_eq :
      q =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun ε => (stdNormalCDF (t + ε) - stdNormalCDF t) / ε := by
    have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := by
      simpa [Set.mem_Ioi] using
        (show ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioi 0 from eventually_mem_nhdsWithin)
    filter_upwards [hpos] with ε hε
    have hε' : 0 < ε := hε
    have hthick : μ.real (Metric.thickening ε H) = stdNormalCDF (t + ε) := by
      simpa [hμ_eq, H, add_comm, add_left_comm, add_assoc] using
        (halfspace_thickening_measure_euclidean (n := n) v hv t ε hε').2.2
    simp [q, hthick, hμH]

  -- The right difference quotient tends to φ(t) by differentiability of Φ.
  have htend :
      Filter.Tendsto (fun ε => (stdNormalCDF (t + ε) - stdNormalCDF t) / ε)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (stdNormalPDF t)) := by
    have htend' :=
      (stdNormalCDF_hasDerivAt t).tendsto_slope_zero_right
    have hpdf : gaussianPDF01 t = stdNormalPDF t := gaussianPDF01_eq_stdNormalPDF t
    simpa [slope, hpdf, sub_eq_add_neg, div_eq_mul_inv, mul_add, add_mul, add_assoc, add_left_comm,
      add_comm, mul_assoc, mul_left_comm, mul_comm] using htend'

  have htend_q :
      Filter.Tendsto q (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (stdNormalPDF t)) :=
    htend.congr' hq_eq.symm

  have hliminf_q :
      Filter.liminf (fun ε => (q ε : EReal)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) = (stdNormalPDF t : EReal) := by
    have htendE :
        Filter.Tendsto (fun ε => (q ε : EReal)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (nhds (stdNormalPDF t : EReal)) :=
      (continuous_coe_real_ereal.tendsto (stdNormalPDF t)).comp htend_q
    exact htendE.liminf_eq

  -- I(μ(H)) = φ(t)
  have hμH_mem : μ.real H ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · simpa [hμH] using (stdNormalCDF_pos t)
    · simpa [hμH] using (stdNormalCDF_lt_one t)
  have hI : gaussianIsoProfile (μ.real H) = stdNormalPDF t := by
    rw [gaussianIsoProfile_of_mem_Ioo hμH_mem]
    -- quantile (Φ t) = t since Φ is strictly monotone and continuous.
    simp [hμH, stdNormalCDF_quantile]

  -- the liminf of the quotient is φ(t) = I(μ(H))
  unfold gaussianSurfaceArea
  simpa [hliminf_q, hI, q]


/-- Gaussian isoperimetric inequality in surface-area form: for every measurable
`A ⊆ GaussianSpaceEuc n`, `I(μ(A)) ≤ gaussianSurfaceArea A`, where `I = φ ∘ Φ⁻¹` is the
Gaussian isoperimetric profile. The proof applies Bobkov's functional inequality to the
distance cutoffs of `A`. -/
theorem gaussianSurfaceArea_isoperimetric {n : ℕ} (A : Set (GaussianSpaceEuc n))
    (hA_meas : MeasurableSet A) :
    let μ := gaussianMeasureEuc n
    gaussianSurfaceArea (n := n) A ≥ (gaussianIsoProfile (μ.real A) : EReal) := by
  /-
  Proof outline (Bobkov's inequality implies the surface-area inequality):

  1. Approximate `1_A` by the Lipschitz distance cutoffs
       f_ε(x) := max 0 (1 - dist(x,A)/ε)   (`distanceCutoff ε A`).

  2. For each `ε > 0`, Bobkov's inequality for Lipschitz functions
     (`bobkov_functional_inequality_lipschitz_unconditional`) and the Minkowski bound
     (`integral_bobkovIntegrand_distanceCutoff_le_thickening_quotient`) give
       I(∫ f_ε) ≤ √(1 + ε²) · (μ(A_ε) - μ(A))/ε.

  3. If `μ(closure A \ A) = 0`, then `f_ε → 1_{closure A}` a.e., so `∫ f_ε → μ(A)` by dominated
     convergence, and continuity of `I` on `[0,1]` passes the inequality to the `liminf`.

  4. If `μ(closure A \ A) > 0`, the quotient `(μ(A_ε) - μ(A))/ε` tends to `+∞` and the claim is
     trivial.
  -/
  intro μ
  classical
  have : MeasureTheory.IsProbabilityMeasure μ := by
    dsimp [μ, gaussianMeasureEuc, gaussianPiEuclidean]
    infer_instance
  have : MeasureTheory.IsFiniteMeasure μ := by infer_instance

  let l : Filter ℝ := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let q : ℝ → ℝ := fun ε => (μ.real (Metric.thickening ε A) - μ.real A) / ε
  let qE : ℝ → EReal := fun ε => (q ε : EReal)
  have h_surface : gaussianSurfaceArea (n := n) A = Filter.liminf qE l := by
    simp [gaussianSurfaceArea, q, qE, l, μ]

  -- A = ∅
  by_cases hAempty : A = ∅
  · subst hAempty
    simp [gaussianSurfaceArea, Metric.thickening_empty, gaussianIsoProfile_eq_zero_of_le]

  have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.2 hAempty

  -- The distance cutoff family `f_ε := distanceCutoff ε A`.
  let fε : ℝ → GaussianSpaceEuc n → ℝ := fun ε => distanceCutoff (n := n) ε A

  have hpos : ∀ᶠ ε in l, 0 < ε := by
    simpa [l, Set.mem_Ioi] using
      (show ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioi (0 : ℝ) from
        eventually_mem_nhdsWithin)

  have hfε_range : ∀ᶠ ε in l, ∀ x, 0 ≤ fε ε x ∧ fε ε x ≤ 1 := by
    filter_upwards [hpos] with ε hε
    intro x
    simpa [fε] using distanceCutoff_range (n := n) (ε := ε) hε A x

  -- For each `ε > 0`, apply Bobkov and the Minkowski bound.
  have h_eventually_lhs_le_q : ∀ᶠ ε in l,
      ((gaussianIsoProfile (∫ x, fε ε x ∂μ) / Real.sqrt (1 + ε ^ 2) : ℝ) : EReal) ≤ qE ε := by
    filter_upwards [hpos] with ε hε
    have hrange : ∀ x, 0 ≤ fε ε x ∧ fε ε x ≤ 1 := by
      intro x
      simpa [fε] using distanceCutoff_range (n := n) (ε := ε) hε A x
    have hlip : ∃ L : NNReal, LipschitzWith L (fε ε) := by
      refine ⟨‖(1 / ε : ℝ)‖₊, ?_⟩
      simpa [fε] using (lipschitzWith_distanceCutoff (n := n) (ε := ε) (A := A))
    have h_bobkov :
        gaussianIsoProfile (∫ x, fε ε x ∂μ) ≤
          ∫ x, Real.sqrt ((gaussianIsoProfile (fε ε x)) ^ 2 + (eGradNorm (fε ε) x) ^ 2) ∂μ := by
      simpa [fε] using
        (bobkov_functional_inequality_lipschitz_unconditional (n := n) (f := fε ε) hrange hlip)
    have h_minkowski :
        (∫ x, Real.sqrt ((gaussianIsoProfile (fε ε x)) ^ 2 + (eGradNorm (fε ε) x) ^ 2) ∂μ)
          ≤ Real.sqrt (1 + ε ^ 2) * q ε := by
      simpa [fε, q, μ] using
        (integral_bobkovIntegrand_distanceCutoff_le_thickening_quotient (n := n) A hA_meas (ε := ε) hε)
    have hsqrt_pos : 0 < Real.sqrt (1 + ε ^ 2) := by
      apply Real.sqrt_pos.2
      nlinarith
    have hineq :
        gaussianIsoProfile (∫ x, fε ε x ∂μ) ≤ Real.sqrt (1 + ε ^ 2) * q ε :=
      le_trans h_bobkov h_minkowski
    have hdiv : gaussianIsoProfile (∫ x, fε ε x ∂μ) / Real.sqrt (1 + ε ^ 2) ≤ q ε := by
      have : gaussianIsoProfile (∫ x, fε ε x ∂μ) ≤ q ε * Real.sqrt (1 + ε ^ 2) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hineq
      exact (div_le_iff₀ hsqrt_pos).2 this
    simpa [qE] using (show ((gaussianIsoProfile (∫ x, fε ε x ∂μ) / Real.sqrt (1 + ε ^ 2) : ℝ) : EReal) ≤ (q ε : EReal) from
      mod_cast hdiv)

  -- Split on whether `μ(closure A \ A)` vanishes; otherwise the quotient blows up and the claim
  -- is trivial.
  have h_closure_diff :
      μ.real (closure A \ A) = μ.real (closure A) - μ.real A := by
    simpa using (MeasureTheory.measureReal_sdiff (μ := μ) (s₁ := closure A) (s₂ := A) subset_closure hA_meas)
  by_cases hclos0 : μ.real (closure A \ A) = 0
  · have hμ_closure : μ.real (closure A) = μ.real A := by
      have : μ.real (closure A) - μ.real A = 0 := by simpa [h_closure_diff] using hclos0
      linarith

    -- Pointwise limit: `fε ε x → 1_{closure A}(x)`.
    have h_lim :
        ∀ᵐ x ∂μ,
          Filter.Tendsto (fun ε : ℝ => fε ε x) l
            (nhds ((closure A).indicator (fun _ => (1 : ℝ)) x)) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      by_cases hx : x ∈ closure A
      · have hinf : Metric.infDist x A = 0 := Metric.infDist_zero_of_mem_closure hx
        have hEq : (fun ε : ℝ => fε ε x) = fun _ => (1 : ℝ) := by
          funext ε
          simp [fε, distanceCutoff, hinf]
        simp [hEq, hx]
      · have hxpos : 0 < Metric.infDist x A :=
          (Metric.infDist_pos_iff_notMem_closure hAne).1 hx
        have hsmall : ∀ᶠ ε in l, ε < Metric.infDist x A := by
          have hmem : Set.Iio (Metric.infDist x A) ∈ nhds (0 : ℝ) := Iio_mem_nhds hxpos
          have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iio (Metric.infDist x A) ∈ l :=
            inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) hmem
          filter_upwards [hinter] with ε hε
          exact hε.2
        have hzero : ∀ᶠ ε in l, fε ε x = 0 := by
          filter_upwards [hpos, hsmall] with ε hεpos hεlt
          have hle : ε ≤ Metric.infDist x A := le_of_lt hεlt
          simpa [fε] using
            distanceCutoff_eq_zero_of_le_infDist (n := n) (ε := ε) hεpos (A := A) (x := x) hle
        have hconst : (closure A).indicator (fun _ => (1 : ℝ)) x = 0 := by
          simp [Set.indicator_of_notMem, hx]
        have hEq : (fun ε : ℝ => (0 : ℝ)) =ᶠ[l] (fun ε : ℝ => fε ε x) := by
          exact (hzero.mono fun ε hε => by simp [hε])
        have : Filter.Tendsto (fun ε : ℝ => fε ε x) l (nhds (0 : ℝ)) :=
          (tendsto_const_nhds.congr' hEq)
        simpa [hconst] using this

    -- Integral convergence by dominated convergence with an eventual uniform bound.
    have h_int :
        Filter.Tendsto (fun ε : ℝ => ∫ x, fε ε x ∂μ) l (nhds (μ.real A)) := by
      have h_meas : ∀ᶠ ε in l, MeasureTheory.AEStronglyMeasurable (fε ε) μ := by
        refine Filter.Eventually.of_forall ?_
        intro ε
        exact (lipschitzWith_distanceCutoff (n := n) (ε := ε) (A := A)).continuous.aestronglyMeasurable
      have h_bound : ∃ C, ∀ᶠ ε in l, (∀ᵐ x ∂μ, ‖fε ε x‖ ≤ C) := by
        refine ⟨(1 : ℝ), ?_⟩
        filter_upwards [hfε_range] with ε hε
        refine Filter.Eventually.of_forall ?_
        intro x
        have hx0 : 0 ≤ fε ε x := (hε x).1
        have hx1 : fε ε x ≤ 1 := (hε x).2
        simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1
      have h_tendsto :=
        MeasureTheory.tendsto_integral_filter_of_norm_le_const
          (μ := μ) (l := l) (F := fun ε x => fε ε x)
          (f := fun x => (closure A).indicator (fun _ => (1 : ℝ)) x) h_meas h_bound h_lim
      have hcl_meas : MeasurableSet (closure A : Set (GaussianSpaceEuc n)) := isClosed_closure.measurableSet
      have hlim :
          (∫ x, (closure A).indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real A := by
        have hI :
            (∫ x, (closure A).indicator (fun _ => (1 : ℝ)) x ∂μ) = (1 : ℝ) * μ.real (closure A) := by
          simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
            (MeasureTheory.integral_indicator_const (μ := μ) (e := (1 : ℝ)) hcl_meas)
        simp [hI, hμ_closure]
      simpa [hlim] using h_tendsto

    -- Continuity of `gaussianIsoProfile` on `[0,1]` gives convergence of the numerator.
    have hA_mem : μ.real A ∈ Set.Icc (0 : ℝ) 1 := by
      have h0 : 0 ≤ μ.real A := by simp [MeasureTheory.Measure.real]
      have h1 : μ.real A ≤ (1 : ℝ) := by
        have hmono : μ A ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ A)
        have ht : (μ A).toReal ≤ (μ Set.univ).toReal :=
          (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).2 hmono
        simpa [MeasureTheory.Measure.real, MeasureTheory.probReal_univ] using ht
      exact ⟨h0, h1⟩
    have h_cont : ContinuousWithinAt gaussianIsoProfile (Set.Icc (0 : ℝ) 1) (μ.real A) :=
      gaussianIsoProfile_continuousOn (x := μ.real A) hA_mem
    have h_int_within :
        Filter.Tendsto (fun ε : ℝ => ∫ x, fε ε x ∂μ) l (nhdsWithin (μ.real A) (Set.Icc (0 : ℝ) 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_int
        (by
          filter_upwards [hfε_range] with ε hε
          have h0 : 0 ≤ ∫ x, fε ε x ∂μ := by
            refine MeasureTheory.integral_nonneg ?_
            intro x
            exact (hε x).1
          have h1 : ∫ x, fε ε x ∂μ ≤ 1 := by
            have hle : (fun x => fε ε x) ≤ᶠ[ae μ] fun _x : GaussianSpaceEuc n => (1 : ℝ) :=
              Filter.Eventually.of_forall (fun x => (hε x).2)
            have hnonneg :
                (fun _x : GaussianSpaceEuc n => (0 : ℝ)) ≤ᶠ[ae μ] fun x => fε ε x :=
              Filter.Eventually.of_forall (fun x => (hε x).1)
            have hle' :=
              MeasureTheory.integral_mono_of_nonneg (μ := μ) hnonneg
                (MeasureTheory.integrable_const (1 : ℝ)) hle
            simpa [MeasureTheory.integral_const, MeasureTheory.probReal_univ] using hle'
          exact ⟨h0, h1⟩)

    have h_num :
        Filter.Tendsto (fun ε : ℝ => gaussianIsoProfile (∫ x, fε ε x ∂μ)) l
          (nhds (gaussianIsoProfile (μ.real A))) :=
      h_cont.tendsto.comp h_int_within
    have h_den :
        Filter.Tendsto (fun ε : ℝ => Real.sqrt (1 + ε ^ 2)) l (nhds (1 : ℝ)) := by
      have hcont : Continuous fun ε : ℝ => Real.sqrt (1 + ε ^ 2) := by fun_prop
      have ht := hcont.tendsto (0 : ℝ)
      have ht' := ht.mono_left (nhdsWithin_le_nhds : l ≤ nhds (0 : ℝ))
      simpa using ht'
    have h_lhs :
        Filter.Tendsto
          (fun ε : ℝ => (gaussianIsoProfile (∫ x, fε ε x ∂μ) / Real.sqrt (1 + ε ^ 2) : ℝ))
          l (nhds (gaussianIsoProfile (μ.real A))) := by
      have hdiv :
          Filter.Tendsto
            (fun ε : ℝ => gaussianIsoProfile (∫ x, fε ε x ∂μ) / Real.sqrt (1 + ε ^ 2))
            l (nhds (gaussianIsoProfile (μ.real A) / 1)) := by
        exact (h_num.div h_den one_ne_zero).congr (fun _ => rfl)
      simpa using hdiv
    have h_lhsE :
        Filter.Tendsto
          (fun ε : ℝ => ((gaussianIsoProfile (∫ x, fε ε x ∂μ) / Real.sqrt (1 + ε ^ 2) : ℝ) : EReal))
          l (nhds (gaussianIsoProfile (μ.real A) : EReal)) :=
      (continuous_coe_real_ereal.tendsto (gaussianIsoProfile (μ.real A))).comp h_lhs
    have h_liminf_lhs :
        Filter.liminf (fun ε : ℝ =>
          ((gaussianIsoProfile (∫ x, fε ε x ∂μ) / Real.sqrt (1 + ε ^ 2) : ℝ) : EReal)) l =
          (gaussianIsoProfile (μ.real A) : EReal) :=
      h_lhsE.liminf_eq

    have h_liminf_le :
        Filter.liminf (fun ε : ℝ =>
          ((gaussianIsoProfile (∫ x, fε ε x ∂μ) / Real.sqrt (1 + ε ^ 2) : ℝ) : EReal)) l
          ≤ Filter.liminf qE l :=
      Filter.liminf_le_liminf h_eventually_lhs_le_q

    have : (gaussianIsoProfile (μ.real A) : EReal) ≤ Filter.liminf qE l := by
      simpa [h_liminf_lhs] using h_liminf_le
    simpa [h_surface] using this
  · -- If `μ(closure A \ A) ≠ 0`, then `q` is eventually larger than any fixed real, so the
    -- claim is trivial.
    have hc_nonneg : 0 ≤ μ.real (closure A \ A) := by simp [MeasureTheory.Measure.real]
    have hc_pos : 0 < μ.real (closure A \ A) :=
      lt_of_le_of_ne hc_nonneg (Ne.symm hclos0)
    have hclosure_subset : ∀ᶠ ε in l, closure A ⊆ Metric.thickening ε A := by
      filter_upwards [hpos] with ε hε
      intro x hxcl
      have hinf : Metric.infDist x A = 0 := Metric.infDist_zero_of_mem_closure hxcl
      have : Metric.infDist x A < ε := by simpa [hinf] using hε
      exact (Metric.mem_thickening_iff_infDist_lt (δ := ε) (x := x) hAne).2 this
    have h_eventually_le : ∀ᶠ ε in l, (gaussianIsoProfile (μ.real A) : EReal) ≤ qE ε := by
      -- Choose ε so small that `μ.real (closure A \ A) / ε` dominates the fixed constant.
      let c : ℝ := μ.real (closure A \ A)
      have hc : 0 < c := hc_pos
      let I0 : ℝ := gaussianIsoProfile (μ.real A)
      have hδpos : 0 < c / (I0 + 1) := by
        have : 0 < I0 + 1 := by linarith [gaussianIsoProfile_nonneg (μ.real A)]
        exact div_pos hc this
      have hsmall : ∀ᶠ ε in l, ε < c / (I0 + 1) := by
        have : Set.Iio (c / (I0 + 1)) ∈ nhds (0 : ℝ) := Iio_mem_nhds hδpos
        have : Set.Iio (c / (I0 + 1)) ∈ l := mem_nhdsWithin_of_mem_nhds this
        simpa [Filter.Eventually, Set.Iio] using this
      filter_upwards [hclosure_subset, hpos, hsmall] with ε hsub hεpos hεlt
      have hμmono : μ (closure A) ≤ μ (Metric.thickening ε A) := MeasureTheory.measure_mono hsub
      have hmono_real : μ.real (closure A) ≤ μ.real (Metric.thickening ε A) := by
        have ht : (μ (closure A)).toReal ≤ (μ (Metric.thickening ε A)).toReal :=
          (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).2 hμmono
        simpa [MeasureTheory.Measure.real] using ht
      have hdiff : μ.real (Metric.thickening ε A) - μ.real A ≥ μ.real (closure A) - μ.real A := by
        linarith
      have hc' : μ.real (closure A) - μ.real A = μ.real (closure A \ A) := by
        linarith [h_closure_diff]
      have hnum : μ.real (Metric.thickening ε A) - μ.real A ≥ μ.real (closure A \ A) := by
        simpa [hc'] using hdiff
      have hq_ge : c / ε ≤ q ε := by
        -- `q ε = (μ(thickening ε A) - μ A) / ε` and the numerator is ≥ `c`.
        have := (div_le_div_of_nonneg_right hnum (le_of_lt hεpos))
        simpa [q, c] using this
      have hI0_le : I0 ≤ c / ε := by
        have hI0pos : 0 ≤ I0 := gaussianIsoProfile_nonneg (μ.real A)
        have hI0one_pos : 0 < I0 + 1 := by linarith
        have hmul : ε * (I0 + 1) < c := by
          have := (lt_div_iff₀ hI0one_pos).1 hεlt
          simpa [mul_assoc] using this
        have hlt : I0 + 1 < c / ε := by
          have hmul' : (I0 + 1) * ε < c := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
          exact (lt_div_iff₀ hεpos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul')
        have hI0lt : I0 < c / ε := lt_trans (lt_add_of_pos_right I0 zero_lt_one) hlt
        exact le_of_lt hI0lt
      have hI0_le_q : I0 ≤ q ε := le_trans hI0_le hq_ge
      have : (I0 : EReal) ≤ qE ε := by
        have : (I0 : EReal) ≤ (q ε : EReal) := by exact_mod_cast hI0_le_q
        simpa [qE] using this
      simpa [I0] using this
    have : (gaussianIsoProfile (μ.real A) : EReal) ≤ Filter.liminf qE l :=
      Filter.le_liminf_of_le (f := l) (u := qE) (a := (gaussianIsoProfile (μ.real A) : EReal))
        (h := by simpa using h_eventually_le)
    simpa [h_surface] using this

/-- Gaussian isoperimetric inequality for thickenings in `GaussianSpaceEuc n`: if
`0 < μ(A) < 1` and `s > 0`, then `μ(A_s) ≥ Φ(Φ⁻¹(μ(A)) + s)`.

The proof shows that `r ↦ Φ⁻¹(μ(A_r))` has derivative at least `1` almost everywhere on
`(0, s)`, by `gaussianSurfaceArea_isoperimetric` applied to each `A_r`, and integrates this
bound through the associated Stieltjes measure. -/
theorem gaussian_isoperimetric_inequality_euc {n : ℕ} (A : Set (GaussianSpaceEuc n)) (s : ℝ)
    (hs : 0 < s) (hA0 : 0 < (gaussianMeasureEuc n).real A) (hA1 : (gaussianMeasureEuc n).real A < 1) :
    let μ := gaussianMeasureEuc n
    μ.real (Metric.thickening s A) ≥ stdNormalCDF (stdNormalQuantile (μ.real A) + s) := by
  intro μ
  classical
  have : MeasureTheory.IsProbabilityMeasure μ := by
    dsimp [μ, gaussianMeasureEuc, gaussianPiEuclidean]
    infer_instance
  have : MeasureTheory.IsFiniteMeasure μ := by infer_instance

  -- Boundary case: if the `s`-thickening already has full measure, the inequality is trivial.
  by_cases hsfull : μ.real (Metric.thickening s A) = 1
  · have : stdNormalCDF (stdNormalQuantile (μ.real A) + s) ≤ 1 :=
      stdNormalCDF_le_one (stdNormalQuantile (μ.real A) + s)
    simpa [hsfull] using this

  have hslt1 : μ.real (Metric.thickening s A) < 1 := by
    have hle : μ.real (Metric.thickening s A) ≤ 1 := MeasureTheory.measureReal_le_one
    exact lt_of_le_of_ne hle hsfull

  have hA0' : 0 < μ.real A := by simpa [μ] using hA0
  have hA1' : μ.real A < 1 := by simpa [μ] using hA1

  have hA_sub : A ⊆ Metric.thickening s A := Metric.self_subset_thickening hs A
  have hμA_le : μ.real A ≤ μ.real (Metric.thickening s A) := by
    exact MeasureTheory.measureReal_mono hA_sub (MeasureTheory.measure_ne_top _ _)
  have hspos : 0 < μ.real (Metric.thickening s A) := lt_of_lt_of_le hA0' hμA_le

  -- Clamp the enlargement curve at `s` to get a globally monotone function with values in `(0,1)`.
  let F : ℝ → ℝ := fun r =>
    μ.real (if r ≤ 0 then A else Metric.thickening r A)
  let Fclamp : ℝ → ℝ := fun r => if r ≤ s then F r else F s
  have hFclamp_mono : Monotone Fclamp := by
    have hF_mono : Monotone F := by
      intro r₁ r₂ hr
      by_cases h₂ : r₂ ≤ 0
      · have h₁ : r₁ ≤ 0 := le_trans hr h₂
        simp [F, h₁, h₂]
      · have r₂pos : 0 < r₂ := lt_of_not_ge h₂
        by_cases h₁ : r₁ ≤ 0
        · have hsub : A ⊆ Metric.thickening r₂ A :=
            Metric.self_subset_thickening r₂pos A
          have hle : μ.real A ≤ μ.real (Metric.thickening r₂ A) :=
            MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)
          simpa [F, h₁, h₂] using hle
        · have hsub : Metric.thickening r₁ A ⊆ Metric.thickening r₂ A :=
            Metric.thickening_mono hr A
          have hle : μ.real (Metric.thickening r₁ A) ≤ μ.real (Metric.thickening r₂ A) :=
            MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)
          simpa [F, h₁, h₂] using hle
    intro r₁ r₂ hr
    by_cases hr₂ : r₂ ≤ s
    · have hr₁ : r₁ ≤ s := le_trans hr hr₂
      simp [Fclamp, hr₁, hr₂]
      exact hF_mono hr
    · have hslt : s < r₂ := lt_of_not_ge hr₂
      by_cases hr₁ : r₁ ≤ s
      · have : F r₁ ≤ F s := hF_mono hr₁
        simpa [Fclamp, hr₁, hr₂] using this
      · simp [Fclamp, hr₁, hr₂]

  have hFclamp_range : ∀ r, 0 < Fclamp r ∧ Fclamp r < 1 := by
    intro r
    have hmin : μ.real A ≤ Fclamp r := by
      by_cases hr0 : r ≤ 0
      · simp [Fclamp, F, hr0, le_trans hr0 (le_of_lt hs)]
      · have hr0' : 0 < r := lt_of_not_ge hr0
        by_cases hrs : r ≤ s
        · have hsub : A ⊆ Metric.thickening r A := Metric.self_subset_thickening hr0' A
          have hle : μ.real A ≤ μ.real (Metric.thickening r A) :=
            MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)
          simpa [Fclamp, F, hrs, hr0] using hle
        · have hsub : A ⊆ Metric.thickening s A := Metric.self_subset_thickening hs A
          have hle : μ.real A ≤ μ.real (Metric.thickening s A) :=
            MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top _ _)
          have hs0 : ¬s ≤ 0 := hs.not_ge
          simpa [Fclamp, F, hrs, hs0] using hle
    have hmax : Fclamp r ≤ μ.real (Metric.thickening s A) := by
      by_cases hrs : r ≤ s
      · -- `Fclamp r = F r ≤ F s = μ.real (thickening s A)`
        have hF : F r ≤ F s := by
          have hle : Fclamp r ≤ Fclamp s := hFclamp_mono hrs
          simpa [Fclamp, hrs, le_rfl] using hle
        have hs0 : ¬s ≤ 0 := hs.not_ge
        simpa [Fclamp, hrs, F, hs0] using hF
      · simp [Fclamp, hrs, F, hs.not_ge]
    refine ⟨lt_of_lt_of_le hA0' hmin, lt_of_le_of_lt hmax hslt1⟩

  -- Define the quantile curve `Q(r) = Φ⁻¹(Fclamp(r))` (monotone on `(0,1)`).
  let Q : ℝ → ℝ := fun r => stdNormalQuantile (Fclamp r)
  have hQ_mono : Monotone Q := by
    intro r₁ r₂ hr
    have hF : Fclamp r₁ ≤ Fclamp r₂ := hFclamp_mono hr
    have hr₁ : 0 < Fclamp r₁ ∧ Fclamp r₁ < 1 := hFclamp_range r₁
    have hr₂ : 0 < Fclamp r₂ ∧ Fclamp r₂ < 1 := hFclamp_range r₂
    exact stdNormalQuantile_monotone_on _ _ hr₁.1 hr₁.2 hr₂.1 hr₂.2 hF

  -- Let `g` be the right-continuous Stieltjes function associated to `Q` and `ν` its Stieltjes measure.
  let g : StieltjesFunction ℝ := hQ_mono.stieltjesFunction
  let ν : Measure ℝ := g.measure

  -- Show that `ν` dominates Lebesgue on `Ioc 0 s`, by proving that its RN derivative is ≥ 1 a.e.
  have h_deriv_ge_one :
      ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) s)),
        (1 : ℝ) ≤ (ν.rnDeriv volume x).toReal := by
    -- We prove that `Q` has derivative ≥ 1 a.e. on `(0,s)`, and identify it with `ν.rnDeriv`.
    have hQ_ae :
        ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) s)),
          HasDerivAt Q (ν.rnDeriv volume x).toReal x := by
      have h := hQ_mono.ae_hasDerivAt (f := Q)
      have h' : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) s)),
          HasDerivAt Q ((hQ_mono.stieltjesFunction.measure.rnDeriv volume x).toReal) x :=
        MeasureTheory.ae_restrict_of_ae h
      simpa [g, ν] using h'
    have hF_ae :
        ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) s)),
          ∃ d : ℝ, HasDerivAt Fclamp d x := by
      have h := hFclamp_mono.ae_hasDerivAt (f := Fclamp)
      have h' : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) s)),
          HasDerivAt Fclamp ((hFclamp_mono.stieltjesFunction.measure.rnDeriv volume x).toReal) x :=
        MeasureTheory.ae_restrict_of_ae h
      refine h'.mono ?_
      intro x hx
      exact ⟨_, hx⟩
    have hs_ne : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) s)), x ≠ s := by
      -- the endpoint `{s}` has Lebesgue measure zero
      have hnull : (volume.restrict (Set.Ioc (0 : ℝ) s)) ({s} : Set ℝ) = 0 := by
        have hs_mem : (s : ℝ) ∈ Set.Ioc (0 : ℝ) s := by
          simp [hs]
        have : ({s} : Set ℝ) ∩ Set.Ioc (0 : ℝ) s = ({s} : Set ℝ) := by
          simpa using (Set.singleton_inter_of_mem hs_mem)
        simp
      refine (ae_iff.2 ?_)
      simp
    -- at a.e. `x ∈ (0,s)`: the derivative bound, from the surface-area inequality
    filter_upwards [hQ_ae, hF_ae, ae_restrict_mem measurableSet_Ioc, hs_ne] with x hQx hFx hx hxne
    rcases hFx with ⟨dF, hFderiv⟩
    have hx0 : 0 < x := hx.1
    have hxs : x ≤ s := hx.2
    have hxlt : x < s := lt_of_le_of_ne hxs hxne
    -- On `(0,s)`, `Fclamp x = μ.real (thickening x A)`.
    have hFclamp_x : Fclamp x = μ.real (Metric.thickening x A) := by
      have hxle : x ≤ s := hxs
      have hxnot : ¬x ≤ 0 := not_le_of_gt hx0
      simp [Fclamp, hxle, F, hxnot]
    have hI_le_dF : gaussianIsoProfile (Fclamp x) ≤ dF := by
      -- the surface-area inequality for `thickening x A`
      have h_thick_meas : MeasurableSet (Metric.thickening x A) :=
        Metric.isOpen_thickening.measurableSet
      have hsurf := gaussianSurfaceArea_isoperimetric (n := n) (A := Metric.thickening x A) h_thick_meas
      -- the surface area of `thickening x A` is the liminf of the right difference quotient
      -- of `Fclamp` at `x`
      let l : Filter ℝ := nhdsWithin (0 : ℝ) (Set.Ioi 0)
      have hxpos : 0 < x := hx0
      have h_tendsto :
          Filter.Tendsto
            (fun ε : ℝ => (Fclamp (x + ε) - Fclamp x) / ε)
            l (nhds dF) := by
        have ht := hFderiv.tendsto_slope_zero_right
        simpa [l, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ht
      have h_liminf :
          Filter.liminf (fun ε : ℝ => (((Fclamp (x + ε) - Fclamp x) / ε : ℝ) : EReal)) l =
            (dF : EReal) := by
        have h_tendstoE :
            Filter.Tendsto (fun ε : ℝ => (((Fclamp (x + ε) - Fclamp x) / ε : ℝ) : EReal)) l
              (nhds (dF : EReal)) :=
          (continuous_coe_real_ereal.tendsto dF).comp h_tendsto
        exact h_tendstoE.liminf_eq
      have h_surface_thick :
          gaussianSurfaceArea (n := n) (Metric.thickening x A) =
            Filter.liminf (fun ε : ℝ => (((Fclamp (x + ε) - Fclamp x) / ε : ℝ) : EReal)) l := by
        -- by `thickening_thickening` and the definition of `Fclamp` (eventually `x + ε ≤ s`)
        have hεpos : ∀ᶠ ε in l, 0 < ε := by
          simpa [l, Set.mem_Ioi] using
            (show ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioi 0 from eventually_mem_nhdsWithin)
        have hεle : ∀ᶠ ε in l, x + ε ≤ s := by
          have hsxpos : 0 < s - x := sub_pos.2 hxlt
          have : Set.Iio (s - x) ∈ l :=
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsxpos)
          have h' : ∀ᶠ ε in l, ε < s - x := by
            have : ∀ᶠ ε in l, ε ∈ Set.Iio (s - x) :=
              Filter.eventually_of_mem this (by intro ε hε; exact hε)
            simpa [Set.mem_Iio] using this
          filter_upwards [h'] with ε hε
          linarith
        have hcongr :
            (fun ε : ℝ =>
              ((((μ.real (Metric.thickening ε (Metric.thickening x A)) -
                        μ.real (Metric.thickening x A)) / ε : ℝ) : EReal))) =ᶠ[l]
              fun ε : ℝ => ((((Fclamp (x + ε) - Fclamp x) / ε : ℝ) : EReal)) := by
          filter_upwards [hεpos, hεle] with ε hεpos hεle
          have hxεpos : ¬x + ε ≤ 0 := not_le_of_gt (add_pos hx0 hεpos)
          have hFclamp_x' : μ.real (Metric.thickening x A) = Fclamp x := hFclamp_x.symm
          have hFclamp_xε : Fclamp (x + ε) = μ.real (Metric.thickening (x + ε) A) := by
            simp [Fclamp, F, hεle, hxεpos]
          have hthick :
              Metric.thickening ε (Metric.thickening x A) = Metric.thickening (x + ε) A := by
            -- `thickening ε (thickening x A) = thickening (ε + x) A`
            simpa [add_assoc, add_comm, add_left_comm] using
              (thickening_thickening (E := GaussianSpaceEuc n) (ε := ε) (δ := x) hεpos hx0 A)
          simp [hthick, hFclamp_x', hFclamp_xε, div_eq_mul_inv, sub_eq_add_neg]
        simpa [gaussianSurfaceArea, l] using (Filter.liminf_congr hcongr)
      have : (gaussianIsoProfile (Fclamp x) : EReal) ≤ (dF : EReal) := by
        have hsurf' :
            (gaussianIsoProfile ((gaussianMeasureEuc n).real (Metric.thickening x A)) : EReal) ≤
              gaussianSurfaceArea (n := n) (Metric.thickening x A) := by
          simpa [ge_iff_le] using hsurf
        have hFclamp_xμ : (gaussianMeasureEuc n).real (Metric.thickening x A) = Fclamp x := by
          simpa [μ] using hFclamp_x.symm
        have h1 : (gaussianIsoProfile (Fclamp x) : EReal) ≤ gaussianSurfaceArea (n := n) (Metric.thickening x A) := by
          simpa [hFclamp_xμ] using hsurf'
        simpa [h_surface_thick, h_liminf] using h1
      exact (EReal.coe_le_coe_iff.1 this)
    -- chain rule for `Q = Φ⁻¹ ∘ Fclamp` at `x`
    have hxIoo : Fclamp x ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hFclamp_range x).1, (hFclamp_range x).2⟩
    have hq_deriv : HasDerivAt stdNormalQuantile (gaussianIsoProfile (Fclamp x))⁻¹ (Fclamp x) := by
      have h := stdNormalQuantile_hasDerivAt (p := Fclamp x) hxIoo.1 hxIoo.2
      simpa [gaussianPDF01_eq_stdNormalPDF, gaussianIsoProfile_of_mem_Ioo hxIoo] using h
    have hQchain : HasDerivAt Q ((gaussianIsoProfile (Fclamp x))⁻¹ * dF) x := by
      have hxle : x ≤ s := hxs
      have hQ_def : Q = fun r => stdNormalQuantile (Fclamp r) := rfl
      simpa [Q, hQ_def, Function.comp_def] using (hq_deriv.comp x hFderiv)
    have hQderiv_val : (ν.rnDeriv volume x).toReal = (gaussianIsoProfile (Fclamp x))⁻¹ * dF := by
      exact (hQx.unique hQchain)
    -- Since `gaussianIsoProfile(Fclamp x) ≤ dF` and the denominator is positive, the ratio is
    -- at least `1`.
    have hIpos : 0 < gaussianIsoProfile (Fclamp x) := gaussianIsoProfile_pos hxIoo
    have : (1 : ℝ) ≤ (gaussianIsoProfile (Fclamp x))⁻¹ * dF := by
      have : gaussianIsoProfile (Fclamp x) ≤ dF := hI_le_dF
      have := mul_le_mul_of_nonneg_left this (le_of_lt (inv_pos.2 hIpos))
      simpa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hIpos)] using this
    simpa [hQderiv_val] using this

  -- the RN-derivative bound gives `volume (Ioc 0 s) ≤ ν (Ioc 0 s)`
  have h_vol_le_ν : (volume (Set.Ioc (0 : ℝ) s)) ≤ ν (Set.Ioc (0 : ℝ) s) := by
    -- `volume.withDensity (ν.rnDeriv volume) ≤ ν`
    have hwd_le : volume.withDensity (ν.rnDeriv volume) ≤ ν :=
      MeasureTheory.Measure.withDensity_rnDeriv_le (μ := ν) (ν := volume)
    -- and `volume ≤ volume.withDensity (ν.rnDeriv volume)` on `Ioc 0 s` since the density is ≥ 1 a.e.
    have hden_ge :
        ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) s)), (1 : ENNReal) ≤ ν.rnDeriv volume x := by
      have hlt : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) s)), ν.rnDeriv volume x ≠ ⊤ :=
        (MeasureTheory.ae_restrict_of_ae (Measure.rnDeriv_lt_top ν volume)).mono
          (fun _x hx => (ne_of_lt hx))
      filter_upwards [h_deriv_ge_one, hlt] with x hx1 hxlt
      have : (ENNReal.ofReal (1 : ℝ)) ≤ ν.rnDeriv volume x :=
        (ENNReal.ofReal_le_iff_le_toReal hxlt).2 hx1
      simpa using this
    have hvol_le_wd :
        volume (Set.Ioc (0 : ℝ) s) ≤ (volume.withDensity (ν.rnDeriv volume)) (Set.Ioc (0 : ℝ) s) := by
      have hlin :
          (∫⁻ _x : ℝ, (1 : ENNReal) ∂(volume.restrict (Set.Ioc (0 : ℝ) s))) ≤
            ∫⁻ x : ℝ, ν.rnDeriv volume x ∂(volume.restrict (Set.Ioc (0 : ℝ) s)) :=
        MeasureTheory.lintegral_mono_ae hden_ge
      simpa [MeasureTheory.withDensity_apply, MeasureTheory.lintegral_const, one_mul, measurableSet_Ioc,
        Measure.restrict_univ] using hlin
    exact le_trans hvol_le_wd (hwd_le (Set.Ioc (0 : ℝ) s))

  -- Convert the measure inequality into a lower bound on `Q s - Q 0`.
  have hs_vol : volume (Set.Ioc (0 : ℝ) s) = ENNReal.ofReal s := by
    simp [Real.volume_Ioc]
  have hQ0 : Q 0 = stdNormalQuantile (μ.real A) := by
    have h0 : (0 : ℝ) ≤ 0 := le_rfl
    have h0s : 0 ≤ s := le_of_lt hs
    simp [Q, Fclamp, F, h0s]
  have hQs : Q s = stdNormalQuantile (μ.real (Metric.thickening s A)) := by
    simp [Q, Fclamp, F, hs.not_ge]

  have hQ_ge : stdNormalQuantile (μ.real (Metric.thickening s A)) - stdNormalQuantile (μ.real A) ≥ s := by
    -- `ν (Ioc 0 s) = g s - g 0` and `volume (Ioc 0 s) ≤ ν (Ioc 0 s)` give `s ≤ g s - g 0`
    have hmeasure : ν (Set.Ioc (0 : ℝ) s) = ENNReal.ofReal (g s - g 0) := by
      simp [ν]
    have hmono_g : g 0 ≤ g s := g.mono (by exact le_of_lt hs)
    have hnonneg : 0 ≤ g s - g 0 := sub_nonneg.2 hmono_g
    have h_ofReal : ENNReal.ofReal s ≤ ENNReal.ofReal (g s - g 0) := by
      simpa [hs_vol, hmeasure] using h_vol_le_ν
    have hs_le : s ≤ g s - g 0 := (ENNReal.ofReal_le_ofReal_iff hnonneg).1 h_ofReal
    -- Identify `g s` with `Q s` since `Q` is constant to the right of `s` by construction.
    have hgs : g s = Q s := by
      -- `g s = rightLim Q s`
      have hg_def : g s = Function.rightLim Q s := by
        simpa [g] using (Monotone.stieltjesFunction_eq (hf := hQ_mono) s)
      -- `Q` is constant on `Ici s`
      have hcont : ContinuousWithinAt Q (Set.Ici s) s := by
        have hc : ContinuousWithinAt (fun _ : ℝ => Q s) (Set.Ici s) s := continuousWithinAt_const
        refine hc.congr ?_ rfl
        intro y hy
        have hy' : s ≤ y := by simpa using hy
        rcases lt_or_eq_of_le hy' with hlt | rfl
        · have hys : ¬y ≤ s := not_le_of_gt hlt
          simp [Q, Fclamp, F, hys]
        · simp
      have : Function.rightLim Q s = Q s := (ContinuousWithinAt.rightLim_eq hcont)
      simpa [hg_def] using this
    -- `Q 0 ≤ rightLim Q 0 = g 0`
    have hQ0_le_g0 : Q 0 ≤ g 0 := by
      have : Q 0 ≤ Function.rightLim Q 0 := hQ_mono.le_rightLim (x := (0 : ℝ)) (y := (0 : ℝ)) le_rfl
      simpa [g] using (this.trans_eq (Monotone.stieltjesFunction_eq (hf := hQ_mono) 0).symm)
    have : s ≤ Q s - Q 0 := by
      have hs_le' : s ≤ Q s - g 0 := by
        linarith [hs_le, hgs]
      have hsub_le : Q s - g 0 ≤ Q s - Q 0 := by
        linarith [hQ0_le_g0]
      exact le_trans hs_le' hsub_le
    linarith [this, hQ0, hQs]

  -- apply Φ to the quantile inequality
  have hspec : stdNormalCDF (stdNormalQuantile (μ.real (Metric.thickening s A))) = μ.real (Metric.thickening s A) := by
    exact stdNormalQuantile_spec (μ.real (Metric.thickening s A)) hspos hslt1
  have hspec0 : stdNormalCDF (stdNormalQuantile (μ.real A)) = μ.real A := by
    exact stdNormalQuantile_spec (μ.real A) hA0' hA1'
  have hmonoCDF : stdNormalCDF (stdNormalQuantile (μ.real A) + s) ≤ μ.real (Metric.thickening s A) := by
    have : stdNormalQuantile (μ.real A) + s ≤ stdNormalQuantile (μ.real (Metric.thickening s A)) := by
      linarith [hQ_ge]
    have := stdNormalCDF_strictMono.monotone this
    simpa [hspec] using this
  simpa [ge_iff_le] using hmonoCDF

/-- **Gaussian thickening bound in the coordinate metric.**

For a measurable set with Gaussian measure in `(0,1)`, the measure of its
`Metric.thickening s` is at least `Φ(Φ⁻¹(μ(A)) + s)` for `s > 0`.
The proof transfers `A` through `euclideanToCoord`, applies
`gaussian_isoperimetric_inequality_euc`, and uses `‖x‖∞ ≤ ‖x‖₂`: the preimage
of the Euclidean thickening lies inside the coordinate-metric thickening.
-/
lemma halfspaces_minimize_thickening
    {n : ℕ} (A : Set (Fin n → ℝ)) (s : ℝ) (hs : 0 < s) (hA_meas : MeasurableSet A)
    (hA0 : 0 < (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).real A)
    (hA1 : (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).real A < 1) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    μn.real (Metric.thickening s A) ≥ stdNormalCDF (stdNormalQuantile (μn.real A) + s) := by
  intro μn
  classical
  -- Transfer to `GaussianSpaceEuc n` (the L2 metric space) via the measurable equivalence
  -- `euclideanToCoord n : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n`.
  let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
  let A' : Set (GaussianSpaceEuc n) := (e : (Fin n → ℝ) → GaussianSpaceEuc n) '' A

  have hA'meas : MeasurableSet A' := (MeasurableEquiv.measurableSet_image e).2 hA_meas
  have hμmap : gaussianMeasureEuc n = μn.map e := by
    -- `gaussianMeasureEuc n` is the pushforward of `coordinateGaussian n`, which is `μn` by
    -- definition.
    simpa [μn, coordinateGaussian, e] using (gaussianMeasureEuc_eq_map n)

  have hμA' : (gaussianMeasureEuc n).real A' = μn.real A := by
    have : (gaussianMeasureEuc n) A' = μn A := by
      have hm : Measurable (e : (Fin n → ℝ) → GaussianSpaceEuc n) := e.measurable
      simp [hμmap, A', MeasureTheory.Measure.map_apply hm hA'meas, e.preimage_image]
    simp [MeasureTheory.Measure.real, this]

  -- the pullback of the L2-thickening is contained in the sup-thickening
  -- (since `‖·‖∞ ≤ ‖·‖₂`).
  have hpre :
      (e : (Fin n → ℝ) → GaussianSpaceEuc n) ⁻¹' (Metric.thickening s A') ⊆ Metric.thickening s A := by
    intro x hx
    have hx' : (e : (Fin n → ℝ) → GaussianSpaceEuc n) x ∈ Metric.thickening s A' := hx
    rcases Metric.mem_thickening_iff.mp hx' with ⟨z, hzA', hxz⟩
    rcases hzA' with ⟨a, haA, rfl⟩
    have hdist_le : dist x a ≤ dist (e x) (e a) := by
      have hnorm_le : ‖x - a‖ ≤ ‖e x - e a‖ := by
        simpa [e, euclideanToCoord] using (norm_ofLp_le_norm (n := n) (x := (e x - e a)))
      simpa [dist_eq_norm] using hnorm_le
    have hx_lt : dist x a < s := lt_of_le_of_lt hdist_le hxz
    exact Metric.mem_thickening_iff.mpr ⟨a, haA, hx_lt⟩

  -- Rewrite the L2 thickening measure as a preimage under `e`, then use monotonicity and apply
  -- `gaussian_isoperimetric_inequality_euc`.
  have hthick_meas : MeasurableSet (Metric.thickening s A') := Metric.isOpen_thickening.measurableSet
  have hμthick : (gaussianMeasureEuc n).real (Metric.thickening s A') =
      μn.real ((e : (Fin n → ℝ) → GaussianSpaceEuc n) ⁻¹' (Metric.thickening s A')) := by
    have : (gaussianMeasureEuc n) (Metric.thickening s A') =
        μn ((e : (Fin n → ℝ) → GaussianSpaceEuc n) ⁻¹' (Metric.thickening s A')) := by
      have hm : Measurable (e : (Fin n → ℝ) → GaussianSpaceEuc n) := e.measurable
      simp [hμmap, MeasureTheory.Measure.map_apply hm hthick_meas]
    simp [MeasureTheory.Measure.real, this]

  have hmono :
      (gaussianMeasureEuc n).real (Metric.thickening s A') ≤ μn.real (Metric.thickening s A) := by
    have hle :
        μn.real ((e : (Fin n → ℝ) → GaussianSpaceEuc n) ⁻¹' (Metric.thickening s A')) ≤
          μn.real (Metric.thickening s A) :=
      MeasureTheory.measureReal_mono hpre (MeasureTheory.measure_ne_top _ _)
    simpa [hμthick] using hle

  have hA0' : 0 < (gaussianMeasureEuc n).real A' := by simpa [hμA'] using hA0
  have hA1' : (gaussianMeasureEuc n).real A' < 1 := by simpa [hμA'] using hA1
  have hiso :
      (gaussianMeasureEuc n).real (Metric.thickening s A') ≥
        stdNormalCDF (stdNormalQuantile ((gaussianMeasureEuc n).real A') + s) := by
    simpa using (gaussian_isoperimetric_inequality_euc (n := n) (A := A') (s := s) hs hA0' hA1')

  -- Combine: `μn(thickening s A)` ≥ `μ(thickening s A')` ≥ Φ(Φ⁻¹(μ A') + s) = Φ(Φ⁻¹(μn A) + s).
  have : μn.real (Metric.thickening s A) ≥
      stdNormalCDF (stdNormalQuantile ((gaussianMeasureEuc n).real A') + s) := by
    have h1 : (gaussianMeasureEuc n).real (Metric.thickening s A') ≤ μn.real (Metric.thickening s A) := hmono
    exact le_trans hiso h1
  simpa [hμA'] using this

/-- **Gaussian isoperimetric inequality** (coordinate metric). For measurable `A ⊆ ℝⁿ` with
`γₙ(A) > 0` and `s > 0`,
  `γₙ(A_s) ≥ Φ(Φ⁻¹(γₙ(A)) + s)`,
where `A_s = Metric.thickening s A` for the sup metric on `Fin n → ℝ`. The bound is attained by the
coordinate half-spaces `{x | x₀ ≤ t}`.

The case `γₙ(A) = 1` follows from `A ⊆ A_s` (with the convention `Φ⁻¹(1) = 0`); the case
`0 < γₙ(A) < 1` is `halfspaces_minimize_thickening`.

**References**:
- C. Borell, "The Brunn-Minkowski inequality in Gauss space" (1975)
- A. Ehrhard, "Symétrisation dans l'espace de Gauss" (1983)
- S. Bobkov, "An isoperimetric inequality on the discrete cube" (1997)
- M. Ledoux, "Isoperimetry and Gaussian analysis" (1994)
-/
lemma gaussian_isoperimetric_inequality {n : ℕ} (A : Set (Fin n → ℝ)) (s : ℝ)
    (hs : 0 < s) (hA_meas : MeasurableSet A)
    (hA_pos : 0 < (MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).real A) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    μn.real (Metric.thickening s A) ≥ stdNormalCDF (stdNormalQuantile (μn.real A) + s) := by
  intro μn

  let a := μn.real A
  have ha_nonneg : 0 ≤ a := MeasureTheory.measureReal_nonneg
  have ha_le_one : a ≤ 1 := MeasureTheory.measureReal_le_one

  by_cases ha_zero : a = 0
  · -- a = 0 contradicts `hA_pos`
    simp only [a] at ha_zero
    exact absurd ha_zero (ne_of_gt hA_pos)
  · by_cases ha_one : a = 1
    · -- a = 1
      simp only [a] at ha_one
      -- `stdNormalQuantile 1 = 0` (the quantile is `0` outside `(0,1)`)
      have hq : stdNormalQuantile 1 = 0 := by
        unfold stdNormalQuantile
        simp only [lt_irrefl, and_false, dite_false]
      rw [ha_one, hq, zero_add]
      -- Since A has full measure, thickening s A ⊇ A has measure ≥ 1 ≥ stdNormalCDF s
      have h3 : A ⊆ Metric.thickening s A := Metric.self_subset_thickening hs A
      have h4 : μn.real (Metric.thickening s A) ≥ μn.real A := by
        apply MeasureTheory.measureReal_mono h3 (MeasureTheory.measure_ne_top _ _)
      have h5 : stdNormalCDF s ≤ 1 := stdNormalCDF_le_one s
      calc μn.real (Metric.thickening s A) ≥ μn.real A := h4
        _ = 1 := ha_one
        _ ≥ stdNormalCDF s := h5
    · -- 0 < a < 1
      have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha_zero)
      have ha_lt_one : a < 1 := lt_of_le_of_ne ha_le_one ha_one

      have h_thickening := thickening_from_noise_stability A hA_meas s hs

      have hA0' :
          0 < (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).real A := by
        simpa [μn, a] using ha_pos
      have hA1' :
          (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).real A < 1 := by
        simpa [μn, a] using ha_lt_one
      exact halfspaces_minimize_thickening (n := n) A s hs hA_meas hA0' hA1'

/-- Gaussian isoperimetric inequality for sets of measure at least `1/2`: if `s > 0` and
`γₙ(A) ≥ 1/2`, then `γₙ(A_s) ≥ Φ(s)` (coordinate metric). This is the form used for the Borell
tail bound.

The hypothesis `s > 0` is needed because `Metric.thickening s A = ∅` when `s ≤ 0`. The proof
applies `gaussian_isoperimetric_inequality` and uses `Φ⁻¹(γₙ(A)) ≥ Φ⁻¹(1/2) = 0`. -/
lemma gaussian_isoperimetric_halfspace {n : ℕ} (A : Set (Fin n → ℝ)) (s : ℝ)
    (hs : 0 < s) (hA_meas : MeasurableSet A)
    (hA : (1 / 2 : ENNReal) ≤
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) A) :
    (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
        (Metric.thickening s A)).toReal ≥ stdNormalCDF s := by
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  have hμn_prob : MeasureTheory.IsProbabilityMeasure μn := inferInstance
  have hA_real : (1 / 2 : ℝ) ≤ μn.real A := by
    have h_finite : μn A ≠ ⊤ := MeasureTheory.measure_ne_top μn A
    rw [MeasureTheory.Measure.real]
    have h1 : (1 / 2 : ENNReal).toReal = (1 / 2 : ℝ) := by norm_num
    rw [← h1]
    exact (ENNReal.toReal_le_toReal (by norm_num) h_finite).mpr hA

  have hA_pos : 0 < μn.real A := by
    calc 0 < 1/2 := by norm_num
      _ ≤ μn.real A := hA_real

  have hA_le_one : μn.real A ≤ 1 := MeasureTheory.measureReal_le_one

  have hA_lt_one_or_eq : μn.real A < 1 ∨ μn.real A = 1 := lt_or_eq_of_le hA_le_one

  -- Φ⁻¹(1/2) = 0 by symmetry
  have h_quantile_half : stdNormalQuantile (1/2) = 0 := by
    have h_spec : stdNormalCDF (stdNormalQuantile (1/2)) = 1/2 :=
      stdNormalQuantile_spec (1/2) (by norm_num) (by norm_num)
    have h_cdf_zero : stdNormalCDF 0 = 1/2 := stdNormalCDF_zero
    exact stdNormalCDF_injective (h_spec.trans h_cdf_zero.symm)

  have h_isoperimetric :
      μn.real (Metric.thickening s A) ≥ stdNormalCDF (stdNormalQuantile (μn.real A) + s) :=
    gaussian_isoperimetric_inequality A s hs hA_meas hA_pos

  -- Since μ(A) ≥ 1/2 and Φ⁻¹ is monotone, Φ⁻¹(μ(A)) ≥ Φ⁻¹(1/2) = 0
  have h_quantile_nonneg : 0 ≤ stdNormalQuantile (μn.real A) := by
    cases hA_lt_one_or_eq with
    | inl hA_lt =>
      have h_half_mem : (1/2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
      have h_A_mem : μn.real A ∈ Set.Ioo 0 1 := ⟨hA_pos, hA_lt⟩
      have h_mono := stdNormalQuantile_monotone_on (1/2) (μn.real A)
          (by norm_num) (by norm_num) hA_pos hA_lt hA_real
      rw [h_quantile_half] at h_mono
      exact h_mono
    | inr hA_eq =>
      -- μ(A) = 1: the quantile is 0 outside (0,1)
      simp only [stdNormalQuantile, hA_eq, lt_irrefl, and_false, ↓reduceDIte, le_refl]

  -- Φ⁻¹(μ(A)) + s ≥ s, so Φ(Φ⁻¹(μ(A)) + s) ≥ Φ(s) by monotonicity
  have h_arg_ge : stdNormalQuantile (μn.real A) + s ≥ s := by linarith

  have h_cdf_mono : stdNormalCDF (stdNormalQuantile (μn.real A) + s) ≥ stdNormalCDF s :=
    stdNormalCDF_strictMono.monotone h_arg_ge

  calc (μn (Metric.thickening s A)).toReal
      = μn.real (Metric.thickening s A) := rfl
    _ ≥ stdNormalCDF (stdNormalQuantile (μn.real A) + s) := h_isoperimetric
    _ ≥ stdNormalCDF s := h_cdf_mono

end Gaussian
