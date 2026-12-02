import Gaussian.RobustBorell.Epigraph.PerLevelL2FromSymmDiff
import Gaussian.RobustBorell.Epigraph.LevelSetMeasurability
import Gaussian.Perimeter.Coarea.LayerCake
import Gaussian.OU.Range
import Gaussian.RobustBorell.NearOpt.Defs
import Gaussian.Borell.Common
import Gaussian.OU.Measurable

/-!
# Integrated per-level `L²` bounds from symmetric differences

The integrated per-level smoothed `L²` error is controlled by the symmetric-difference integral:
for a halfspace `B`,

`∫₀¹ ‖P_t 1_{f>u} - P_t 1_B‖₂ du ≤ √(∫₀¹ γ({f>u} △ B) du)`,

and, for `[0,1]`-valued `f` and `g`,

`∫₀¹ ‖P_t 1_{f>u} - P_t 1_{g>u}‖₂ du ≤ √‖f - g‖₁`.

The proofs combine the bound `‖P_t 1_A - P_t 1_B‖₂² ≤ γ(A △ B)` with `(∫ h)² ≤ ∫ h²` on the
probability space `((0,1], du)`; the second also uses the layer-cake identity
`‖f - g‖₁ = ∫₀¹ γ({f>u} △ {g>u}) du`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- The Gaussian probability measure on `Fin n → ℝ`. -/
local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

lemma gaussianMeasure'_nonneg (A : Set (Fin n → ℝ)) : 0 ≤ gaussianMeasure' n A := by
  simp [gaussianMeasure']

lemma gaussianMeasure'_le_one (A : Set (Fin n → ℝ)) : gaussianMeasure' n A ≤ 1 := by
  classical
  have : MeasureTheory.IsProbabilityMeasure (γn) := by infer_instance
  have hle : γn A ≤ (1 : ENNReal) := by
    simpa using (measure_mono (Set.subset_univ A) : γn A ≤ γn Set.univ)
  have hA_ne : γn A ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt hle (by simp)
  have h1_ne : (1 : ENNReal) ≠ ⊤ := by simp
  have htoReal : (γn A).toReal ≤ ((1 : ENNReal)).toReal := by
    exact (ENNReal.toReal_le_toReal hA_ne h1_ne).2 hle
  simpa [gaussianMeasure'] using htoReal

/--
Integrated per-level smoothed `L²` bound from a symmetric-difference integral bound.

`∫₀¹ l2Dist(P_t 1_{f>u}, P_t 1_B) du ≤ sqrt(∫₀¹ γ({f>u} △ B) du)`.
-/
theorem integral_perlevel_l2Dist_le_sqrt_integral_symmDiff
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (a : Fin n → ℝ) (b : ℝ)
    (t : ℝ) (ht : 0 ≤ t)
    (hg_meas :
      Measurable fun u : ℝ =>
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))))
    (hsymm_meas :
      Measurable fun u : ℝ =>
        gaussianMeasure' n
          (symmDiff
            (superlevelSet (n := n) f u)
            ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))))) ≤
      Real.sqrt
        (∫ u in Set.Ioc (0 : ℝ) 1,
          gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) ({x | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) := by
  classical
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨by simp [μ]⟩

  let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  have hB_meas : MeasurableSet B := measurableSet_halfspace_ge' (n := n) a b

  let g : ℝ → ℝ :=
    fun u =>
      l2Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) f u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))

  have hg_meas' : Measurable g := by
    simpa [g, B] using hg_meas

  have hsymm_meas' :
      Measurable fun u : ℝ => gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) := by
    simpa [B] using hsymm_meas

  have hg_abs_le : ∀ u : ℝ, |g u| ≤ 1 := by
    intro u
    -- A direct bound: `g u = ‖P_t 1_{f>u} - P_t 1_B‖₂ ≤ 1` since both functions are `[0,1]`-valued.
    have hAu_meas : MeasurableSet (superlevelSet (n := n) f u) :=
      measurableSet_superlevelSet (n := n) hf_meas u
    have hIndA_meas : Measurable (gaussianIndicator (n := n) (superlevelSet (n := n) f u)) := by
      classical
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite hAu_meas measurable_const measurable_const
    have hIndB_meas : Measurable (gaussianIndicator (n := n) B) := by
      classical
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite hB_meas measurable_const measurable_const
    have hPtA_meas :
        Measurable (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) f u))) :=
      measurable_ornsteinUhlenbeck' (n := n) t _ hIndA_meas
    have hPtB_meas :
        Measurable (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) :=
      measurable_ornsteinUhlenbeck' (n := n) t _ hIndB_meas
    have hPtA01 :
        ∀ x,
          0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) f u)) x ∧
            ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) f u)) x ≤ 1 := by
      intro x
      simpa using
        ornsteinUhlenbeck'_range_01 (n := n)
          (f := gaussianIndicator (n := n) (superlevelSet (n := n) f u))
          (hf := fun y => setIndicator'_bounded (superlevelSet (n := n) f u) y) t x
    have hPtB01 :
        ∀ x,
          0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x ∧
            ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x ≤ 1 := by
      intro x
      simpa using
        ornsteinUhlenbeck'_range_01 (n := n) (f := gaussianIndicator (n := n) B)
          (hf := fun y => setIndicator'_bounded B y) t x
    have hle : g u ≤ 1 := by
      simpa [g, l2Dist] using
        gaussianL2Distance'_le_one_of_range01 (n := n)
          (g := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) f u)))
          (h := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))
          (hg01 := hPtA01) (hh01 := hPtB01) hPtA_meas hPtB_meas
    have hnonneg : 0 ≤ g u := by
      simp [g, l2Dist, gaussianL2Distance']
    simpa [abs_of_nonneg hnonneg] using hle

  -- `(∫ g)² ≤ ∫ g²` on a probability space.
  have hcs :
      (∫ u, g u ∂μ) ^ 2 ≤ ∫ u, (g u) ^ 2 ∂μ :=
    sq_integral_le_integral_sq_of_abs_le_one (μ := μ) (f := g) hg_meas' hg_abs_le

  -- Bound `∫ g²` by the symmetric-difference integral.
  have hg2_int : MeasureTheory.Integrable (fun u : ℝ => (g u) ^ 2) μ := by
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · exact (hg_meas'.pow_const 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro u
      have hle : |g u| ≤ 1 := hg_abs_le u
      have h0 : 0 ≤ (g u) ^ 2 := by positivity
      have : (g u) ^ 2 ≤ 1 := by
        have habs : |g u| ≤ |(1 : ℝ)| := by
          simpa using hle
        have hs : (g u) ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq).2 habs
        simpa [pow_two] using hs
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using this

  have hsymm_int :
      MeasureTheory.Integrable
        (fun u : ℝ => gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B)) μ := by
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · exact hsymm_meas'.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro u
      have h0 :
          0 ≤ gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) :=
        gaussianMeasure'_nonneg (n := n) _
      have h1 :
          gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) ≤ 1 :=
        gaussianMeasure'_le_one (n := n) _
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1

  have hsq_int :
      (∫ u, (g u) ^ 2 ∂μ) ≤
        ∫ u, gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) ∂μ := by
    refine MeasureTheory.integral_mono hg2_int hsymm_int ?_
    intro u
    have hAu_meas : MeasurableSet (superlevelSet (n := n) f u) :=
      measurableSet_superlevelSet (n := n) hf_meas u
    have hsq :
        (gaussianL2Distance' n
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) f u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B))) ^ 2 ≤
          gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) :=
      gaussianL2Distance'_sq_ornsteinUhlenbeck'_gaussianIndicator_le_gaussianMeasure_symmDiff
        (n := n) (A := superlevelSet (n := n) f u) (B := B) hAu_meas hB_meas t ht
    simpa [g, l2Dist] using hsq

  have hcomb :
      (∫ u, g u ∂μ) ^ 2 ≤ ∫ u, gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) ∂μ :=
    le_trans hcs hsq_int

  have hI0 : 0 ≤ ∫ u, g u ∂μ := by
    refine MeasureTheory.integral_nonneg ?_
    intro u
    have : 0 ≤ g u := by
      simp [g, l2Dist, gaussianL2Distance']
    exact this

  have hfinal :
      ∫ u, g u ∂μ ≤ Real.sqrt (∫ u, gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) ∂μ) := by
    have := Real.sqrt_le_sqrt hcomb
    -- `sqrt((∫ g)^2) = ∫ g` since `∫ g ≥ 0`.
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hI0] using this

  simpa [μ, g, B] using hfinal

/-!
## Integrated per-level `L²` from the `L¹` distance between two functions

The two-function version: the comparison sets are the superlevel sets `{g > u}` of a second
`[0,1]`-valued function `g`, so the threshold may vary with `u` (for instance when `g` is a
CDF-of-affine function, whose superlevel sets are parallel halfspaces).
-/

/-- For measurable `[0,1]`-valued `f`, `g` and `t ≥ 0`,
`∫₀¹ ‖P_t 1_{f>u} - P_t 1_{g>u}‖₂ du ≤ √‖f - g‖₁`. -/
theorem integral_perlevel_l2Dist_le_sqrt_gaussianL1Distance
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ u in Set.Ioc (0 : ℝ) 1,
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (superlevelSet (n := n) g u)))) ≤
      Real.sqrt (gaussianL1Distance' n f g) := by
  classical
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨by simp [μ]⟩

  let A : ℝ → Set (Fin n → ℝ) := fun u => superlevelSet (n := n) f u
  let B : ℝ → Set (Fin n → ℝ) := fun u => superlevelSet (n := n) g u
  let gfun : ℝ → ℝ :=
    fun u =>
      l2Dist
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (A u)))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (B u)))

  have hg_meas_u : Measurable gfun := by
    simpa [gfun, A, B] using
      measurable_perlevel_l2Dist_superlevelSet_superlevelSet (n := n) (f := f) (g := g) hf_meas hg_meas t

  have hsymm_meas_u :
      Measurable fun u : ℝ => gaussianMeasure' n (symmDiff (A u) (B u)) := by
    simpa [A, B] using
      measurable_perlevel_gaussianMeasure'_symmDiff_superlevelSet_superlevelSet (n := n) (f := f) (g := g) hf_meas hg_meas

  have hg_abs_le : ∀ u : ℝ, |gfun u| ≤ 1 := by
    intro u
    have hAu_meas : MeasurableSet (A u) := measurableSet_superlevelSet (n := n) hf_meas u
    have hBu_meas : MeasurableSet (B u) := measurableSet_superlevelSet (n := n) hg_meas u
    have hIndA_meas : Measurable (gaussianIndicator (n := n) (A u)) := by
      classical
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite hAu_meas measurable_const measurable_const
    have hIndB_meas : Measurable (gaussianIndicator (n := n) (B u)) := by
      classical
      unfold gaussianIndicator setIndicator'
      exact Measurable.ite hBu_meas measurable_const measurable_const
    have hPtA_meas :
        Measurable (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (A u))) :=
      measurable_ornsteinUhlenbeck' (n := n) t _ hIndA_meas
    have hPtB_meas :
        Measurable (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (B u))) :=
      measurable_ornsteinUhlenbeck' (n := n) t _ hIndB_meas
    have hPtA01 :
        ∀ x,
          0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (A u)) x ∧
            ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (A u)) x ≤ 1 := by
      intro x
      simpa [A] using
        ornsteinUhlenbeck'_range_01 (n := n) (t := t)
          (f := gaussianIndicator (n := n) (A u))
          (hf := fun y => setIndicator'_bounded (A u) y) x
    have hPtB01 :
        ∀ x,
          0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (B u)) x ∧
            ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (B u)) x ≤ 1 := by
      intro x
      simpa [B] using
        ornsteinUhlenbeck'_range_01 (n := n) (t := t)
          (f := gaussianIndicator (n := n) (B u))
          (hf := fun y => setIndicator'_bounded (B u) y) x
    have hle : gfun u ≤ 1 := by
      simpa [gfun, l2Dist] using
        gaussianL2Distance'_le_one_of_range01 (n := n)
          (g := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (A u)))
          (h := ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (B u)))
          (hg01 := hPtA01) (hh01 := hPtB01) hPtA_meas hPtB_meas
    have hnonneg : 0 ≤ gfun u := by
      simp [gfun, l2Dist, gaussianL2Distance']
    simpa [abs_of_nonneg hnonneg] using hle

  have hcs :
      (∫ u, gfun u ∂μ) ^ 2 ≤ ∫ u, (gfun u) ^ 2 ∂μ :=
    sq_integral_le_integral_sq_of_abs_le_one (μ := μ) (f := gfun) hg_meas_u hg_abs_le

  have hg2_int : MeasureTheory.Integrable (fun u : ℝ => (gfun u) ^ 2) μ := by
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · exact (hg_meas_u.pow_const 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro u
      have hle : |gfun u| ≤ 1 := hg_abs_le u
      have h0 : 0 ≤ (gfun u) ^ 2 := by positivity
      have : (gfun u) ^ 2 ≤ 1 := by
        have habs : |gfun u| ≤ |(1 : ℝ)| := by simpa using hle
        have hs : (gfun u) ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq).2 habs
        simpa [pow_two] using hs
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using this

  have hsymm_int :
      MeasureTheory.Integrable (fun u : ℝ => gaussianMeasure' n (symmDiff (A u) (B u))) μ := by
    refine MeasureTheory.Integrable.of_bound (C := (1 : ℝ)) ?_ ?_
    · exact hsymm_meas_u.aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      intro u
      have h0 : 0 ≤ gaussianMeasure' n (symmDiff (A u) (B u)) := by
        simp [gaussianMeasure']
      have h1 : gaussianMeasure' n (symmDiff (A u) (B u)) ≤ 1 := gaussianMeasure'_le_one (n := n) _
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using h1

  have hsq_int :
      (∫ u, (gfun u) ^ 2 ∂μ) ≤ ∫ u, gaussianMeasure' n (symmDiff (A u) (B u)) ∂μ := by
    refine MeasureTheory.integral_mono hg2_int hsymm_int ?_
    intro u
    have hAu_meas : MeasurableSet (A u) := measurableSet_superlevelSet (n := n) hf_meas u
    have hBu_meas : MeasurableSet (B u) := measurableSet_superlevelSet (n := n) hg_meas u
    have hsq :
        (gaussianL2Distance' n
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (A u)))
            (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) (B u)))) ^ 2 ≤
          gaussianMeasure' n (symmDiff (A u) (B u)) :=
      gaussianL2Distance'_sq_ornsteinUhlenbeck'_gaussianIndicator_le_gaussianMeasure_symmDiff
        (n := n) (A := A u) (B := B u) hAu_meas hBu_meas t ht
    simpa [gfun, l2Dist] using hsq

  have hcomb :
      (∫ u, gfun u ∂μ) ^ 2 ≤ ∫ u, gaussianMeasure' n (symmDiff (A u) (B u)) ∂μ :=
    le_trans hcs hsq_int

  have hI0 : 0 ≤ ∫ u, gfun u ∂μ := by
    refine MeasureTheory.integral_nonneg ?_
    intro u
    have : 0 ≤ gfun u := by simp [gfun, l2Dist, gaussianL2Distance']
    exact this

  have hfinal :
      (∫ u, gfun u ∂μ) ≤ Real.sqrt (∫ u, gaussianMeasure' n (symmDiff (A u) (B u)) ∂μ) := by
    have := Real.sqrt_le_sqrt hcomb
    -- `sqrt((∫ g)^2) = ∫ g` since `∫ g ≥ 0`.
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hI0] using this

  have hlayer :
      gaussianL1Distance' n f g =
        ∫ u, gaussianMeasure' n (symmDiff (A u) (B u)) ∂μ := by
    -- Layer-cake identity for two functions.
    have hEq :=
      gaussianL1Distance'_eq_integral_superlevel_symmDiff (n := n)
        (f := f) (g := g) hf_meas hg_meas hf01 hg01
    simpa [μ, A, B] using hEq

  have hμ_form :
      (∫ u in Set.Ioc (0 : ℝ) 1, gfun u) ≤ Real.sqrt (gaussianL1Distance' n f g) := by
    simpa [μ, hlayer, gfun] using hfinal
  simpa [gfun, A, B, μ] using hμ_form

end

end Gaussian.RobustBorell
