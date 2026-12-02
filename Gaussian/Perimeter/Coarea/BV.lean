import Gaussian.Perimeter.Coarea.Superlevel
import Gaussian.Perimeter.GaussGreenSmooth
import Gaussian.Perimeter.VariationBounds
import Gaussian.Perimeter.VariationMeasure

/-!
# Gaussian BV coarea inequality

For a measurable `f : ℝⁿ → [0,1]`, we show that the Gaussian BV-variation of `f` is bounded by the
integral (in the level parameter `u`) of the Gaussian perimeters of the superlevel sets
`{x | u < f x}`:

`Var_γ(f) ≤ ∫₀¹ Per_γ({f>u}) du`.

The proof uses the layer-cake identity of `Gaussian.Perimeter.Coarea.Superlevel` and the
definition of `gaussianPerimeter'` as the BV-variation of an indicator. No reduced-boundary
machinery is used, and the reverse inequality is not proved here.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

/-- Lebesgue measure restricted to the level interval `(0, 1]`. -/
abbrev ν01 : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)

/-! ## Integrability of divergences of test fields -/

lemma continuous_divergence'_of_contDiff
    (Φ : Rn(n) → Rn(n)) (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (fun x : Rn(n) => divergence' (n := n) Φ x) := by
  classical
  -- Each summand `x ↦ (fderiv Φ x (eᵢ)) i` is continuous.
  have hfd : Continuous (fun x : Rn(n) => fderiv ℝ Φ x) :=
    hΦ.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)
  have hterm :
      ∀ i : Fin n,
        Continuous fun x : Rn(n) => (fderiv ℝ Φ x (Pi.single i 1)) i := by
    intro i
    have hev :
        Continuous fun L : (Rn(n) →L[ℝ] Rn(n)) => L (Pi.single i 1) := by
      refine continuous_pi ?_
      intro j
      exact (continuous_apply j).comp
        ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single i 1)).continuous)
    have hcoord : Continuous fun v : Rn(n) => v i := continuous_apply i
    exact hcoord.comp (hev.comp hfd)
  have hsum : Continuous fun x : Rn(n) => ∑ i : Fin n, (fderiv ℝ Φ x (Pi.single i 1)) i := by
    simpa [divergence'] using (continuous_finsetSum _ (fun i _ => hterm i))
  simpa [divergence'] using hsum

lemma integrable_divergence'_testField (φ : TestField n) :
    MeasureTheory.Integrable (fun x : Rn(n) => divergence' (n := n) φ.field x) (gaussianPi n) := by
  -- `divergence' φ` is continuous and compactly supported, hence integrable against `gaussianPi`.
  have hcont : Continuous (fun x : Rn(n) => divergence' (n := n) φ.field x) :=
    continuous_divergence'_of_contDiff (n := n) (Φ := φ.field) φ.contDiff'
  have hcs : HasCompactSupport (fun x : Rn(n) => divergence' (n := n) φ.field x) := by
    classical
    have hfield_cs : HasCompactSupport φ.field := φ.hasCompactSupport'
    have hfd_cs : HasCompactSupport (fun x : Rn(n) => fderiv ℝ φ.field x) :=
      hfield_cs.fderiv (𝕜 := ℝ) (E := Rn(n)) (F := Rn(n))
    have hterm_cs :
        ∀ i : Fin n,
          HasCompactSupport (fun x : Rn(n) => (fderiv ℝ φ.field x (Pi.single i 1)) i) := by
      intro i
      have hcont_eval :
          Continuous fun L : (Rn(n) →L[ℝ] Rn(n)) => (L (Pi.single i 1)) i := by
        have hev : Continuous fun L : (Rn(n) →L[ℝ] Rn(n)) => L (Pi.single i 1) := by
          refine continuous_pi ?_
          intro j
          exact (continuous_apply j).comp
            ((ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single i 1)).continuous)
        exact (continuous_apply i).comp hev
      exact hfd_cs.comp_left (g := fun L : (Rn(n) →L[ℝ] Rn(n)) => (L (Pi.single i 1)) i) rfl
    have hsum_cs :
        HasCompactSupport (fun x : Rn(n) => ∑ i : Fin n, (fderiv ℝ φ.field x (Pi.single i 1)) i) := by
      classical
      refine Gaussian.BV.HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x => (fderiv ℝ φ.field x (Pi.single i 1)) i) ?_
      intro i _hi
      simpa using (hterm_cs i)
    simpa [divergence'] using hsum_cs
  exact Gaussian.BV.integrable_of_hasCompactSupport_continuous (n := n)
    (g := fun x : Rn(n) => divergence' (n := n) φ.field x) hcs hcont

lemma integrable_gaussianDivergence_testField (φ : TestField n) :
    MeasureTheory.Integrable (fun x : Rn(n) => gaussianDivergence (n := n) φ.field x) (gaussianPi n) := by
  -- `gaussianDivergence = divergence' - ⟪x,φ⟫`, both terms are integrable by compact support.
  have hdiv_int : MeasureTheory.Integrable (fun x : Rn(n) => divergence' (n := n) φ.field x) (gaussianPi n) :=
    integrable_divergence'_testField (n := n) φ
  have hinner_int :
      MeasureTheory.Integrable (fun x : Rn(n) => ∑ i : Fin n, x i * φ.field x i) (gaussianPi n) := by
    have hcont : Continuous (fun x : Rn(n) => ∑ i : Fin n, x i * φ.field x i) := by
      classical
      refine continuous_finsetSum _ (fun i _ => ?_)
      exact (continuous_apply i).mul ((continuous_apply i).comp φ.contDiff'.continuous)
    have hcs : HasCompactSupport (fun x : Rn(n) => ∑ i : Fin n, x i * φ.field x i) := by
      classical
      refine Gaussian.BV.HasCompactSupport.finset_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x => x i * φ.field x i) ?_
      intro i _hi
      have hφi_cs : HasCompactSupport (fun x : Rn(n) => φ.field x i) :=
        Gaussian.BV.HasCompactSupport.pi_apply (F := φ.field) φ.hasCompactSupport' i
      exact HasCompactSupport.mul_left (f := fun x : Rn(n) => x i) hφi_cs
    exact Gaussian.BV.integrable_of_hasCompactSupport_continuous (n := n) _ hcs hcont
  have hsub_fun :
      ((fun x : Rn(n) => divergence' (n := n) φ.field x) -
          fun x : Rn(n) => ∑ i : Fin n, x i * φ.field x i) =
        fun x : Rn(n) => divergence' (n := n) φ.field x - ∑ i : Fin n, x i * φ.field x i := by
    funext x
    simp [Pi.sub_apply]
  simpa [gaussianDivergence, hsub_fun, sub_eq_add_neg] using hdiv_int.sub hinner_int

/-! ## BV coarea inequality: `Var_γ(f) ≤ ∫₀¹ Per_γ({f>u}) du` -/

/-- Coarea inequality for Gaussian BV-variation: for measurable `f` with values in `[0, 1]`,
`Var_γ(f) ≤ ∫_{(0,1]} Per_γ({f > u}) du`. -/
theorem gaussianVariation_le_lintegral_gaussianPerimeter_superlevel
    (f : Rn(n) → ℝ)
    (hf_meas : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    gaussianVariation n f ≤
      ∫⁻ u in Set.Ioc (0 : ℝ) 1,
        gaussianPerimeter' n (superlevelSet (n := n) f u) := by
  classical
  unfold gaussianVariation
  refine iSup_le ?_
  intro φ
  let h : Rn(n) → ℝ := fun x => gaussianDivergence (n := n) φ.field x
  have hh_int : MeasureTheory.Integrable h (gaussianPi n) := by
    simpa [h] using integrable_gaussianDivergence_testField (n := n) φ
  have hh_meas : Measurable h := by
    have hcont : Continuous h := by
      have hdiv_cont : Continuous (fun x : Rn(n) => divergence' (n := n) φ.field x) :=
        continuous_divergence'_of_contDiff (n := n) (Φ := φ.field) φ.contDiff'
      have hinner_cont : Continuous (fun x : Rn(n) => ∑ i : Fin n, x i * φ.field x i) := by
        classical
        refine continuous_finsetSum _ (fun i _ => ?_)
        exact (continuous_apply i).mul ((continuous_apply i).comp φ.contDiff'.continuous)
      have hsub_fun :
          ((fun x : Rn(n) => divergence' (n := n) φ.field x) -
              fun x : Rn(n) => ∑ i : Fin n, x i * φ.field x i) =
            fun x : Rn(n) => divergence' (n := n) φ.field x - ∑ i : Fin n, x i * φ.field x i := by
        funext x
        simp [Pi.sub_apply]
      simpa [h, gaussianDivergence, hsub_fun] using hdiv_cont.sub hinner_cont
    exact hcont.measurable

  -- Layer-cake/coarea identity for the divergence pairing.
  have hcoarea :
      (∫ x, f x * h x ∂gaussianPi n) =
        ∫ u in (Set.Ioc (0 : ℝ) 1),
          (∫ x, gaussianIndicator (n := n) (superlevelSet (n := n) f u) x * h x ∂gaussianPi n) := by
    simpa [h] using
      Gaussian.Coarea.integral_mul_eq_integral_superlevel_indicator_mul (n := n)
        (f := f) (h := h) hf_meas hh_meas hh_int hf01

  let inner : ℝ → ℝ :=
    fun u =>
      ∫ x, gaussianIndicator (n := n) (superlevelSet (n := n) f u) x * h x ∂gaussianPi n

  have hmain :
      ENNReal.ofReal |∫ x, f x * h x ∂gaussianPi n| ≤
        ∫⁻ u in (Set.Ioc (0 : ℝ) 1),
          ENNReal.ofReal |inner u| := by
    -- Rewrite the pairing using `hcoarea`, then apply `|∫ g| ≤ ∫ |g|` and convert to `lintegral`.
    have hInt_inner : MeasureTheory.Integrable inner ν01 := by
      have hprod_int :
          MeasureTheory.Integrable
            (fun p : (Rn(n)) × ℝ =>
              gaussianIndicator (n := n) (superlevelSet (n := n) f p.2) p.1 * h p.1)
            ((gaussianPi n).prod ν01) :=
        Gaussian.Coarea.integrable_superlevel_indicator_mul (n := n)
          (f := f) (h := h) hf_meas hh_meas hh_int
      have := (MeasureTheory.Integrable.integral_prod_right (μ := gaussianPi n) (ν := ν01)
        (f := fun p : (Rn(n)) × ℝ =>
          gaussianIndicator (n := n) (superlevelSet (n := n) f p.2) p.1 * h p.1) hprod_int)
      simpa [inner, ν01] using this

    have h_abs :
        |∫ u in (Set.Ioc (0 : ℝ) 1), inner u| ≤
          ∫ u in (Set.Ioc (0 : ℝ) 1), |inner u| := by
      have h' :
          |∫ u, inner u ∂ν01| ≤ ∫ u, |inner u| ∂ν01 :=
        MeasureTheory.abs_integral_le_integral_abs (μ := ν01) (f := inner)
      simpa [ν01] using h'

    have h_le :
        ENNReal.ofReal |∫ u in (Set.Ioc (0 : ℝ) 1), inner u| ≤
          ENNReal.ofReal (∫ u in (Set.Ioc (0 : ℝ) 1), |inner u|) := by
      exact ENNReal.ofReal_le_ofReal h_abs

    have hnonneg : (fun _u : ℝ => (0 : ℝ)) ≤ᵐ[ν01] fun u => |inner u| := by
      refine Filter.Eventually.of_forall ?_
      intro u
      exact abs_nonneg _
    have hEq :
        ENNReal.ofReal (∫ u, |inner u| ∂ν01) =
          ∫⁻ u, ENNReal.ofReal (|inner u|) ∂ν01 := by
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal (μ := ν01)
        (f := fun u => |inner u|) (hfi := hInt_inner.abs) hnonneg

    have hpair :
        (∫ x, f x * h x ∂gaussianPi n) = ∫ u in (Set.Ioc (0 : ℝ) 1), inner u := by
      simpa [inner] using hcoarea

    calc
      ENNReal.ofReal |∫ x, f x * h x ∂gaussianPi n| =
          ENNReal.ofReal |∫ u in (Set.Ioc (0 : ℝ) 1), inner u| := by
            simp [hpair]
      _ ≤ ENNReal.ofReal (∫ u in (Set.Ioc (0 : ℝ) 1), |inner u|) := h_le
      _ = ∫⁻ u in (Set.Ioc (0 : ℝ) 1), ENNReal.ofReal |inner u| := by
            simpa [ν01] using hEq

  -- Pointwise: each `inner u` term is bounded by the perimeter of the superlevel set, because
  -- `gaussianPerimeter'` is the supremum over test fields.
  have hpoint :
      ∀ u : ℝ, ENNReal.ofReal |inner u| ≤ gaussianPerimeter' n (superlevelSet (n := n) f u) := by
    intro u
    -- `gaussianPerimeter = gaussianVariation (indicator) = iSup ...`, so the term for this `φ` is
    -- at most the `iSup`.
    unfold gaussianPerimeter' gaussianVariation
    have : ENNReal.ofReal |∫ x,
        gaussianIndicator (n := n) (superlevelSet (n := n) f u) x *
          gaussianDivergence (n := n) φ.field x ∂gaussianPi n| ≤
        ⨆ ψ : TestField n,
          ENNReal.ofReal |∫ x,
            gaussianIndicator (n := n) (superlevelSet (n := n) f u) x *
              gaussianDivergence (n := n) ψ.field x ∂gaussianPi n| := by
      exact le_iSup (fun ψ : TestField n =>
        ENNReal.ofReal |∫ x,
          gaussianIndicator (n := n) (superlevelSet (n := n) f u) x *
            gaussianDivergence (n := n) ψ.field x ∂gaussianPi n|) φ
    simpa [inner, h] using this

  -- integrate the pointwise bound over `u ∈ (0, 1]`
  have hlintegral_le :
      (∫⁻ u in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal |inner u|) ≤
        ∫⁻ u in Set.Ioc (0 : ℝ) 1, gaussianPerimeter' n (superlevelSet (n := n) f u) := by
    refine MeasureTheory.lintegral_mono ?_
    intro u
    exact hpoint u

  exact hmain.trans hlintegral_le

/-!
## Almost-everywhere finiteness of the superlevel perimeters

The full coarea formula is the equality `Var_γ(f) = ∫₀¹ Per_γ({f>u}) du`, which would give
finiteness of the right side from finiteness of the left side. This file proves only the
inequality `Var_γ(f) ≤ ∫₀¹ Per_γ({f>u}) du`, so it does not deduce finiteness of the superlevel
perimeters from `Var_γ(f) < ⊤`. When the integral of perimeters is known to be finite, Markov's
inequality gives `Per_γ({f>u}) < ⊤` for a.e. `u`.
-/

/-- If the lintegral of the Gaussian perimeters of superlevel sets is finite, then almost every
superlevel set has finite Gaussian perimeter. -/
theorem finitePerimeterSet_ae_superlevel_of_lintegral_ne_top
    (f : Rn(n) → ℝ)
    (hmeas :
      Measurable fun u : ℝ => gaussianPerimeter' n (superlevelSet (n := n) f u))
    (hlin :
      (∫⁻ u in Set.Ioc (0 : ℝ) 1, gaussianPerimeter' n (superlevelSet (n := n) f u)) ≠ (⊤ : ENNReal)) :
    ∀ᵐ u ∂(ν01), FinitePerimeterSet n (superlevelSet (n := n) f u) := by
  have h_ae :
      ∀ᵐ u ∂(ν01), gaussianPerimeter' n (superlevelSet (n := n) f u) < (⊤ : ENNReal) :=
    MeasureTheory.ae_lt_top (μ := ν01) (f := fun u => gaussianPerimeter' n (superlevelSet (n := n) f u))
      hmeas (by simpa [ν01] using hlin)
  filter_upwards [h_ae] with u hu
  simpa [FinitePerimeterSet] using hu

end BV

end

end Gaussian
