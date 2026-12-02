import UniqueGames.InfluenceList.BorellHessian.HessianContinuity
import Gaussian.Isoperimetry.StdNormalQuantile
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform third-partial bounds for the regularized Borell function

The regularized Borell function `J_{ρ,δ}` (`borellJRegularized`) is evaluated only on the closed
unit square `[0,1]²`. For `0 < δ < 1/2` the affine regularization maps this square into a compact
subset of the open square, where Borell's `J` is smooth, so the partial derivatives of the
explicit Hessian entries `Jxx`, `Jyy` (`borellJRegularizedJxxExplicit`,
`borellJRegularizedJyyExplicit`) and `Jxy` (`borellJRegularizedMixedXY`) are continuous on
`[0,1]²` and hence uniformly bounded.

## Main results

* `exists_borellJRegularized_compactThirdPartialControl`: a single constant `C > 0` bounds the
  four third partials `∂ₓJxx`, `∂_yJxx`, `∂ₓJyy`, `∂_yJyy` on `[0,1]²`;
* `exists_borellJRegularized_compactMixedPartialControl`: the same for `∂ₓJxy` and `∂_yJxy`;
* the `..._lipschitz_..._of_compact...Control` theorems: by the mean value theorem, the Hessian
  entries are then `C`-Lipschitz in each coordinate on `[0,1]`, which is the form used by the
  one-coordinate replacement argument.
-/

namespace UniqueGames
section

open Gaussian

noncomputable section

/-- The closed unit square `[0,1] × [0,1]`, on which the regularized Borell function is used. -/
def regularizedBorellUnitSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

theorem regularizedBorellUnitSquare_isCompact :
    IsCompact regularizedBorellUnitSquare := by
  simpa [regularizedBorellUnitSquare] using
    (isCompact_Icc.prod (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))

theorem regularizedBorellUnitSquare_uniqueDiffOn :
    UniqueDiffOn ℝ regularizedBorellUnitSquare := by
  simpa [regularizedBorellUnitSquare] using
    (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one)

/--
If `H : ℝ × ℝ → ℝ` is `C¹` on a uniquely differentiable set `s` and differentiable at every point
of `s`, then its first-coordinate section derivative `p ↦ ∂ₓH(p)` is continuous on `s`.
-/
theorem continuousOn_fst_deriv_of_contDiffOn_prod
    {H : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : UniqueDiffOn ℝ s)
    (hH : ContDiffOn ℝ 1 H s)
    (hHat : ∀ p : ℝ × ℝ, p ∈ s → DifferentiableAt ℝ H p) :
    ContinuousOn
      (fun p : ℝ × ℝ => deriv (fun z : ℝ => H (z, p.2)) p.1) s := by
  have hcontApply :
      ContinuousOn
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          (fderivWithin ℝ H s q.1 : ℝ × ℝ → ℝ) q.2)
        (s ×ˢ Set.univ) :=
    hH.continuousOn_fderivWithin_apply hs
      (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hconst :
      ContinuousOn (fun p : ℝ × ℝ => (p, (1 : ℝ), (0 : ℝ))) s := by
    fun_prop
  have hcomp :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          (fderivWithin ℝ H s p : ℝ × ℝ → ℝ) ((1 : ℝ), (0 : ℝ))) s := by
    have hsubset :
        Set.MapsTo (fun p : ℝ × ℝ => (p, (1 : ℝ), (0 : ℝ)))
          s (s ×ˢ Set.univ) := by
      intro p hp
      exact ⟨hp, trivial⟩
    have hc := hcontApply.comp hconst hsubset
    exact hc
  refine hcomp.congr ?_
  intro p hp
  have hdiffH : DifferentiableAt ℝ H p := hHat p hp
  have hcurve : DifferentiableAt ℝ (fun z : ℝ => (z, p.2)) p.1 := by
    fun_prop
  have hderiv :=
    fderiv_comp_deriv
      (x := p.1) (l := H) (f := fun z : ℝ => (z, p.2)) hdiffH hcurve
  have hcurve_has :
      HasDerivAt (fun z : ℝ => (z, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := by
    have hF := hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2
    rw [hasFDerivAt_iff_hasDerivAt] at hF
    simpa using hF
  have hcurve_deriv :
      deriv (fun z : ℝ => (z, p.2)) p.1 = ((1 : ℝ), (0 : ℝ)) :=
    hcurve_has.deriv
  have hwithin : fderivWithin ℝ H s p = fderiv ℝ H p := by
    exact fderivWithin_eq_fderiv (hs.uniqueDiffWithinAt hp) hdiffH
  change
    deriv (fun z : ℝ => H (z, p.2)) p.1 =
      (fderivWithin ℝ H s p : ℝ × ℝ → ℝ) ((1 : ℝ), (0 : ℝ))
  rw [hwithin]
  simpa [Function.comp_def, hcurve_deriv] using hderiv

/--
If `H : ℝ × ℝ → ℝ` is `C¹` on a uniquely differentiable set `s` and differentiable at every point
of `s`, then its second-coordinate section derivative `p ↦ ∂_yH(p)` is continuous on `s`.
-/
theorem continuousOn_snd_deriv_of_contDiffOn_prod
    {H : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : UniqueDiffOn ℝ s)
    (hH : ContDiffOn ℝ 1 H s)
    (hHat : ∀ p : ℝ × ℝ, p ∈ s → DifferentiableAt ℝ H p) :
    ContinuousOn
      (fun p : ℝ × ℝ => deriv (fun z : ℝ => H (p.1, z)) p.2) s := by
  have hcontApply :
      ContinuousOn
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          (fderivWithin ℝ H s q.1 : ℝ × ℝ → ℝ) q.2)
        (s ×ˢ Set.univ) :=
    hH.continuousOn_fderivWithin_apply hs
      (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  have hconst :
      ContinuousOn (fun p : ℝ × ℝ => (p, (0 : ℝ), (1 : ℝ))) s := by
    fun_prop
  have hcomp :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          (fderivWithin ℝ H s p : ℝ × ℝ → ℝ) ((0 : ℝ), (1 : ℝ))) s := by
    have hsubset :
        Set.MapsTo (fun p : ℝ × ℝ => (p, (0 : ℝ), (1 : ℝ)))
          s (s ×ˢ Set.univ) := by
      intro p hp
      exact ⟨hp, trivial⟩
    have hc := hcontApply.comp hconst hsubset
    exact hc
  refine hcomp.congr ?_
  intro p hp
  have hdiffH : DifferentiableAt ℝ H p := hHat p hp
  have hcurve : DifferentiableAt ℝ (fun z : ℝ => (p.1, z)) p.2 := by
    fun_prop
  have hderiv :=
    fderiv_comp_deriv
      (x := p.2) (l := H) (f := fun z : ℝ => (p.1, z)) hdiffH hcurve
  have hcurve_has :
      HasDerivAt (fun z : ℝ => (p.1, z)) ((0 : ℝ), (1 : ℝ)) p.2 := by
    have hF := hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
    rw [hasFDerivAt_iff_hasDerivAt] at hF
    simpa using hF
  have hcurve_deriv :
      deriv (fun z : ℝ => (p.1, z)) p.2 = ((0 : ℝ), (1 : ℝ)) :=
    hcurve_has.deriv
  have hwithin : fderivWithin ℝ H s p = fderiv ℝ H p := by
    exact fderivWithin_eq_fderiv (hs.uniqueDiffWithinAt hp) hdiffH
  change
    deriv (fun z : ℝ => H (p.1, z)) p.2 =
      (fderivWithin ℝ H s p : ℝ × ℝ → ℝ) ((0 : ℝ), (1 : ℝ))
  rw [hwithin]
  simpa [Function.comp_def, hcurve_deriv] using hderiv

theorem differentiableAt_fst_section_of_contDiffAt_prod
    {H : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hH : ContDiffAt ℝ 1 H p) :
    DifferentiableAt ℝ (fun z : ℝ => H (z, p.2)) p.1 := by
  have hcurve : ContDiffAt ℝ 1 (fun z : ℝ => (z, p.2)) p.1 := by
    fun_prop
  have hcomp := hH.comp p.1 hcurve
  exact (by
    simpa [Function.comp_def] using
      hcomp.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0))

theorem differentiableAt_snd_section_of_contDiffAt_prod
    {H : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hH : ContDiffAt ℝ 1 H p) :
    DifferentiableAt ℝ (fun z : ℝ => H (p.1, z)) p.2 := by
  have hcurve : ContDiffAt ℝ 1 (fun z : ℝ => (p.1, z)) p.2 := by
    fun_prop
  have hcomp := hH.comp p.2 hcurve
  exact (by
    simpa [Function.comp_def] using
      hcomp.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0))

theorem contDiffAt_borellJRegularizedJxxExplicit_prod
    {ρ δ : ℝ} {p : ℝ × ℝ}
    (hcx :
      0 < borellJRegularizedCoord δ p.1 ∧
        borellJRegularizedCoord δ p.1 < 1)
    (hcy :
      0 < borellJRegularizedCoord δ p.2 ∧
        borellJRegularizedCoord δ p.2 < 1) :
    ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => borellJRegularizedJxxExplicit ρ δ q.1 q.2) p := by
  let qx : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.1)
  let qy : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.2)
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  have hcoordx :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => borellJRegularizedCoord δ q.1) p := by
    unfold borellJRegularizedCoord
    fun_prop
  have hcoordy :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => borellJRegularizedCoord δ q.2) p := by
    unfold borellJRegularizedCoord
    fun_prop
  have hqx : ContDiffAt ℝ 1 qx p := by
    change ContDiffAt ℝ 1
      (stdNormalQuantile ∘ fun q : ℝ × ℝ => borellJRegularizedCoord δ q.1) p
    exact (stdNormalQuantile_contDiffAt hcx 1).comp p hcoordx
  have hqy : ContDiffAt ℝ 1 qy p := by
    change ContDiffAt ℝ 1
      (stdNormalQuantile ∘ fun q : ℝ × ℝ => borellJRegularizedCoord δ q.2) p
    exact (stdNormalQuantile_contDiffAt hcy 1).comp p hcoordy
  have harg :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (qy q - ρ * qx q) / σ) p := by
    exact (hqy.sub (contDiffAt_const.mul hqx)).div_const σ
  have hpdfarg :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => gaussianPDF01 ((qy q - ρ * qx q) / σ)) p := by
    exact
      ((contDiff_gaussianPDF01.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffAt).comp p harg
  have hpdfqx :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => gaussianPDF01 (qx q)) p := by
    exact
      ((contDiff_gaussianPDF01.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffAt).comp p hqx
  have hinv :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (gaussianPDF01 (qx q))⁻¹) p :=
    hpdfqx.inv (gaussianPDF01_ne_zero (qx p))
  have hfactor :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => -(ρ * (gaussianPDF01 (qx q))⁻¹) / σ) p := by
    exact (((contDiffAt_const.mul hinv).neg).div_const σ)
  have hmain :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ =>
          gaussianPDF01 ((qy q - ρ * qx q) / σ) *
            (-(ρ * (gaussianPDF01 (qx q))⁻¹) / σ)) p :=
    hpdfarg.mul hfactor
  simpa [borellJRegularizedJxxExplicit, borellJComparisonJxxExplicit,
    qx, qy, σ, smul_eq_mul] using
      hmain.const_smul (borellJRegularizedSlope δ ^ (2 : ℕ))

theorem contDiffAt_borellJRegularizedJyyExplicit_prod
    {ρ δ : ℝ} {p : ℝ × ℝ}
    (hcx :
      0 < borellJRegularizedCoord δ p.1 ∧
        borellJRegularizedCoord δ p.1 < 1)
    (hcy :
      0 < borellJRegularizedCoord δ p.2 ∧
        borellJRegularizedCoord δ p.2 < 1) :
    ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => borellJRegularizedJyyExplicit ρ δ q.1 q.2) p := by
  let qx : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.1)
  let qy : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.2)
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  have hcoordx :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => borellJRegularizedCoord δ q.1) p := by
    unfold borellJRegularizedCoord
    fun_prop
  have hcoordy :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => borellJRegularizedCoord δ q.2) p := by
    unfold borellJRegularizedCoord
    fun_prop
  have hqx : ContDiffAt ℝ 1 qx p := by
    change ContDiffAt ℝ 1
      (stdNormalQuantile ∘ fun q : ℝ × ℝ => borellJRegularizedCoord δ q.1) p
    exact (stdNormalQuantile_contDiffAt hcx 1).comp p hcoordx
  have hqy : ContDiffAt ℝ 1 qy p := by
    change ContDiffAt ℝ 1
      (stdNormalQuantile ∘ fun q : ℝ × ℝ => borellJRegularizedCoord δ q.2) p
    exact (stdNormalQuantile_contDiffAt hcy 1).comp p hcoordy
  have harg :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (qx q - ρ * qy q) / σ) p := by
    exact (hqx.sub (contDiffAt_const.mul hqy)).div_const σ
  have hpdfarg :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => gaussianPDF01 ((qx q - ρ * qy q) / σ)) p := by
    exact
      ((contDiff_gaussianPDF01.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffAt).comp p harg
  have hpdfqy :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => gaussianPDF01 (qy q)) p := by
    exact
      ((contDiff_gaussianPDF01.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffAt).comp p hqy
  have hinv :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (gaussianPDF01 (qy q))⁻¹) p :=
    hpdfqy.inv (gaussianPDF01_ne_zero (qy p))
  have hfactor :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => -(ρ * (gaussianPDF01 (qy q))⁻¹) / σ) p := by
    exact (((contDiffAt_const.mul hinv).neg).div_const σ)
  have hmain :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ =>
          gaussianPDF01 ((qx q - ρ * qy q) / σ) *
            (-(ρ * (gaussianPDF01 (qy q))⁻¹) / σ)) p :=
    hpdfarg.mul hfactor
  simpa [borellJRegularizedJyyExplicit, borellJComparisonJyyExplicit,
    qx, qy, σ, smul_eq_mul] using
      hmain.const_smul (borellJRegularizedSlope δ ^ (2 : ℕ))

theorem contDiffOn_borellJRegularizedJxxExplicit_prod
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContDiffOn ℝ 1
      (fun q : ℝ × ℝ => borellJRegularizedJxxExplicit ρ δ q.1 q.2)
      regularizedBorellUnitSquare := by
  intro p hp
  exact (contDiffAt_borellJRegularizedJxxExplicit_prod
    (ρ := ρ) (δ := δ) (p := p)
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)).contDiffWithinAt

theorem contDiffOn_borellJRegularizedJyyExplicit_prod
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContDiffOn ℝ 1
      (fun q : ℝ × ℝ => borellJRegularizedJyyExplicit ρ δ q.1 q.2)
      regularizedBorellUnitSquare := by
  intro p hp
  exact (contDiffAt_borellJRegularizedJyyExplicit_prod
    (ρ := ρ) (δ := δ) (p := p)
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)).contDiffWithinAt

theorem contDiffAt_borellJRegularizedMixedXY_prod
    {ρ δ : ℝ} {p : ℝ × ℝ}
    (hcx :
      0 < borellJRegularizedCoord δ p.1 ∧
        borellJRegularizedCoord δ p.1 < 1)
    (hcy :
      0 < borellJRegularizedCoord δ p.2 ∧
        borellJRegularizedCoord δ p.2 < 1) :
    ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => borellJRegularizedMixedXY ρ δ q.1 q.2) p := by
  let qx : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.1)
  let qy : ℝ × ℝ → ℝ :=
    fun q : ℝ × ℝ => stdNormalQuantile (borellJRegularizedCoord δ q.2)
  let σ : ℝ := Real.sqrt (1 - ρ ^ (2 : ℕ))
  have hcoordx :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => borellJRegularizedCoord δ q.1) p := by
    unfold borellJRegularizedCoord
    fun_prop
  have hcoordy :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => borellJRegularizedCoord δ q.2) p := by
    unfold borellJRegularizedCoord
    fun_prop
  have hqx : ContDiffAt ℝ 1 qx p := by
    change ContDiffAt ℝ 1
      (stdNormalQuantile ∘ fun q : ℝ × ℝ => borellJRegularizedCoord δ q.1) p
    exact (stdNormalQuantile_contDiffAt hcx 1).comp p hcoordx
  have hqy : ContDiffAt ℝ 1 qy p := by
    change ContDiffAt ℝ 1
      (stdNormalQuantile ∘ fun q : ℝ × ℝ => borellJRegularizedCoord δ q.2) p
    exact (stdNormalQuantile_contDiffAt hcy 1).comp p hcoordy
  have harg :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (qy q - ρ * qx q) / σ) p := by
    exact (hqy.sub (contDiffAt_const.mul hqx)).div_const σ
  have hpdfarg :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => gaussianPDF01 ((qy q - ρ * qx q) / σ)) p := by
    exact
      ((contDiff_gaussianPDF01.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffAt).comp p harg
  have hpdfqy :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => gaussianPDF01 (qy q)) p := by
    exact
      ((contDiff_gaussianPDF01.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ ⊤)).contDiffAt).comp p hqy
  have hinv :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (gaussianPDF01 (qy q))⁻¹) p :=
    hpdfqy.inv (gaussianPDF01_ne_zero (qy p))
  have hfactor :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ => (gaussianPDF01 (qy q))⁻¹ / σ) p := by
    exact hinv.div_const σ
  have hmain :
      ContDiffAt ℝ 1
        (fun q : ℝ × ℝ =>
          gaussianPDF01 ((qy q - ρ * qx q) / σ) *
            ((gaussianPDF01 (qy q))⁻¹ / σ)) p :=
    hpdfarg.mul hfactor
  simpa [borellJRegularizedMixedXY, borellJInteriorMixedXY,
    qx, qy, σ, smul_eq_mul] using
      hmain.const_smul (borellJRegularizedSlope δ ^ (2 : ℕ))

theorem contDiffOn_borellJRegularizedMixedXY_prod
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContDiffOn ℝ 1
      (fun q : ℝ × ℝ => borellJRegularizedMixedXY ρ δ q.1 q.2)
      regularizedBorellUnitSquare := by
  intro p hp
  exact (contDiffAt_borellJRegularizedMixedXY_prod
    (ρ := ρ) (δ := δ) (p := p)
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)).contDiffWithinAt

attribute [local irreducible] borellJRegularizedJxxExplicit borellJRegularizedJyyExplicit
  borellJRegularizedMixedXY

theorem continuousOn_borellJRegularizedJxxExplicit_xDeriv_prod
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        deriv (fun z : ℝ => borellJRegularizedJxxExplicit ρ δ z p.2) p.1)
      regularizedBorellUnitSquare := by
  refine continuousOn_fst_deriv_of_contDiffOn_prod
    (H := fun p : ℝ × ℝ => borellJRegularizedJxxExplicit ρ δ p.1 p.2)
    regularizedBorellUnitSquare_uniqueDiffOn
    (contDiffOn_borellJRegularizedJxxExplicit_prod hδ_pos hδ_lt) ?_
  intro p hp
  have hcd := contDiffAt_borellJRegularizedJxxExplicit_prod
    (ρ := ρ) (δ := δ) (p := p)
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)
  have hdiff := hcd.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  exact hdiff

theorem continuousOn_borellJRegularizedJxxExplicit_yDeriv_prod
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        deriv (fun z : ℝ => borellJRegularizedJxxExplicit ρ δ p.1 z) p.2)
      regularizedBorellUnitSquare := by
  refine continuousOn_snd_deriv_of_contDiffOn_prod
    (H := fun p : ℝ × ℝ => borellJRegularizedJxxExplicit ρ δ p.1 p.2)
    regularizedBorellUnitSquare_uniqueDiffOn
    (contDiffOn_borellJRegularizedJxxExplicit_prod hδ_pos hδ_lt) ?_
  intro p hp
  have hcd := contDiffAt_borellJRegularizedJxxExplicit_prod
    (ρ := ρ) (δ := δ) (p := p)
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)
  have hdiff := hcd.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  exact hdiff

theorem continuousOn_borellJRegularizedJyyExplicit_xDeriv_prod
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        deriv (fun z : ℝ => borellJRegularizedJyyExplicit ρ δ z p.2) p.1)
      regularizedBorellUnitSquare := by
  refine continuousOn_fst_deriv_of_contDiffOn_prod
    (H := fun p : ℝ × ℝ => borellJRegularizedJyyExplicit ρ δ p.1 p.2)
    regularizedBorellUnitSquare_uniqueDiffOn
    (contDiffOn_borellJRegularizedJyyExplicit_prod hδ_pos hδ_lt) ?_
  intro p hp
  have hcd := contDiffAt_borellJRegularizedJyyExplicit_prod
    (ρ := ρ) (δ := δ) (p := p)
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)
  have hdiff := hcd.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  exact hdiff

theorem continuousOn_borellJRegularizedJyyExplicit_yDeriv_prod
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        deriv (fun z : ℝ => borellJRegularizedJyyExplicit ρ δ p.1 z) p.2)
      regularizedBorellUnitSquare := by
  refine continuousOn_snd_deriv_of_contDiffOn_prod
    (H := fun p : ℝ × ℝ => borellJRegularizedJyyExplicit ρ δ p.1 p.2)
    regularizedBorellUnitSquare_uniqueDiffOn
    (contDiffOn_borellJRegularizedJyyExplicit_prod hδ_pos hδ_lt) ?_
  intro p hp
  have hcd := contDiffAt_borellJRegularizedJyyExplicit_prod
    (ρ := ρ) (δ := δ) (p := p)
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)
  have hdiff := hcd.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  exact hdiff

theorem continuousOn_borellJRegularizedMixedXY_xDeriv_prod
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        deriv (fun z : ℝ => borellJRegularizedMixedXY ρ δ z p.2) p.1)
      regularizedBorellUnitSquare := by
  refine continuousOn_fst_deriv_of_contDiffOn_prod
    (H := fun p : ℝ × ℝ => borellJRegularizedMixedXY ρ δ p.1 p.2)
    regularizedBorellUnitSquare_uniqueDiffOn
    (contDiffOn_borellJRegularizedMixedXY_prod hδ_pos hδ_lt) ?_
  intro p hp
  have hcd := contDiffAt_borellJRegularizedMixedXY_prod
    (ρ := ρ) (δ := δ) (p := p)
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)
  have hdiff := hcd.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  exact hdiff

theorem continuousOn_borellJRegularizedMixedXY_yDeriv_prod
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        deriv (fun z : ℝ => borellJRegularizedMixedXY ρ δ p.1 z) p.2)
      regularizedBorellUnitSquare := by
  refine continuousOn_snd_deriv_of_contDiffOn_prod
    (H := fun p : ℝ × ℝ => borellJRegularizedMixedXY ρ δ p.1 p.2)
    regularizedBorellUnitSquare_uniqueDiffOn
    (contDiffOn_borellJRegularizedMixedXY_prod hδ_pos hδ_lt) ?_
  intro p hp
  have hcd := contDiffAt_borellJRegularizedMixedXY_prod
    (ρ := ρ) (δ := δ) (p := p)
    (borellJRegularizedCoord_interior ⟨hp.1.1, hp.1.2⟩ hδ_pos hδ_lt)
    (borellJRegularizedCoord_interior ⟨hp.2.1, hp.2.2⟩ hδ_pos hδ_lt)
  have hdiff := hcd.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  exact hdiff

/-- `C > 0` bounds the four third partial derivatives of `J_{ρ,δ}` on `[0,1]²`: the fields `xxx`,
`xxy`, `xyy`, `yyy` bound `|∂ₓJxx|`, `|∂_yJxx|`, `|∂ₓJyy|`, `|∂_yJyy|` respectively, where `Jxx`,
`Jyy` are the explicit formulas `borellJRegularizedJxxExplicit`, `borellJRegularizedJyyExplicit`. -/
structure BorellJRegularizedCompactThirdPartialControl
    (ρ δ C : ℝ) : Prop where
  pos : 0 < C
  xxx :
    ∀ p : ℝ × ℝ, p ∈ regularizedBorellUnitSquare →
      |deriv (fun z : ℝ => borellJRegularizedJxxExplicit ρ δ z p.2) p.1| ≤ C
  xxy :
    ∀ p : ℝ × ℝ, p ∈ regularizedBorellUnitSquare →
      |deriv (fun z : ℝ => borellJRegularizedJxxExplicit ρ δ p.1 z) p.2| ≤ C
  xyy :
    ∀ p : ℝ × ℝ, p ∈ regularizedBorellUnitSquare →
      |deriv (fun z : ℝ => borellJRegularizedJyyExplicit ρ δ z p.2) p.1| ≤ C
  yyy :
    ∀ p : ℝ × ℝ, p ∈ regularizedBorellUnitSquare →
      |deriv (fun z : ℝ => borellJRegularizedJyyExplicit ρ δ p.1 z) p.2| ≤ C

/--
For `0 < δ < 1/2`, the four third partial derivatives of the regularized Borell function have a
common positive bound on `[0,1]²`.
-/
theorem exists_borellJRegularized_compactThirdPartialControl
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ∃ C : ℝ, BorellJRegularizedCompactThirdPartialControl ρ δ C := by
  let square : Set (ℝ × ℝ) := regularizedBorellUnitSquare
  have hcompact : IsCompact square := by
    simpa [square] using regularizedBorellUnitSquare_isCompact
  rcases hcompact.exists_bound_of_continuousOn
      (continuousOn_borellJRegularizedJxxExplicit_xDeriv_prod
        (ρ := ρ) (δ := δ) hδ_pos hδ_lt) with
    ⟨Cxxx, hCxxx⟩
  rcases hcompact.exists_bound_of_continuousOn
      (continuousOn_borellJRegularizedJxxExplicit_yDeriv_prod
        (ρ := ρ) (δ := δ) hδ_pos hδ_lt) with
    ⟨Cxxy, hCxxy⟩
  rcases hcompact.exists_bound_of_continuousOn
      (continuousOn_borellJRegularizedJyyExplicit_xDeriv_prod
        (ρ := ρ) (δ := δ) hδ_pos hδ_lt) with
    ⟨Cxyy, hCxyy⟩
  rcases hcompact.exists_bound_of_continuousOn
      (continuousOn_borellJRegularizedJyyExplicit_yDeriv_prod
        (ρ := ρ) (δ := δ) hδ_pos hδ_lt) with
    ⟨Cyyy, hCyyy⟩
  let C : ℝ := max 1 (max Cxxx (max Cxxy (max Cxyy Cyyy)))
  refine ⟨C, ?_⟩
  refine
    { pos := ?_
      xxx := ?_
      xxy := ?_
      xyy := ?_
      yyy := ?_ }
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · intro p hp
    have h := hCxxx p hp
    have hleC : Cxxx ≤ C := by
      exact (le_max_left Cxxx (max Cxxy (max Cxyy Cyyy))).trans (le_max_right _ _)
    have habs :
        |deriv (fun z : ℝ => borellJRegularizedJxxExplicit ρ δ z p.2) p.1| ≤ Cxxx := by
      simpa [Real.norm_eq_abs] using h
    exact habs.trans hleC
  · intro p hp
    have h := hCxxy p hp
    have hleC : Cxxy ≤ C := by
      have h1 : Cxxy ≤ max Cxxy (max Cxyy Cyyy) := le_max_left _ _
      have h2 : max Cxxy (max Cxyy Cyyy) ≤ max Cxxx (max Cxxy (max Cxyy Cyyy)) :=
        le_max_right _ _
      exact (h1.trans h2).trans (le_max_right _ _)
    have habs :
        |deriv (fun z : ℝ => borellJRegularizedJxxExplicit ρ δ p.1 z) p.2| ≤ Cxxy := by
      simpa [Real.norm_eq_abs] using h
    exact habs.trans hleC
  · intro p hp
    have h := hCxyy p hp
    have hleC : Cxyy ≤ C := by
      have h1 : Cxyy ≤ max Cxyy Cyyy := le_max_left _ _
      have h2 : max Cxyy Cyyy ≤ max Cxxy (max Cxyy Cyyy) := le_max_right _ _
      have h3 : max Cxxy (max Cxyy Cyyy) ≤ max Cxxx (max Cxxy (max Cxyy Cyyy)) :=
        le_max_right _ _
      exact ((h1.trans h2).trans h3).trans (le_max_right _ _)
    have habs :
        |deriv (fun z : ℝ => borellJRegularizedJyyExplicit ρ δ z p.2) p.1| ≤ Cxyy := by
      simpa [Real.norm_eq_abs] using h
    exact habs.trans hleC
  · intro p hp
    have h := hCyyy p hp
    have hleC : Cyyy ≤ C := by
      have h1 : Cyyy ≤ max Cxyy Cyyy := le_max_right _ _
      have h2 : max Cxyy Cyyy ≤ max Cxxy (max Cxyy Cyyy) := le_max_right _ _
      have h3 : max Cxxy (max Cxyy Cyyy) ≤ max Cxxx (max Cxxy (max Cxyy Cyyy)) :=
        le_max_right _ _
      exact ((h1.trans h2).trans h3).trans (le_max_right _ _)
    have habs :
        |deriv (fun z : ℝ => borellJRegularizedJyyExplicit ρ δ p.1 z) p.2| ≤ Cyyy := by
      simpa [Real.norm_eq_abs] using h
    exact habs.trans hleC

/-- `C > 0` bounds `|∂ₓJxy|` and `|∂_yJxy|` on `[0,1]²`, where `Jxy` is the mixed Hessian entry
`borellJRegularizedMixedXY` of `J_{ρ,δ}`. -/
structure BorellJRegularizedCompactMixedPartialControl
    (ρ δ C : ℝ) : Prop where
  pos : 0 < C
  x_deriv :
    ∀ p : ℝ × ℝ, p ∈ regularizedBorellUnitSquare →
      |deriv (fun z : ℝ => borellJRegularizedMixedXY ρ δ z p.2) p.1| ≤ C
  y_deriv :
    ∀ p : ℝ × ℝ, p ∈ regularizedBorellUnitSquare →
      |deriv (fun z : ℝ => borellJRegularizedMixedXY ρ δ p.1 z) p.2| ≤ C

/-- For `0 < δ < 1/2`, both partial derivatives of `Jxy` have a common positive bound on
`[0,1]²`. -/
theorem exists_borellJRegularized_compactMixedPartialControl
    {ρ δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2) :
    ∃ C : ℝ, BorellJRegularizedCompactMixedPartialControl ρ δ C := by
  let square : Set (ℝ × ℝ) := regularizedBorellUnitSquare
  have hcompact : IsCompact square := by
    simpa [square] using regularizedBorellUnitSquare_isCompact
  rcases hcompact.exists_bound_of_continuousOn
      (continuousOn_borellJRegularizedMixedXY_xDeriv_prod
        (ρ := ρ) (δ := δ) hδ_pos hδ_lt) with
    ⟨Cx, hCx⟩
  rcases hcompact.exists_bound_of_continuousOn
      (continuousOn_borellJRegularizedMixedXY_yDeriv_prod
        (ρ := ρ) (δ := δ) hδ_pos hδ_lt) with
    ⟨Cy, hCy⟩
  let C : ℝ := max 1 (max Cx Cy)
  refine ⟨C, ?_⟩
  refine
    { pos := ?_
      x_deriv := ?_
      y_deriv := ?_ }
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · intro p hp
    have h := hCx p hp
    have hleC : Cx ≤ C :=
      (le_max_left Cx Cy).trans (le_max_right _ _)
    have habs :
        |deriv (fun z : ℝ => borellJRegularizedMixedXY ρ δ z p.2) p.1| ≤ Cx := by
      simpa [Real.norm_eq_abs] using h
    exact habs.trans hleC
  · intro p hp
    have h := hCy p hp
    have hleC : Cy ≤ C :=
      (le_max_right Cx Cy).trans (le_max_right _ _)
    have habs :
        |deriv (fun z : ℝ => borellJRegularizedMixedXY ρ δ p.1 z) p.2| ≤ Cy := by
      simpa [Real.norm_eq_abs] using h
    exact habs.trans hleC

theorem borellJRegularizedJxxExplicit_lipschitz_x_of_compactThirdPartialControl
    {ρ δ C x₁ x₂ y : ℝ}
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |borellJRegularizedJxxExplicit ρ δ x₂ y -
        borellJRegularizedJxxExplicit ρ δ x₁ y|
      ≤ C * |x₂ - x₁| := by
  let φ : ℝ → ℝ := fun z : ℝ => borellJRegularizedJxxExplicit ρ δ z y
  have hdiff : ∀ z ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ z := by
    intro z hz
    exact differentiableAt_fst_section_of_contDiffAt_prod
      (H := fun q : ℝ × ℝ => borellJRegularizedJxxExplicit ρ δ q.1 q.2)
      (p := (z, y))
      (contDiffAt_borellJRegularizedJxxExplicit_prod
        (ρ := ρ) (δ := δ) (p := (z, y))
        (borellJRegularizedCoord_interior ⟨hz.1, hz.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt))
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ z‖ ≤ C := by
    intro z hz
    have h := hcontrol.xxx (z, y) ⟨hz, hy⟩
    simpa [φ, Real.norm_eq_abs, regularizedBorellUnitSquare] using h
  have h :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (f := φ) (s := Set.Icc (0 : ℝ) 1)
      (x := x₁) (y := x₂) (C := C) hdiff hbound (convex_Icc (0 : ℝ) 1) hx₁ hx₂
  simpa [φ, Real.norm_eq_abs] using h

theorem borellJRegularizedJxxExplicit_lipschitz_y_of_compactThirdPartialControl
    {ρ δ C x y₁ y₂ : ℝ}
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |borellJRegularizedJxxExplicit ρ δ x y₂ -
        borellJRegularizedJxxExplicit ρ δ x y₁|
      ≤ C * |y₂ - y₁| := by
  let φ : ℝ → ℝ := fun z : ℝ => borellJRegularizedJxxExplicit ρ δ x z
  have hdiff : ∀ z ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ z := by
    intro z hz
    exact differentiableAt_snd_section_of_contDiffAt_prod
      (H := fun q : ℝ × ℝ => borellJRegularizedJxxExplicit ρ δ q.1 q.2)
      (p := (x, z))
      (contDiffAt_borellJRegularizedJxxExplicit_prod
        (ρ := ρ) (δ := δ) (p := (x, z))
        (borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hz.1, hz.2⟩ hδ_pos hδ_lt))
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ z‖ ≤ C := by
    intro z hz
    have h := hcontrol.xxy (x, z) ⟨hx, hz⟩
    simpa [φ, Real.norm_eq_abs, regularizedBorellUnitSquare] using h
  have h :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (f := φ) (s := Set.Icc (0 : ℝ) 1)
      (x := y₁) (y := y₂) (C := C) hdiff hbound (convex_Icc (0 : ℝ) 1) hy₁ hy₂
  simpa [φ, Real.norm_eq_abs] using h

theorem borellJRegularizedJyyExplicit_lipschitz_x_of_compactThirdPartialControl
    {ρ δ C x₁ x₂ y : ℝ}
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |borellJRegularizedJyyExplicit ρ δ x₂ y -
        borellJRegularizedJyyExplicit ρ δ x₁ y|
      ≤ C * |x₂ - x₁| := by
  let φ : ℝ → ℝ := fun z : ℝ => borellJRegularizedJyyExplicit ρ δ z y
  have hdiff : ∀ z ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ z := by
    intro z hz
    exact differentiableAt_fst_section_of_contDiffAt_prod
      (H := fun q : ℝ × ℝ => borellJRegularizedJyyExplicit ρ δ q.1 q.2)
      (p := (z, y))
      (contDiffAt_borellJRegularizedJyyExplicit_prod
        (ρ := ρ) (δ := δ) (p := (z, y))
        (borellJRegularizedCoord_interior ⟨hz.1, hz.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt))
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ z‖ ≤ C := by
    intro z hz
    have h := hcontrol.xyy (z, y) ⟨hz, hy⟩
    simpa [φ, Real.norm_eq_abs, regularizedBorellUnitSquare] using h
  have h :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (f := φ) (s := Set.Icc (0 : ℝ) 1)
      (x := x₁) (y := x₂) (C := C) hdiff hbound (convex_Icc (0 : ℝ) 1) hx₁ hx₂
  simpa [φ, Real.norm_eq_abs] using h

theorem borellJRegularizedJyyExplicit_lipschitz_y_of_compactThirdPartialControl
    {ρ δ C x y₁ y₂ : ℝ}
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |borellJRegularizedJyyExplicit ρ δ x y₂ -
        borellJRegularizedJyyExplicit ρ δ x y₁|
      ≤ C * |y₂ - y₁| := by
  let φ : ℝ → ℝ := fun z : ℝ => borellJRegularizedJyyExplicit ρ δ x z
  have hdiff : ∀ z ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ z := by
    intro z hz
    exact differentiableAt_snd_section_of_contDiffAt_prod
      (H := fun q : ℝ × ℝ => borellJRegularizedJyyExplicit ρ δ q.1 q.2)
      (p := (x, z))
      (contDiffAt_borellJRegularizedJyyExplicit_prod
        (ρ := ρ) (δ := δ) (p := (x, z))
        (borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hz.1, hz.2⟩ hδ_pos hδ_lt))
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ z‖ ≤ C := by
    intro z hz
    have h := hcontrol.yyy (x, z) ⟨hx, hz⟩
    simpa [φ, Real.norm_eq_abs, regularizedBorellUnitSquare] using h
  have h :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (f := φ) (s := Set.Icc (0 : ℝ) 1)
      (x := y₁) (y := y₂) (C := C) hdiff hbound (convex_Icc (0 : ℝ) 1) hy₁ hy₂
  simpa [φ, Real.norm_eq_abs] using h

theorem borellJRegularized_oneCoordJxx_lipschitz_x_of_compactThirdPartialControl
    {ρ δ C x₁ x₂ y : ℝ}
    (hρ : |ρ| < 1)
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y -
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y|
      ≤ C * |x₂ - x₁| := by
  have hyc := borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt
  rw [borellJRegularized_oneCoordJxx_eq_explicit
        (ρ := ρ) (δ := δ) (x := x₂) (y := y) hρ
        (borellJRegularizedCoord_interior ⟨hx₂.1, hx₂.2⟩ hδ_pos hδ_lt) hyc,
      borellJRegularized_oneCoordJxx_eq_explicit
        (ρ := ρ) (δ := δ) (x := x₁) (y := y) hρ
        (borellJRegularizedCoord_interior ⟨hx₁.1, hx₁.2⟩ hδ_pos hδ_lt) hyc]
  exact borellJRegularizedJxxExplicit_lipschitz_x_of_compactThirdPartialControl
    hcontrol hδ_pos hδ_lt hx₁ hx₂ hy

theorem borellJRegularized_oneCoordJxx_lipschitz_y_of_compactThirdPartialControl
    {ρ δ C x y₁ y₂ : ℝ}
    (hρ : |ρ| < 1)
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y₂ -
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) x y₁|
      ≤ C * |y₂ - y₁| := by
  have hxc := borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt
  rw [borellJRegularized_oneCoordJxx_eq_explicit
        (ρ := ρ) (δ := δ) (x := x) (y := y₂) hρ hxc
        (borellJRegularizedCoord_interior ⟨hy₂.1, hy₂.2⟩ hδ_pos hδ_lt),
      borellJRegularized_oneCoordJxx_eq_explicit
        (ρ := ρ) (δ := δ) (x := x) (y := y₁) hρ hxc
        (borellJRegularizedCoord_interior ⟨hy₁.1, hy₁.2⟩ hδ_pos hδ_lt)]
  exact borellJRegularizedJxxExplicit_lipschitz_y_of_compactThirdPartialControl
    hcontrol hδ_pos hδ_lt hx hy₁ hy₂

theorem borellJRegularized_oneCoordJyy_lipschitz_x_of_compactThirdPartialControl
    {ρ δ C x₁ x₂ y : ℝ}
    (hρ : |ρ| < 1)
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y -
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y|
      ≤ C * |x₂ - x₁| := by
  have hyc := borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt
  rw [borellJRegularized_oneCoordJyy_eq_explicit
        (ρ := ρ) (δ := δ) (x := x₂) (y := y) hρ
        (borellJRegularizedCoord_interior ⟨hx₂.1, hx₂.2⟩ hδ_pos hδ_lt) hyc,
      borellJRegularized_oneCoordJyy_eq_explicit
        (ρ := ρ) (δ := δ) (x := x₁) (y := y) hρ
        (borellJRegularizedCoord_interior ⟨hx₁.1, hx₁.2⟩ hδ_pos hδ_lt) hyc]
  exact borellJRegularizedJyyExplicit_lipschitz_x_of_compactThirdPartialControl
    hcontrol hδ_pos hδ_lt hx₁ hx₂ hy

theorem borellJRegularized_oneCoordJyy_lipschitz_y_of_compactThirdPartialControl
    {ρ δ C x y₁ y₂ : ℝ}
    (hρ : |ρ| < 1)
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y₂ -
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x y₁|
      ≤ C * |y₂ - y₁| := by
  have hxc := borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt
  rw [borellJRegularized_oneCoordJyy_eq_explicit
        (ρ := ρ) (δ := δ) (x := x) (y := y₂) hρ hxc
        (borellJRegularizedCoord_interior ⟨hy₂.1, hy₂.2⟩ hδ_pos hδ_lt),
      borellJRegularized_oneCoordJyy_eq_explicit
        (ρ := ρ) (δ := δ) (x := x) (y := y₁) hρ hxc
        (borellJRegularizedCoord_interior ⟨hy₁.1, hy₁.2⟩ hδ_pos hδ_lt)]
  exact borellJRegularizedJyyExplicit_lipschitz_y_of_compactThirdPartialControl
    hcontrol hδ_pos hδ_lt hx hy₁ hy₂

theorem borellJRegularizedMixedXY_lipschitz_x_of_compactMixedPartialControl
    {ρ δ C x₁ x₂ y : ℝ}
    (hcontrol : BorellJRegularizedCompactMixedPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |borellJRegularizedMixedXY ρ δ x₂ y -
        borellJRegularizedMixedXY ρ δ x₁ y|
      ≤ C * |x₂ - x₁| := by
  let φ : ℝ → ℝ := fun z : ℝ => borellJRegularizedMixedXY ρ δ z y
  have hdiff : ∀ z ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ z := by
    intro z hz
    exact differentiableAt_fst_section_of_contDiffAt_prod
      (H := fun q : ℝ × ℝ => borellJRegularizedMixedXY ρ δ q.1 q.2)
      (p := (z, y))
      (contDiffAt_borellJRegularizedMixedXY_prod
        (ρ := ρ) (δ := δ) (p := (z, y))
        (borellJRegularizedCoord_interior ⟨hz.1, hz.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hy.1, hy.2⟩ hδ_pos hδ_lt))
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ z‖ ≤ C := by
    intro z hz
    have h := hcontrol.x_deriv (z, y) ⟨hz, hy⟩
    simpa [φ, Real.norm_eq_abs, regularizedBorellUnitSquare] using h
  have h :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (f := φ) (s := Set.Icc (0 : ℝ) 1)
      (x := x₁) (y := x₂) (C := C) hdiff hbound (convex_Icc (0 : ℝ) 1) hx₁ hx₂
  simpa [φ, Real.norm_eq_abs] using h

theorem borellJRegularizedMixedXY_lipschitz_y_of_compactMixedPartialControl
    {ρ δ C x y₁ y₂ : ℝ}
    (hcontrol : BorellJRegularizedCompactMixedPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |borellJRegularizedMixedXY ρ δ x y₂ -
        borellJRegularizedMixedXY ρ δ x y₁|
      ≤ C * |y₂ - y₁| := by
  let φ : ℝ → ℝ := fun z : ℝ => borellJRegularizedMixedXY ρ δ x z
  have hdiff : ∀ z ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ z := by
    intro z hz
    exact differentiableAt_snd_section_of_contDiffAt_prod
      (H := fun q : ℝ × ℝ => borellJRegularizedMixedXY ρ δ q.1 q.2)
      (p := (x, z))
      (contDiffAt_borellJRegularizedMixedXY_prod
        (ρ := ρ) (δ := δ) (p := (x, z))
        (borellJRegularizedCoord_interior ⟨hx.1, hx.2⟩ hδ_pos hδ_lt)
        (borellJRegularizedCoord_interior ⟨hz.1, hz.2⟩ hδ_pos hδ_lt))
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ z‖ ≤ C := by
    intro z hz
    have h := hcontrol.y_deriv (x, z) ⟨hx, hz⟩
    simpa [φ, Real.norm_eq_abs, regularizedBorellUnitSquare] using h
  have h :=
    Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (f := φ) (s := Set.Icc (0 : ℝ) 1)
      (x := y₁) (y := y₂) (C := C) hdiff hbound (convex_Icc (0 : ℝ) 1) hy₁ hy₂
  simpa [φ, Real.norm_eq_abs] using h

theorem borellJRegularized_xSecondSection_lipschitz_y_of_compactThirdPartialControl
    {ρ δ C x y₁ y₂ : ℝ}
    (hρ : |ρ| < 1)
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |xSecondSection (fun u v : ℝ => borellJRegularized ρ δ u v) x y₂ -
        xSecondSection (fun u v : ℝ => borellJRegularized ρ δ u v) x y₁|
      ≤ C * |y₂ - y₁| := by
  simpa [xSecondSection, oneCoordJxx] using
    borellJRegularized_oneCoordJxx_lipschitz_y_of_compactThirdPartialControl
      (ρ := ρ) (δ := δ) (C := C) (x := x) (y₁ := y₁) (y₂ := y₂)
      hρ hcontrol hδ_pos hδ_lt hx hy₁ hy₂

theorem borellJRegularized_ySecondSection_lipschitz_x_of_compactThirdPartialControl
    {ρ δ C x₁ x₂ y : ℝ}
    (hρ : |ρ| < 1)
    (hcontrol : BorellJRegularizedCompactThirdPartialControl ρ δ C)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |ySecondSection (fun u v : ℝ => borellJRegularized ρ δ u v) x₂ y -
        ySecondSection (fun u v : ℝ => borellJRegularized ρ δ u v) x₁ y|
      ≤ C * |x₂ - x₁| := by
  simpa [ySecondSection, oneCoordJyy] using
    borellJRegularized_oneCoordJyy_lipschitz_x_of_compactThirdPartialControl
      (ρ := ρ) (δ := δ) (C := C) (x₁ := x₁) (x₂ := x₂) (y := y)
      hρ hcontrol hδ_pos hδ_lt hx₁ hx₂ hy

end

end
end UniqueGames
