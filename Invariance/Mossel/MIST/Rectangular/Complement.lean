import Invariance.Mossel.MIST.Bonami.ComplementCoefficients
import Invariance.Mossel.MIST.Rectangular.CoefficientProductTruncation

/-!
# Gaussian complement identities for the rectangular MIST argument

For the lower bound in Theorem 6.3 (Majority is Stablest, MIST) of Mossel, *Gaussian bounds for
noise correlation of functions*, the second observable `g` is replaced by its complement `1 - g`.
This file proves the corresponding Gaussian-target identities (`clamp01 (1 - x) = 1 - clamp01 x`,
invariance of `ζ`, the complement of a coefficient target, and the raw-product identity), so the
lower target-side estimates reduce to the same coefficient-polynomial target used for the upper
bound.
-/

namespace Invariance.Mossel

open MeasureTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

theorem clamp01_one_sub (x : ℝ) :
    clamp01 (1 - x) = 1 - clamp01 x := by
  by_cases hx0 : x < 0
  · have hcx : clamp01 x = 0 := by
      unfold clamp01
      rw [max_eq_right (le_of_lt hx0), min_eq_left]
      norm_num
    have h1x1 : 1 < 1 - x := by
      linarith
    have hc1x : clamp01 (1 - x) = 1 := by
      unfold clamp01
      rw [max_eq_left (by linarith : 0 ≤ 1 - x),
        min_eq_right (le_of_lt h1x1)]
    rw [hcx, hc1x]
    ring
  · have hx0' : 0 ≤ x := le_of_not_gt hx0
    by_cases hx1 : x ≤ 1
    · have hcx : clamp01 x = x := clamp01_of_mem_Icc hx0' hx1
      have hc1x : clamp01 (1 - x) = 1 - x :=
        clamp01_of_mem_Icc (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1)
      rw [hcx, hc1x]
    · have hx1' : 1 < x := lt_of_not_ge hx1
      have hcx : clamp01 x = 1 := by
        unfold clamp01
        rw [max_eq_left hx0', min_eq_right (le_of_lt hx1')]
      have hc1x : clamp01 (1 - x) = 0 := by
        unfold clamp01
        rw [max_eq_right (le_of_lt (by linarith : 1 - x < 0)), min_eq_left]
        norm_num
      rw [hcx, hc1x]
      ring

theorem truncScalar_one_sub (x : ℝ) :
    truncScalar (1 - x) = truncScalar x := by
  unfold truncScalar
  rw [clamp01_one_sub]
  ring

namespace FiniteProbabilityMass

theorem pairAvg_one_sub_right_eq_marginalLeft_avg_sub_pairAvg
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityMass (X × Y)) (f : X → ℝ) (g : Y → ℝ) :
    p.avg (fun z : X × Y => f z.1 * (1 - g z.2))
      =
    (marginalLeft p).avg f - pairAvg p f g := by
  rw [marginalLeft_avg]
  unfold pairAvg Probability.FiniteProbabilityMass.avg
  calc
    (∑ z : X × Y, p.weight z * (f z.1 * (1 - g z.2)))
        =
      ∑ z : X × Y,
        (p.weight z * f z.1 - p.weight z * (f z.1 * g z.2)) := by
        refine Finset.sum_congr rfl ?_
        intro z _hz
        ring
    _ =
      (∑ z : X × Y, p.weight z * f z.1) -
        ∑ z : X × Y, p.weight z * (f z.1 * g z.2) := by
        rw [Finset.sum_sub_distrib]

theorem gaussianClampSecondError_one_sub
    (N : ℕ) (F : (Fin N → ℝ) → ℝ) :
    gaussianClampSecondError N (fun x : Fin N → ℝ => 1 - F x)
      =
    gaussianClampSecondError N F := by
  unfold gaussianClampSecondError gaussianMean
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [clamp01_one_sub]
  ring

theorem gaussianPairTargetTruncMean_one_sub_right
    (N : ℕ) (F G : (Fin N → ℝ) → ℝ) :
    gaussianPairTargetTruncMean N F (fun x : Fin N → ℝ => 1 - G x)
      =
    gaussianPairTargetTruncMean N F G := by
  unfold gaussianPairTargetTruncMean
  rw [gaussianClampSecondError_one_sub]

theorem rectangularGaussianPairTargetTruncMean_one_sub_right
    {n m : ℕ} (F : (Fin n → ℝ) → ℝ) (G : (Fin m → ℝ) → ℝ) :
    rectangularGaussianPairTargetTruncMean F (fun y : Fin m → ℝ => 1 - G y)
      =
    rectangularGaussianPairTargetTruncMean F G := by
  unfold rectangularGaussianPairTargetTruncMean
  rw [gaussianClampSecondError_one_sub]

theorem GaussianTargetRegular.one_sub
    {N : ℕ} {F : (Fin N → ℝ) → ℝ}
    (H : GaussianTargetRegular N F) :
    GaussianTargetRegular N (fun x : Fin N → ℝ => 1 - F x) where
  measurable := measurable_const.sub H.measurable
  integrable := integrable_const 1 |>.sub H.integrable
  clampErrorSquareIntegrable := by
    have hfun :
        (fun x : Fin N → ℝ =>
            (1 - F x - clamp01 (1 - F x)) ^ (2 : ℕ))
          =
        fun x : Fin N → ℝ =>
          (F x - clamp01 (F x)) ^ (2 : ℕ) := by
      funext x
      rw [clamp01_one_sub]
      ring
    simpa [hfun] using H.clampErrorSquareIntegrable

theorem RectangularGaussianTargetPairRegular.one_sub_right
    {n m : ℕ} {F : (Fin n → ℝ) → ℝ} {G : (Fin m → ℝ) → ℝ}
    (H : RectangularGaussianTargetPairRegular n m F G) :
    RectangularGaussianTargetPairRegular n m F
      (fun y : Fin m → ℝ => 1 - G y) where
  left := H.left
  right := H.right.one_sub

end FiniteProbabilityMass

namespace CompleteFiniteOrthonormalEnsemble

variable {Ω : Type*} [Fintype Ω]
variable {m N : ℕ}

theorem prefixCoefficientModel_one_sub_coeff
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω N → ℝ)
    (σ : MultiIndex (N + 1) m) :
    (prefixCoefficientModel Eseq N
        (fun x : NonemptyTensorPowerType Ω N => 1 - f x)).coeff σ
      =
    (if σ = zeroMultiIndex (N + 1) m then 1 else 0) -
      (prefixCoefficientModel Eseq N f).coeff σ := by
  let e := FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) N
  let z : NonemptyTensorPowerType (Fin (m + 1)) N :=
    FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N
  have hz : e z = zeroMultiIndex (N + 1) m := by
    simpa [e, z] using
      FiniteProbabilityMass.nonemptyTensorPowerFinEquiv_zeroIndex m N
  have hiff : e.symm σ = z ↔ σ = zeroMultiIndex (N + 1) m := by
    constructor
    · intro h
      calc
        σ = e (e.symm σ) := (e.apply_symm_apply σ).symm
        _ = e z := by rw [h]
        _ = zeroMultiIndex (N + 1) m := hz
    · intro h
      apply e.injective
      simp [h, hz]
  have hcoeff := tensorPrefixCoeff_one_sub Eseq f (e.symm σ)
  unfold prefixCoefficientModel
  change
    tensorPrefixCoeff Eseq N (fun x : NonemptyTensorPowerType Ω N => 1 - f x)
        (e.symm σ)
      =
    (if σ = zeroMultiIndex (N + 1) m then 1 else 0) -
      tensorPrefixCoeff Eseq N f (e.symm σ)
  by_cases hσ : σ = zeroMultiIndex (N + 1) m
  · subst σ
    have hzsymm : e.symm (zeroMultiIndex (N + 1) m) = z := hiff.mpr rfl
    have hzsymm' :
        e.symm (zeroMultiIndex (N + 1) m) =
          FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N := by
      simpa [z] using hzsymm
    simpa [hzsymm'] using hcoeff
  · have hzne : e.symm σ ≠ z := fun h => hσ (hiff.mp h)
    have hzne' :
        e.symm σ ≠ FiniteOrthonormalEnsemble.tensorPrefixZeroIndex m N := by
      simpa [z] using hzne
    simpa [hσ, hzne'] using hcoeff

theorem gaussianTargetEval_prefixCoefficientModel_one_sub
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω N → ℝ) :
    (prefixCoefficientModel Eseq N
        (fun x : NonemptyTensorPowerType Ω N => 1 - f x)).gaussianTargetEval
      =
    fun x : Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ =>
      1 - (prefixCoefficientModel Eseq N f).gaussianTargetEval x := by
  classical
  let Q := prefixCoefficientModel Eseq N f
  let Qc := prefixCoefficientModel Eseq N
    (fun x : NonemptyTensorPowerType Ω N => 1 - f x)
  funext x
  unfold MultilinearCoefficientModel.gaussianTargetEval
  have hcoeff :
      ∀ σ : MultiIndex (N + 1) m,
        Qc.coeff σ =
          (if σ = zeroMultiIndex (N + 1) m then 1 else 0) - Q.coeff σ := by
    intro σ
    simpa [Q, Qc] using prefixCoefficientModel_one_sub_coeff Eseq f σ
  have hone :
      (∑ σ : MultiIndex (N + 1) m,
          (if σ = zeroMultiIndex (N + 1) m then 1 else 0) *
            gaussianMonomialEval σ x)
        =
      1 := by
    rw [Fintype.sum_eq_single (zeroMultiIndex (N + 1) m)]
    · simp [gaussianMonomialEval, zeroMultiIndex]
    · intro σ hσ
      simp [hσ]
  calc
    (∑ σ : MultiIndex (N + 1) m, Qc.coeff σ * gaussianMonomialEval σ x)
        =
      ∑ σ : MultiIndex (N + 1) m,
        (((if σ = zeroMultiIndex (N + 1) m then 1 else 0) - Q.coeff σ) *
          gaussianMonomialEval σ x) := by
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        rw [hcoeff σ]
    _ =
      (∑ σ : MultiIndex (N + 1) m,
          (if σ = zeroMultiIndex (N + 1) m then 1 else 0) *
            gaussianMonomialEval σ x) -
        ∑ σ : MultiIndex (N + 1) m, Q.coeff σ * gaussianMonomialEval σ x := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro σ _hσ
        ring
    _ =
      1 - ∑ σ : MultiIndex (N + 1) m, Q.coeff σ * gaussianMonomialEval σ x := by
        rw [hone]

theorem gaussianCoefficientScalarTarget_one_sub
    {Pseq : ℕ → FiniteProbabilityMass Ω}
    (Eseq : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (Pseq i) m)
    (f : NonemptyTensorPowerType Ω N → ℝ) :
    gaussianCoefficientScalarTarget Eseq N
        (fun x : NonemptyTensorPowerType Ω N => 1 - f x)
      =
    fun x : Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ =>
      1 - gaussianCoefficientScalarTarget Eseq N f x := by
  simpa [gaussianCoefficientScalarTarget] using
    gaussianTargetEval_prefixCoefficientModel_one_sub Eseq f

theorem rectangularGaussianPairTargetTruncMean_coefficient_one_sub_right
    {X Y : Type*} [Fintype X] [Fintype Y]
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    rectangularGaussianPairTargetTruncMean
        (gaussianCoefficientScalarTarget EX N f)
        (gaussianCoefficientScalarTarget
          EY N (fun y : NonemptyTensorPowerType Y N => 1 - g y))
      =
    rectangularGaussianPairTargetTruncMean
        (gaussianCoefficientScalarTarget EX N f)
        (gaussianCoefficientScalarTarget EY N g) := by
  rw [gaussianCoefficientScalarTarget_one_sub]
  exact FiniteProbabilityMass.rectangularGaussianPairTargetTruncMean_one_sub_right
    (gaussianCoefficientScalarTarget EX N f)
    (gaussianCoefficientScalarTarget EY N g)

theorem rectangularGaussianCoefficientTargetRawProduct_one_sub_right
    {X Y : Type*} [Fintype X] [Fintype Y]
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (joint :
      Measure
        ((Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
          (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)))
    [IsProbabilityMeasure joint]
    (hfst : joint.map Prod.fst =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (hsnd : joint.map Prod.snd =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f
        (fun y : NonemptyTensorPowerType Y N => 1 - g y)
      =
    (marginalLeft (pairTensorPrefixMass PXY N)).avg f -
      rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g := by
  let dim := gaussianCoeffTargetDim (N + 1) m
  let F : (Fin dim → ℝ) → ℝ := gaussianCoefficientScalarTarget EX N f
  let G : (Fin dim → ℝ) → ℝ := gaussianCoefficientScalarTarget EY N g
  have hGcomp :
      gaussianCoefficientScalarTarget EY N
          (fun y : NonemptyTensorPowerType Y N => 1 - g y)
        =
      fun y : Fin dim → ℝ => 1 - G y := by
    simpa [dim, G] using gaussianCoefficientScalarTarget_one_sub EY g
  have hF_meas : Measurable F := by
    simpa [F, dim] using measurable_gaussianCoefficientScalarTarget EX N f
  have hF_int_gauss : Integrable F (gaussianPi dim) := by
    let Q := prefixCoefficientModel EX N f
    simpa [F, dim, gaussianCoefficientScalarTarget, Q] using
      Q.integrable_gaussianTargetEval
  have hF_int_map : Integrable F (joint.map Prod.fst) := by
    simpa [dim, hfst] using hF_int_gauss
  have hF_aesm_map : AEStronglyMeasurable F (joint.map Prod.fst) :=
    hF_meas.aestronglyMeasurable
  have hF_int_joint :
      Integrable
        (fun xy : (Fin dim → ℝ) × (Fin dim → ℝ) => F xy.1)
        joint := by
    have h := hF_int_map
    rw [integrable_map_measure hF_aesm_map measurable_fst.aemeasurable] at h
    simpa [Function.comp_def] using h
  have hFG_int :
      Integrable
        (fun xy : (Fin dim → ℝ) × (Fin dim → ℝ) => F xy.1 * G xy.2)
        joint := by
    simpa [F, G, dim] using
      integrable_rectangularGaussianCoefficientScalarTarget_mul
        PXY EX EY joint hfst hsnd f g
  have hF_integral_eq_gauss :
      (∫ xy : (Fin dim → ℝ) × (Fin dim → ℝ), F xy.1 ∂joint)
        =
      gaussianMean dim F := by
    have hmap := (integral_map measurable_fst.aemeasurable hF_aesm_map).symm
    calc
      (∫ xy : (Fin dim → ℝ) × (Fin dim → ℝ), F xy.1 ∂joint)
          =
        ∫ x : Fin dim → ℝ, F x ∂joint.map Prod.fst := by
          simpa [Function.comp_def] using hmap
      _ =
        gaussianMean dim F := by
          rw [hfst]
  have hF_mean_source :
      gaussianMean dim F =
        (marginalLeft (pairTensorPrefixMass PXY N)).avg f := by
    have hsource :
        gaussianMean dim F =
          (tensorPrefixMass (fun i : ℕ => marginalLeft (PXY i)) N).avg f := by
      simpa [F, dim] using
        gaussianMean_gaussianCoefficientScalarTarget_eq_source_avg EX N f
    have hmarg :=
      pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass PXY N f
    exact hsource.trans hmarg.symm
  calc
    rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f
        (fun y : NonemptyTensorPowerType Y N => 1 - g y)
        =
      ∫ xy : (Fin dim → ℝ) × (Fin dim → ℝ),
        F xy.1 * (1 - G xy.2) ∂joint := by
        simp [rectangularGaussianCoefficientTargetRawProduct,
          rectangularGaussianRawTargetProduct, F, G, dim, hGcomp]
    _ =
      ∫ xy : (Fin dim → ℝ) × (Fin dim → ℝ),
        F xy.1 - F xy.1 * G xy.2 ∂joint := by
        congr 1
        funext xy
        ring
    _ =
      (∫ xy : (Fin dim → ℝ) × (Fin dim → ℝ), F xy.1 ∂joint) -
        ∫ xy : (Fin dim → ℝ) × (Fin dim → ℝ), F xy.1 * G xy.2 ∂joint := by
        rw [integral_sub hF_int_joint hFG_int]
    _ =
      (marginalLeft (pairTensorPrefixMass PXY N)).avg f -
        rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g := by
        rw [hF_integral_eq_gauss, hF_mean_source]
        rfl

/--
The lower (complement) raw-product estimate follows from the upper one: if the finite average of
`f · g` is within `η` of the raw rectangular Gaussian coefficient product, then the same holds for
`f · (1 - g)`.
-/
theorem abs_lowerComplementRawProduct_sub_of_upperRawProduct
    {X Y : Type*} [Fintype X] [Fintype Y]
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (joint :
      Measure
        ((Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ) ×
          (Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)))
    [IsProbabilityMeasure joint]
    (hfst : joint.map Prod.fst =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (hsnd : joint.map Prod.snd =
      gaussianPi (gaussianCoeffTargetDim (N + 1) m))
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    {η : ℝ}
    (hupper :
      |pairAvg (pairTensorPrefixMass PXY N) f g -
          rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g|
        ≤ η) :
    |(pairTensorPrefixMass PXY N).avg
        (fun z : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N =>
          f z.1 * (1 - g z.2)) -
        rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f
          (fun y : NonemptyTensorPowerType Y N => 1 - g y)|
      ≤ η := by
  have hfinite :=
    FiniteProbabilityMass.pairAvg_one_sub_right_eq_marginalLeft_avg_sub_pairAvg
      (pairTensorPrefixMass PXY N) f g
  have hraw :=
    rectangularGaussianCoefficientTargetRawProduct_one_sub_right
      PXY EX EY joint hfst hsnd f g
  calc
    |(pairTensorPrefixMass PXY N).avg
        (fun z : NonemptyTensorPowerType X N × NonemptyTensorPowerType Y N =>
          f z.1 * (1 - g z.2)) -
        rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f
          (fun y : NonemptyTensorPowerType Y N => 1 - g y)|
        =
      |((marginalLeft (pairTensorPrefixMass PXY N)).avg f -
          pairAvg (pairTensorPrefixMass PXY N) f g) -
        ((marginalLeft (pairTensorPrefixMass PXY N)).avg f -
          rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g)| := by
        rw [hfinite, hraw]
    _ =
      |-(pairAvg (pairTensorPrefixMass PXY N) f g -
          rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g)| := by
        congr 1
        ring
    _ =
      |pairAvg (pairTensorPrefixMass PXY N) f g -
          rectangularGaussianCoefficientTargetRawProduct PXY EX EY joint f g| := by
        rw [abs_neg]
    _ ≤ η := hupper

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
