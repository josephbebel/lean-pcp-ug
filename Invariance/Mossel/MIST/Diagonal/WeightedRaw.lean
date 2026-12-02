import Invariance.Mossel.MIST.Diagonal.CoefficientRaw
import Invariance.Mossel.MIST.Rectangular.CoefficientProductTruncation
import Invariance.Mossel.MIST.Pair.DiagonalTensorization

/-!
# Diagonal Gaussian raw products and weighted MIST forms

This file connects the diagonal Gaussian coefficient moment computation to the weighted diagonal
product form used after the finite SVD step in the proof of Mossel's Theorem 6.3 (Majority Is
Stablest, MIST).

The argument is algebraic: once a diagonal Gaussian covariance vector `θ` has the same
multi-index products as the weighted source diagonal `W`, the raw Gaussian coefficient product is
the same centered diagonal bilinear form as the finite source product.
-/

namespace Invariance.Mossel

open scoped BigOperators
open MeasureTheory ProbabilityTheory

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

/-- Product-space version of the diagonal bivariate Gaussian coefficient law. -/
def diagonalGaussianProductJoint (n : ℕ) (θ : Fin n → ℝ) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (diagonalBivariateGaussianPi n θ).map
    (fun xy : Fin n → ℝ × ℝ =>
      (Gaussian.projFstPi (n := n) xy, Gaussian.projSndPi (n := n) xy))

/-- The map from coordinatewise Gaussian pairs to the rectangular product space is measurable. -/
theorem measurable_diagonalGaussianProductPairMap (n : ℕ) :
    Measurable
      (fun xy : Fin n → ℝ × ℝ =>
        (Gaussian.projFstPi (n := n) xy, Gaussian.projSndPi (n := n) xy)) := by
  exact Measurable.prodMk
    (Gaussian.measurable_projFstPi (n := n))
    (Gaussian.measurable_projSndPi (n := n))

/--
Rectangular raw products against the product-space diagonal joint law are the
same integrals as diagonal product stability.
-/
theorem rectangularGaussianRawTargetProduct_diagonalGaussianProductJoint
    {n : ℕ} (θ : Fin n → ℝ)
    (F G : (Fin n → ℝ) → ℝ)
    (hF : Measurable F) (hG : Measurable G) :
    rectangularGaussianRawTargetProduct
        (diagonalGaussianProductJoint n θ) F G
      =
    diagonalGaussianProductStability n θ F G := by
  let T : (Fin n → ℝ × ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun xy => (Gaussian.projFstPi (n := n) xy, Gaussian.projSndPi (n := n) xy)
  let H : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ :=
    fun xy => F xy.1 * G xy.2
  have hT : Measurable T :=
    measurable_diagonalGaussianProductPairMap n
  have hH : Measurable H :=
    (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  calc
    rectangularGaussianRawTargetProduct
        (diagonalGaussianProductJoint n θ) F G
        =
      ∫ xy : (Fin n → ℝ) × (Fin n → ℝ), H xy
        ∂((diagonalBivariateGaussianPi n θ).map T) := by
        rfl
    _ =
      ∫ xy : Fin n → ℝ × ℝ, H (T xy)
        ∂diagonalBivariateGaussianPi n θ := by
        exact integral_map hT.aemeasurable hH.aestronglyMeasurable
    _ =
      diagonalGaussianProductStability n θ F G := by
        rfl

end FiniteProbabilityMass

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {N m : ℕ}

/--
Flattened diagonal covariance vector induced by one-coordinate diagonal weights.

The constant-basis Gaussian coordinates are unused by coefficient monomials,
so they are assigned covariance `0`; this keeps the eventual diagonal
covariance operator bounded by the nonconstant singular-value bound `ρ`.
-/
def gaussianCoeffDiagonalTheta
    (w : ℕ → Fin (m + 1) → ℝ) (N : ℕ) :
    Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ :=
  fun r =>
    let p :=
      (finProdFinEquiv (m := N + 1) (n := m + 1)).symm r
    if p.2 = 0 then 0 else w (p.1 : ℕ) p.2

@[simp] theorem gaussianCoeffDiagonalTheta_flatIndex
    (w : ℕ → Fin (m + 1) → ℝ) (N : ℕ)
    (i : Fin (N + 1)) (a : Fin (m + 1)) :
    gaussianCoeffDiagonalTheta w N (gaussianCoeffFlatIndex i a) =
      if a = 0 then 0 else w (i : ℕ) a := by
  simp [gaussianCoeffDiagonalTheta, gaussianCoeffFlatIndex]

/-- The canonical diagonal covariance vector is bounded by the nonconstant weight bound. -/
theorem abs_gaussianCoeffDiagonalTheta_le
    (w : ℕ → Fin (m + 1) → ℝ) (N : ℕ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hw_nonzero :
      ∀ (i : ℕ) (a : Fin (m + 1)), a ≠ 0 → |w i a| ≤ ρ) :
    ∀ r : Fin (gaussianCoeffTargetDim (N + 1) m),
      |gaussianCoeffDiagonalTheta w N r| ≤ ρ := by
  intro r
  let p :=
    (finProdFinEquiv (m := N + 1) (n := m + 1)).symm r
  have hp_eval :
      gaussianCoeffDiagonalTheta w N r =
        if p.2 = 0 then 0 else w (p.1 : ℕ) p.2 := by
    rfl
  rw [hp_eval]
  by_cases hp : p.2 = 0
  · simp [hp, hρ0]
  · rw [ite_eq_right hp]
    exact hw_nonzero (p.1 : ℕ) p.2 hp

/--
The product of the flattened canonical diagonal covariance vector over a
Gaussian multi-index support is the elementary coordinate product over the
nonconstant finite-basis coordinates.
-/
theorem prod_gaussianMultiIndexSupport_gaussianCoeffDiagonalTheta_eq_finprod
    (w : ℕ → Fin (m + 1) → ℝ) (N : ℕ)
    (σ : MultiIndex (N + 1) m) :
    (∏ r ∈ gaussianMultiIndexSupport σ, gaussianCoeffDiagonalTheta w N r)
      =
    ∏ i : Fin (N + 1), if σ i = 0 then 1 else w (i : ℕ) (σ i) := by
  classical
  unfold gaussianMultiIndexSupport
  rw [Finset.prod_map]
  have hrewrite :
      (∏ i : Fin (N + 1), if σ i = 0 then 1 else w (i : ℕ) (σ i))
        =
      ∏ i : Fin (N + 1), if σ i ≠ 0 then w (i : ℕ) (σ i) else 1 := by
    refine Finset.prod_congr rfl ?_
    intro i _hi
    by_cases hi : σ i = 0 <;> simp [hi]
  rw [hrewrite]
  rw [← Finset.prod_filter]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have hnonzero : σ i ≠ 0 := by
    simpa using hi
  change gaussianCoeffDiagonalTheta w N (gaussianCoeffFlatIndex i (σ i)) = _
  rw [gaussianCoeffDiagonalTheta_flatIndex]
  simp [hnonzero]

/--
The recursive tensor-prefix diagonal weight is the same product over the
`Fin (N+1)` reindexing of the tensor index.
-/
theorem pairTensorPrefixDiagonalWeight_eq_finprod
    (w : ℕ → Fin (m + 1) → ℝ)
    (hw_zero : ∀ i : ℕ, w i 0 = 1) :
    ∀ (N : ℕ) (a : NonemptyTensorPowerType (Fin (m + 1)) N),
      pairTensorPrefixDiagonalWeight w N a =
        ∏ i : Fin (N + 1),
          if (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) N a) i = 0 then
            1
          else
            w (i : ℕ)
              ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                (Fin (m + 1)) N a) i)
  | 0, a => by
      rw [Fin.prod_univ_one]
      have hval :
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
            (Fin (m + 1)) 0 a) 0 = a := by
        rfl
      rw [hval]
      by_cases ha : a = (0 : Fin (m + 1))
      · subst a
        simp [pairTensorPrefixDiagonalWeight, hw_zero 0]
      · let a0 : Fin (m + 1) := a
        have ha0 : a0 ≠ 0 := ha
        change w 0 a0 = if a0 = 0 then 1 else w 0 a0
        simp [ha0]
  | N + 1, a => by
      let wtail : ℕ → Fin (m + 1) → ℝ := fun i : ℕ => w (i + 1)
      have htail :=
        pairTensorPrefixDiagonalWeight_eq_finprod wtail
          (fun i : ℕ => hw_zero (i + 1)) N a.2
      have hzero :
          (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
              (Fin (m + 1)) (N + 1) a) 0 = a.1 := by
        rfl
      have hsucc :
          ∀ i : Fin (N + 1),
            (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                (Fin (m + 1)) (N + 1) a) i.succ =
              (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                (Fin (m + 1)) N a.2) i := by
        intro i
        rfl
      have htail_prod :
          (∏ i : Fin (N + 1),
              if (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                  (Fin (m + 1)) (N + 1) a) i.succ = 0 then
                1
              else
                w (i.succ : Fin ((N + 1) + 1))
                  ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                    (Fin (m + 1)) (N + 1) a) i.succ))
            =
          ∏ i : Fin (N + 1),
              if (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                  (Fin (m + 1)) N a.2) i = 0 then
                1
              else
                w (i + 1)
                  ((FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
                    (Fin (m + 1)) N a.2) i) := by
        refine Finset.prod_congr rfl ?_
        intro i _hi
        rw [hsucc i]
        simp
      rw [Fin.prod_univ_succ]
      rw [hzero]
      rw [htail_prod]
      by_cases hhead : a.1 = 0
      · simp [pairTensorPrefixDiagonalWeight, hhead, wtail, htail, hw_zero 0]
      · simp [pairTensorPrefixDiagonalWeight, hhead, wtail, htail]

/--
Canonical flattened covariance products agree with the tensorized SVD source
weight.
-/
theorem prod_gaussianMultiIndexSupport_gaussianCoeffDiagonalTheta_eq_pairTensorPrefixWeight
    (w : ℕ → Fin (m + 1) → ℝ)
    (hw_zero : ∀ i : ℕ, w i 0 = 1) (N : ℕ)
    (σ : MultiIndex (N + 1) m) :
    (∏ r ∈ gaussianMultiIndexSupport σ, gaussianCoeffDiagonalTheta w N r)
      =
    pairTensorPrefixMultiIndexWeight w N σ := by
  classical
  let e :=
    FiniteProbabilityMass.nonemptyTensorPowerFinEquiv (Fin (m + 1)) N
  let a : NonemptyTensorPowerType (Fin (m + 1)) N := e.symm σ
  have he : e a = σ := by
    dsimp [a, e]
    exact (FiniteProbabilityMass.nonemptyTensorPowerFinEquiv
      (Fin (m + 1)) N).apply_symm_apply σ
  calc
    (∏ r ∈ gaussianMultiIndexSupport σ, gaussianCoeffDiagonalTheta w N r)
        =
      ∏ r ∈ gaussianMultiIndexSupport (e a),
        gaussianCoeffDiagonalTheta w N r := by
        rw [he]
    _ =
      ∏ i : Fin (N + 1), if (e a) i = 0 then 1 else w (i : ℕ) ((e a) i) := by
        simpa [e] using
          prod_gaussianMultiIndexSupport_gaussianCoeffDiagonalTheta_eq_finprod
            w N (e a)
    _ =
      pairTensorPrefixDiagonalWeight w N a := by
        exact (pairTensorPrefixDiagonalWeight_eq_finprod w hw_zero N a).symm
    _ =
      pairTensorPrefixMultiIndexWeight w N σ := by
        have h :=
          pairTensorPrefixMultiIndexWeight_nonemptyTensorPowerFinEquiv w N a
        rw [he] at h
        exact h.symm

/--
Raw diagonal Gaussian coefficient products collapse to the weighted centered
bilinear form whenever the diagonal covariance products agree with the
multi-index weight `W`.
-/
theorem integral_diagonalBivariateGaussianPi_gaussianTargetEval_eq_weightedBilinear
    (θ : Fin (gaussianCoeffTargetDim N m) → ℝ)
    (Q R : MultilinearCoefficientModel N m)
    (W : MultiIndex N m → ℝ)
    (hθW :
      ∀ σ : MultiIndex N m,
        (∏ r ∈ gaussianMultiIndexSupport σ, θ r) = W σ) :
    (∫ xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ,
        Q.gaussianTargetEval (Gaussian.projFstPi xy) *
          R.gaussianTargetEval (Gaussian.projSndPi xy)
        ∂diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ)
      =
    Q.meanCoeff * R.meanCoeff +
      MultilinearCoefficientModel.diagonalCenteredBilinear Q R W := by
  classical
  let z : MultiIndex N m := zeroMultiIndex N m
  have hWzero : W z = 1 := by
    have hsupport :
        gaussianMultiIndexSupport z = ∅ :=
      (gaussianMultiIndexSupport_eq_empty_iff z).2 rfl
    have h := hθW z
    simpa [z, hsupport] using h.symm
  have hsumW :
      (∑ σ : MultiIndex N m,
          Q.coeff σ * R.coeff σ *
            (∏ r ∈ gaussianMultiIndexSupport σ, θ r))
        =
      ∑ σ : MultiIndex N m, Q.coeff σ * R.coeff σ * W σ := by
    refine Finset.sum_congr rfl ?_
    intro σ _hσ
    rw [hθW σ]
  have hsplit :
      (∑ σ : MultiIndex N m, Q.coeff σ * R.coeff σ * W σ)
        =
      (∑ σ : MultiIndex N m,
        ((if σ = z then Q.coeff z * R.coeff z else 0) +
          (if σ = z then 0 else W σ * Q.coeff σ * R.coeff σ))) := by
    refine Finset.sum_congr rfl ?_
    intro σ _hσ
    by_cases hσ : σ = z
    · simp [hσ, z, hWzero]
    · simp [hσ]
      ring
  have hconst :
      (∑ σ : MultiIndex N m,
        if σ = z then Q.coeff z * R.coeff z else 0)
        =
      Q.coeff z * R.coeff z := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro σ _hσ hσz
      simp [hσz]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ z))
  calc
    (∫ xy : Fin (gaussianCoeffTargetDim N m) → ℝ × ℝ,
        Q.gaussianTargetEval (Gaussian.projFstPi xy) *
          R.gaussianTargetEval (Gaussian.projSndPi xy)
        ∂diagonalBivariateGaussianPi (gaussianCoeffTargetDim N m) θ)
        =
      ∑ σ : MultiIndex N m,
        Q.coeff σ * R.coeff σ *
          (∏ r ∈ gaussianMultiIndexSupport σ, θ r) := by
        exact
          integral_diagonalBivariateGaussianPi_gaussianTargetEval_mul_gaussianTargetEval_diagonal
            θ Q R
    _ =
      ∑ σ : MultiIndex N m, Q.coeff σ * R.coeff σ * W σ :=
        hsumW
    _ =
      (∑ σ : MultiIndex N m,
        ((if σ = z then Q.coeff z * R.coeff z else 0) +
          (if σ = z then 0 else W σ * Q.coeff σ * R.coeff σ))) :=
        hsplit
    _ =
      (∑ σ : MultiIndex N m,
        if σ = z then Q.coeff z * R.coeff z else 0) +
        (∑ σ : MultiIndex N m,
          if σ = z then 0 else W σ * Q.coeff σ * R.coeff σ) := by
        rw [Finset.sum_add_distrib]
    _ =
      Q.meanCoeff * R.meanCoeff +
        MultilinearCoefficientModel.diagonalCenteredBilinear Q R W := by
        rw [hconst]
        rfl

/--
The product-space diagonal Gaussian joint evaluates coefficient targets as the
same weighted centered bilinear form.
-/
theorem rectangularGaussianRawTargetProduct_diagonalGaussianProductJoint_gaussianTargetEval
    (θ : Fin (gaussianCoeffTargetDim N m) → ℝ)
    (Q R : MultilinearCoefficientModel N m)
    (W : MultiIndex N m → ℝ)
    (hθW :
      ∀ σ : MultiIndex N m,
        (∏ r ∈ gaussianMultiIndexSupport σ, θ r) = W σ) :
    FiniteProbabilityMass.rectangularGaussianRawTargetProduct
        (FiniteProbabilityMass.diagonalGaussianProductJoint
          (gaussianCoeffTargetDim N m) θ)
        Q.gaussianTargetEval R.gaussianTargetEval
      =
    Q.meanCoeff * R.meanCoeff +
      MultilinearCoefficientModel.diagonalCenteredBilinear Q R W := by
  rw [FiniteProbabilityMass.rectangularGaussianRawTargetProduct_diagonalGaussianProductJoint]
  · exact
      integral_diagonalBivariateGaussianPi_gaussianTargetEval_eq_weightedBilinear
        θ Q R W hθW
  · exact Q.measurable_gaussianTargetEval
  · exact R.measurable_gaussianTargetEval

/--
For the left/right coefficient targets of a pair source, a diagonal Gaussian covariance with
multi-index products `W` gives the weighted diagonal raw product form used by the pair MIST
smoothing step.
-/
theorem rectangularGaussianCoefficientTargetRawProduct_diagonalGaussianProductJoint_eq_weightedRawForm
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (N : ℕ)
    (θ : Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)
    (W : MultiIndex (N + 1) m → ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hθW :
      ∀ σ : MultiIndex (N + 1) m,
        (∏ r ∈ gaussianMultiIndexSupport σ, θ r) = W σ) :
    rectangularGaussianCoefficientTargetRawProduct PXY EX EY
        (FiniteProbabilityMass.diagonalGaussianProductJoint
          (gaussianCoeffTargetDim (N + 1) m) θ)
        f g
      =
    pairBonamiWeightedDiagonalRawProductForm EX EY N W f g := by
  let px : ℕ → FiniteProbabilityMass X := fun i : ℕ => marginalLeft (PXY i)
  let py : ℕ → FiniteProbabilityMass Y := fun i : ℕ => marginalRight (PXY i)
  let Q := pairLeftSourceModel EX N f
  let R := pairRightSourceModel EY N g
  have hQmean :
      (FiniteProbabilityMass.tensorPrefixMass px N).avg f = Q.meanCoeff := by
    let Esource := sequenceEnsemble EX
    have hcoeff :
        (FiniteProbabilityMass.tensorPrefixMass px N).avg
            (Q.tensorPrefixEval px Esource)
          =
        Q.meanCoeff :=
      MultilinearCoefficientModel.avg_tensorPrefixEval_eq_meanCoeff
        Q px Esource
    have heval :
        Q.tensorPrefixEval px Esource = f := by
      simpa [Q, Esource, pairLeftSourceModel] using
        tensorPrefixEval_prefixCoefficientModel EX N f
    rw [← heval]
    exact hcoeff
  have hRmean :
      (FiniteProbabilityMass.tensorPrefixMass py N).avg g = R.meanCoeff := by
    let Esource := sequenceEnsemble EY
    have hcoeff :
        (FiniteProbabilityMass.tensorPrefixMass py N).avg
            (R.tensorPrefixEval py Esource)
          =
        R.meanCoeff :=
      MultilinearCoefficientModel.avg_tensorPrefixEval_eq_meanCoeff
        R py Esource
    have heval :
        R.tensorPrefixEval py Esource = g := by
      simpa [R, Esource, pairRightSourceModel] using
        tensorPrefixEval_prefixCoefficientModel EY N g
    rw [← heval]
    exact hcoeff
  have hgauss :
      rectangularGaussianCoefficientTargetRawProduct PXY EX EY
          (FiniteProbabilityMass.diagonalGaussianProductJoint
            (gaussianCoeffTargetDim (N + 1) m) θ)
          f g
        =
      Q.meanCoeff * R.meanCoeff +
        MultilinearCoefficientModel.diagonalCenteredBilinear Q R W := by
    simpa [rectangularGaussianCoefficientTargetRawProduct,
      gaussianCoefficientScalarTarget, Q, R, pairLeftSourceModel, pairRightSourceModel] using
      rectangularGaussianRawTargetProduct_diagonalGaussianProductJoint_gaussianTargetEval
        θ Q R W hθW
  have hform :
      pairBonamiWeightedDiagonalRawProductForm EX EY N W f g =
        Q.meanCoeff * R.meanCoeff +
          MultilinearCoefficientModel.diagonalCenteredBilinear Q R W := by
    simp [pairBonamiWeightedDiagonalRawProductForm, pairBonamiMeanProduct,
      Q, R, px, py, pairLeftSourceModel, pairRightSourceModel,
      hQmean, hRmean]
  exact hgauss.trans hform.symm

/--
Exact raw-product matching between the finite diagonal source product and the
diagonal Gaussian coefficient target.
-/
theorem pairBonamiRawProductAvg_eq_rectangularGaussianCoefficientTargetRawProduct_diagonal
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ)
    (hw_zero : ∀ i : ℕ, w i 0 = 1)
    (H : PairCoordinateDiagonalBasis PXY EX EY w)
    (N : ℕ)
    (θ : Fin (gaussianCoeffTargetDim (N + 1) m) → ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ)
    (hθW :
      ∀ σ : MultiIndex (N + 1) m,
        (∏ r ∈ gaussianMultiIndexSupport σ, θ r) =
          pairTensorPrefixMultiIndexWeight w N σ) :
    pairBonamiRawProductAvg PXY N f g =
      rectangularGaussianCoefficientTargetRawProduct PXY EX EY
        (FiniteProbabilityMass.diagonalGaussianProductJoint
          (gaussianCoeffTargetDim (N + 1) m) θ)
        f g := by
  have hfinite :=
    pairBonamiRawProductAvg_eq_weightedDiagonalRawProductForm_of_coordinateDiagonalBasis
      PXY EX EY w hw_zero H N f g
  have hgauss :=
    rectangularGaussianCoefficientTargetRawProduct_diagonalGaussianProductJoint_eq_weightedRawForm
      PXY EX EY N θ (pairTensorPrefixMultiIndexWeight w N) f g hθW
  exact hfinite.trans hgauss.symm

/--
Exact raw-product matching for the canonical diagonal Gaussian coefficient
law generated by the one-coordinate diagonal weights.
-/
theorem pairBonamiRawProductAvg_eq_rectangularGaussianCoefficientTargetRawProduct_canonicalDiagonal
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ)
    (hw_zero : ∀ i : ℕ, w i 0 = 1)
    (H : PairCoordinateDiagonalBasis PXY EX EY w)
    (N : ℕ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    pairBonamiRawProductAvg PXY N f g =
      rectangularGaussianCoefficientTargetRawProduct PXY EX EY
        (FiniteProbabilityMass.diagonalGaussianProductJoint
          (gaussianCoeffTargetDim (N + 1) m)
          (gaussianCoeffDiagonalTheta w N))
        f g := by
  exact
    pairBonamiRawProductAvg_eq_rectangularGaussianCoefficientTargetRawProduct_diagonal
      PXY EX EY w hw_zero H N (gaussianCoeffDiagonalTheta w N) f g
      (prod_gaussianMultiIndexSupport_gaussianCoeffDiagonalTheta_eq_pairTensorPrefixWeight
        w hw_zero N)

/--
Bonami-smoothed exact raw-product matching for the canonical diagonal Gaussian
coefficient law.  This is the `χ` input of the MIST proof before paying any
truncation/clamping budget.
-/
theorem pairBonamiSmoothedProductAvg_eq_rectangularGaussianCoefficientTargetRawProduct_canonicalDiagonal
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (w : ℕ → Fin (m + 1) → ℝ)
    (hw_zero : ∀ i : ℕ, w i 0 = 1)
    (H : PairCoordinateDiagonalBasis PXY EX EY w)
    (N : ℕ) (γ : ℝ)
    (f : NonemptyTensorPowerType X N → ℝ)
    (g : NonemptyTensorPowerType Y N → ℝ) :
    pairBonamiSmoothedProductAvg PXY
        (fun i : ℕ => marginalLeft (PXY i))
        (fun i : ℕ => marginalRight (PXY i)) N γ f g
      =
      rectangularGaussianCoefficientTargetRawProduct PXY EX EY
        (FiniteProbabilityMass.diagonalGaussianProductJoint
          (gaussianCoeffTargetDim (N + 1) m)
          (gaussianCoeffDiagonalTheta w N))
        (pairBonamiSmoothedLeft
          (fun i : ℕ => marginalLeft (PXY i)) N γ f)
        (pairBonamiSmoothedRight
          (fun i : ℕ => marginalRight (PXY i)) N γ g) := by
  let smF :=
    pairBonamiSmoothedLeft (fun i : ℕ => marginalLeft (PXY i)) N γ f
  let smG :=
    pairBonamiSmoothedRight (fun i : ℕ => marginalRight (PXY i)) N γ g
  have hraw :=
    pairBonamiRawProductAvg_eq_rectangularGaussianCoefficientTargetRawProduct_canonicalDiagonal
      PXY EX EY w hw_zero H N smF smG
  simpa [pairBonamiSmoothedProductAvg, pairBonamiRawProductAvg,
    FiniteProbabilityMass.pairAvg, smF, smG] using hraw

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
