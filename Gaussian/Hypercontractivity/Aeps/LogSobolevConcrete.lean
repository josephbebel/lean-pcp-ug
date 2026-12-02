import Gaussian.Hypercontractivity.Aeps.CancellationClosure
import Gaussian.Hypercontractivity.OU.BoundedReduction
import Gaussian.Hypercontractivity.Coordinate.Scaling
import Gaussian.Hypercontractivity.Coordinate.LogSobolev
import Gaussian.Hypercontractivity.OU.PowerChainRule

/-!
# The smooth entropy bound for the regularized orbit

This file proves `MooGaussianAεSmoothLogSobolevStep` directly from the log-Sobolev inequality for
smooth functions on `Fin n → ℝ` (`mooGaussianCoordinateSmoothLogSobolev_scaled`), and then the
full smooth local step `mooGaussianAεLocalSmoothStep_theorem`.

For the regularized orbit `u = P_t f + ε`, the normalized function `w = u / (1 + ε)` takes values
in `[ε / (1 + ε), 1]` and is again a smooth input, so the log-Sobolev inequality applies to `w^q`;
rescaling gives the bound for `u^q`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

lemma gaussianGrossEntropy_eq_coordinateEntropy
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} {q : ℝ} :
    gaussianGrossEntropy n u q = gaussianEntropyCoord n (fun x => u x ^ q) := by
  rfl

lemma gaussianGrossDirichletEuc_eq_coordinate
    {n : ℕ} {u : (Fin n → ℝ) → ℝ} {q : ℝ} :
    gaussianGrossDirichletEuc n (fun y : Gaussian.GaussianSpaceEuc n => u y.ofLp) q =
      ∫ x, u x ^ (q - 2) * ∑ i : Fin n, (gradient' u x i) ^ (2 : ℕ)
        ∂Gaussian.coordinateGaussian n := by
  rw [gaussianGrossDirichletEuc, Gaussian.gaussianMeasureEuc_eq_map]
  calc
    ∫ x,
        (u x.ofLp) ^ (q - 2) *
          Gaussian.carreduChampSelfEuc (fun y : Gaussian.GaussianSpaceEuc n => u y.ofLp) x
        ∂Measure.map (⇑(Gaussian.euclideanToCoord n)) (Gaussian.coordinateGaussian n)
      =
        ∫ x,
          u x ^ (q - 2) *
            Gaussian.carreduChampSelfEuc (fun y : Gaussian.GaussianSpaceEuc n => u y.ofLp) (WithLp.toLp 2 x)
          ∂Gaussian.coordinateGaussian n := by
            exact
              (MeasureTheory.integral_map_equiv (Gaussian.euclideanToCoord n)
                (fun y : Gaussian.GaussianSpaceEuc n =>
                  u y.ofLp ^ (q - 2) *
                    Gaussian.carreduChampSelfEuc (fun z : Gaussian.GaussianSpaceEuc n => u z.ofLp) y))
    _ =
        ∫ x, u x ^ (q - 2) * ∑ i : Fin n, (gradient' u x i) ^ (2 : ℕ)
          ∂Gaussian.coordinateGaussian n := by
            refine integral_congr_ae ?_
            refine ae_of_all _ ?_
            intro x
            simp [carreduChampSelfEuc_eq_gradient_sq]

lemma gaussianUε_normalized_eq_affine_local
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hden_ne : 1 + ε ≠ 0) :
    (fun x => gaussianUε n f ε t x / (1 + ε)) =
      fun x => (1 / (1 + ε)) * ornsteinUhlenbeck' n t f x + ε / (1 + ε) := by
  funext x
  dsimp [gaussianUε]
  field_simp [hden_ne]

/-- The smooth entropy bound `Ent(u^q) ≤ (q²/2) ∫ u^(q-2) Γ(u) dγ` for `u = P_t f + ε`,
`t ∈ (0, T)`. -/
theorem mooGaussianAεSmoothLogSobolevStep_theorem :
    MooGaussianAεSmoothLogSobolevStep T := by
  intro n f ε hsmooth hε t ht
  let u : (Fin n → ℝ) → ℝ := gaussianUε n f ε t
  let w : (Fin n → ℝ) → ℝ := fun x => u x / (1 + ε)
  let q : ℝ := gaussianGrossQ t
  have hq2 : 2 ≤ q := gaussianGrossQ_two_le_of_mem_Ioo ht

  have hden_pos : 0 < 1 + ε := by linarith
  have hden_ne : 1 + ε ≠ 0 := ne_of_gt hden_pos
  have hu_nonneg : ∀ x, 0 ≤ u x := by
    intro x
    exact add_nonneg (ornsteinUhlenbeck'_nonneg (fun y => (hsmooth.range y).1)) hε.le
  have hu_le : ∀ x, u x ≤ 1 + ε := by
    intro x
    exact add_le_add
      (ornsteinUhlenbeck'_le_one (fun y => (hsmooth.range y).1) (fun y => (hsmooth.range y).2))
      le_rfl
  have hw_eq :
      w = fun x => (1 / (1 + ε)) * ornsteinUhlenbeck' n t f x + ε / (1 + ε) := by
    simpa [w, u] using gaussianUε_normalized_eq_affine_local (n := n) (f := f) (ε := ε) (t := t) hden_ne
  have hou :
      MooGaussianAεSmoothInput n (ornsteinUhlenbeck' n t f) := by
    exact
      mooGaussianAεSmoothInput_of_ornsteinUhlenbeck_of_range01
        hsmooth.smooth.continuous.measurable hsmooth.range ht.1
  have hu_smooth : ContDiff ℝ 1 u := by
    change ContDiff ℝ 1 (fun x => ornsteinUhlenbeck' n t f x + ε)
    exact (hou.smooth.add contDiff_const).of_le
      (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hw :
      MooGaussianAεSmoothInput n w := by
    rw [hw_eq]
    refine hou.affine ?_ ?_ ?_
    · positivity
    · positivity
    · have hsum : (1 + ε)⁻¹ + ε / (1 + ε) = 1 := by
        field_simp [hden_ne]
      simp [hsum]
  have hw_lower : ∀ x, ε / (1 + ε) ≤ w x := by
    intro x
    dsimp [w, u, gaussianUε]
    have hnonneg : 0 ≤ ornsteinUhlenbeck' n t f x := ornsteinUhlenbeck'_nonneg (fun y => (hsmooth.range y).1)
    have : ε ≤ ornsteinUhlenbeck' n t f x + ε := by linarith
    exact (div_le_div_iff_of_pos_right hden_pos).2 this
  have hw_pow :
      MooGaussianAεSmoothInput n (fun x => w x ^ q) := by
    refine hw.rpow_const_of_two_le (c := ε / (1 + ε)) ?_ ?_ hq2
    · have hclow : 0 < ε / (1 + ε) := by positivity
      exact hclow
    · exact hw_lower
  have hwq_lower :
      ∀ x, (ε / (1 + ε)) ^ q ≤ w x ^ q := by
    intro x
    exact Real.rpow_le_rpow (by positivity) (hw_lower x) (by positivity)
  have hcoord :=
    mooGaussianCoordinateSmoothLogSobolev_scaled
      (g := fun x => w x ^ q)
      hw_pow
      (a := (1 + ε) ^ q)
      (c := (ε / (1 + ε)) ^ q)
      (by positivity)
      (by positivity)
      hwq_lower
  have hleft :
      gaussianGrossEntropy n u q =
        gaussianEntropyCoord n (fun x => (1 + ε) ^ q * (w x ^ q)) := by
    rw [gaussianGrossEntropy_eq_coordinateEntropy]
    congr 1
    funext x
    have hu_pos : 0 < gaussianUε n f ε t x := gaussianUε_pos (fun y => (hsmooth.range y).1) hε x
    have hw_mul : (1 + ε) * w x = gaussianUε n f ε t x := by
      dsimp [w, u]
      field_simp [hden_ne]
    calc
      u x ^ q = ((1 + ε) * w x) ^ q := by simpa [u] using congrArg (fun z => z ^ q) hw_mul.symm
      _ = (1 + ε) ^ q * (w x ^ q) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
  have hu_eq :
      (fun y => (1 + ε) ^ q * (w y ^ q)) = fun y => u y ^ q := by
    funext y
    have huy_pos : 0 < u y := gaussianUε_pos (fun z => (hsmooth.range z).1) hε y
    have hw_mul : (1 + ε) * w y = u y := by
      dsimp [w, u]
      field_simp [hden_ne]
    rw [← hw_mul, Real.mul_rpow (by positivity) (by positivity)]
  have hgrad_u :
      ∀ x i, gradient' (fun y => u y ^ q) x i =
        deriv (fun z : ℝ => z ^ q) (u x) * gradient' u x i := by
    intro x i
    have hq1 : ((1 : ℕ) : ℝ) ≤ q := le_trans (by norm_num) hq2
    have hdiff : Differentiable ℝ (fun z : ℝ => z ^ q) := by
      simpa using
        (Real.contDiff_rpow_const_of_le hq1 : ContDiff ℝ 1 (fun z : ℝ => z ^ q)).differentiable
          (by norm_num)
    exact
      Gaussian.gradient_comp_scalar (n := n) (fun z : ℝ => z ^ q) u hdiff
        hu_smooth x i
  have hcoord' :
      gaussianGrossEntropy n u q ≤
        ∫ x,
            (1 / 2 : ℝ) *
              ((∑ i : Fin n, (gradient' (fun y => u y ^ q) x i) ^ (2 : ℕ)) / (u x ^ q))
          ∂Gaussian.coordinateGaussian n := by
    rw [hleft]
    refine hcoord.trans_eq ?_
    refine integral_congr_ae ?_
    refine ae_of_all _ ?_
    intro x
    have hu_eq_x : (1 + ε) ^ q * (w x ^ q) = u x ^ q := by
      simpa using congrFun hu_eq x
    have hgrad_eq :
        ∀ i : Fin n,
          gradient' (fun y => (1 + ε) ^ q * (w y ^ q)) x i =
            gradient' (fun y => u y ^ q) x i := by
      intro i
      exact congrArg (fun h => gradient' h x i) hu_eq
    simp [hu_eq_x, hgrad_eq]
  have henergy_eq :
      ∫ x,
          (1 / 2 : ℝ) *
            ((∑ i : Fin n, (gradient' (fun y => u y ^ q) x i) ^ (2 : ℕ)) / (u x ^ q))
        ∂Gaussian.coordinateGaussian n =
      ((q ^ 2) / 2) * gaussianGrossDirichletEuc n (gaussianUεEuc n f ε t) q := by
    calc
      ∫ x,
          (1 / 2 : ℝ) *
            ((∑ i : Fin n, (gradient' (fun y => u y ^ q) x i) ^ (2 : ℕ)) / (u x ^ q))
        ∂Gaussian.coordinateGaussian n
        =
        ∫ x,
          ((q ^ 2) / 2 : ℝ) *
            (u x ^ (q - 2) * ∑ i : Fin n, (gradient' u x i) ^ (2 : ℕ))
          ∂Gaussian.coordinateGaussian n := by
            refine integral_congr_ae ?_
            refine ae_of_all _ ?_
            intro x
            have hux_pos : 0 < u x := gaussianUε_pos (fun y => (hsmooth.range y).1) hε x
            have hsum :
                ∑ i : Fin n, (gradient' (fun y => u y ^ q) x i) ^ (2 : ℕ) =
                  (deriv (fun z : ℝ => z ^ q) (u x)) ^ (2 : ℕ) *
                    ∑ i : Fin n, (gradient' u x i) ^ (2 : ℕ) := by
              simp [hgrad_u, Finset.mul_sum]
              congr with i
              ring
            change
              (1 / 2 : ℝ) * ((∑ i : Fin n, (gradient' (fun y => u y ^ q) x i) ^ (2 : ℕ)) / (u x ^ q)) =
                ((q ^ 2) / 2 : ℝ) * (u x ^ (q - 2) * ∑ i : Fin n, (gradient' u x i) ^ (2 : ℕ))
            rw [hsum, Real.deriv_rpow_const]
            have hpow :
                u x ^ (q - 1) * u x ^ (q - 1) = u x ^ q * u x ^ (q - 2) := by
              rw [← Real.rpow_add hux_pos, ← Real.rpow_add hux_pos]
              ring_nf
            field_simp [hux_pos.ne']
            rw [pow_two]
            rw [hpow]
            ring
      _ = ((q ^ 2) / 2) *
          ∫ x, u x ^ (q - 2) * ∑ i : Fin n, (gradient' u x i) ^ (2 : ℕ)
            ∂Gaussian.coordinateGaussian n := by
              rw [MeasureTheory.integral_const_mul]
      _ = ((q ^ 2) / 2) * gaussianGrossDirichletEuc n (gaussianUεEuc n f ε t) q := by
            have hdir :
                ∫ x, u x ^ (q - 2) * ∑ i : Fin n, (gradient' u x i) ^ (2 : ℕ)
                  ∂Gaussian.coordinateGaussian n =
                  gaussianGrossDirichletEuc n (gaussianUεEuc n f ε t) q := by
              change
                ∫ x, u x ^ (q - 2) * ∑ i : Fin n, (gradient' u x i) ^ (2 : ℕ)
                  ∂Gaussian.coordinateGaussian n =
                  gaussianGrossDirichletEuc n
                    (fun y : Gaussian.GaussianSpaceEuc n => u y.ofLp) q
              exact (gaussianGrossDirichletEuc_eq_coordinate (u := u) (q := q)).symm
            rw [hdir]
  exact hcoord'.trans_eq henergy_eq

/-- The smooth local step of Gross's argument: for every smooth input `f`, `ε > 0` and
`t ∈ (0, T)` there are `A'`, `D` with `A_ε'(t) = A'`, `A' = q'(t) E[u^q log u] - q(q-1) D` and
`Ent(u^q) ≤ (q²/2) D`, where `u = P_t f + ε` and `q = q(t)`. -/
theorem mooGaussianAεLocalSmoothStep_theorem :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      ∀ t ∈ Set.Ioo (0 : ℝ) T,
        ∃ A' D,
          HasDerivAt (gaussianAε n f ε) A' t ∧
          A' =
            deriv gaussianGrossQ t *
              gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
            gaussianGrossQ t * (gaussianGrossQ t - 1) * D ∧
          gaussianGrossEntropy n (gaussianUε n f ε t) (gaussianGrossQ t) ≤
            ((gaussianGrossQ t) ^ 2 / 2) * D :=
  mooGaussianAεLocalSmoothStep_of_rawDerivative_cancellation_logSobolev
    mooGaussianAεSmoothRawDerivativeStep_theorem
    mooGaussianAεSmoothGeneratorCancellationStep_theorem
    mooGaussianAεSmoothLogSobolevStep_theorem

end

end Gaussian
