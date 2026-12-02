import UniqueGames.EldanMoshkovitz.ProjectedHermite.Polynomial
import UniqueGames.EldanMoshkovitz.Radial.PolynomialCollapse

/-!
# Radialized projected-Hermite kernel

The `h₃` term in Proposition 6.2.1 of Eldan–Moshkovitz integrates the projected-Hermite kernel
against two Gaussian source variables.  Replacing the sources by their directions does not leave
the Hermite tensor unchanged: every monomial acquires the Gaussian moment of the radius to its
degree.  This file computes that radialization exactly, keeping the full projected tensor
kernel, and concludes (`exists_projectedHermiteKernel_gaussian_zonal`) that the Gaussian `h₃`
pairing equals a spherical pairing against a zonal kernel `q(⟨x, y⟩)` with `deg q ≤ k`.

The first step is covariance.  A radialized Hermite tensor entry is the Gaussian-radius average
of the Hermite tensor entry.  A scalar radius commutes with an orthogonal map, so the radialized
tensor transforms like the Hermite tensor and its projected kernel is rotation invariant.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-! ## Scalar-radius evaluation of a finite polynomial -/

lemma eval_radialNorm_smul_support_sum {N : ℕ}
    (p : MvPolynomial (Fin N) ℝ) (x u : Fin N → ℝ) :
    MvPolynomial.eval (fun i => radialNorm u * x i) p =
      ∑ d ∈ p.support,
        p.coeff d * radialNorm u ^ (d.sum fun _ e => e) *
          ∏ i : Fin N, x i ^ d i := by
  calc
    MvPolynomial.eval (fun i => radialNorm u * x i) p =
        MvPolynomial.eval (fun i => radialNorm u * x i)
          (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d)) :=
      congrArg (MvPolynomial.eval (fun i => radialNorm u * x i)) p.as_sum
    _ = ∑ d ∈ p.support,
        p.coeff d * radialNorm u ^ (d.sum fun _ e => e) *
          ∏ i : Fin N, x i ^ d i := by
      simp only [map_sum, MvPolynomial.eval_monomial]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finsupp.prod_fintype]
      · simp_rw [mul_pow]
        rw [Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum Finset.univ (fun i => d i)]
        rw [← Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)]
        ring
      · intro i
        exact pow_zero (radialNorm u * x i)

lemma integrable_eval_radialNorm_smul
    {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    Integrable
      (fun u : Fin N → ℝ =>
        MvPolynomial.eval (fun i => radialNorm u * x i) p)
      (gaussianPi N) := by
  rw [show (fun u => MvPolynomial.eval (fun i => radialNorm u * x i) p) =
      fun u => ∑ d ∈ p.support,
        p.coeff d * radialNorm u ^ (d.sum fun _ e => e) *
          ∏ i : Fin N, x i ^ d i by
    funext u
    exact eval_radialNorm_smul_support_sum p x u]
  apply integrable_finsetSum
  intro d hd
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (integrable_radialNorm_pow_gaussianPi
      (N := N) (q := d.sum fun _ e => e)).const_mul
        (p.coeff d * ∏ i : Fin N, x i ^ d i)

/-- Averaging `p(|u| x)` over a standard Gaussian `u` gives `radializeMvPolynomial p` evaluated
at `x`. -/
theorem integral_eval_radialNorm_smul_eq_eval_radializeMvPolynomial
    {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    ∫ u : Fin N → ℝ,
        MvPolynomial.eval (fun i => radialNorm u * x i) p ∂(gaussianPi N) =
      MvPolynomial.eval x (radializeMvPolynomial p) := by
  rw [show (fun u => MvPolynomial.eval (fun i => radialNorm u * x i) p) =
      fun u => ∑ d ∈ p.support,
        p.coeff d * radialNorm u ^ (d.sum fun _ e => e) *
          ∏ i : Fin N, x i ^ d i by
    funext u
    exact eval_radialNorm_smul_support_sum p x u]
  rw [MeasureTheory.integral_finsetSum p.support]
  · rw [eval_radializeMvPolynomial]
    apply Finset.sum_congr rfl
    intro d hd
    calc
      ∫ u : Fin N → ℝ,
          p.coeff d * radialNorm u ^ (d.sum fun _ e => e) *
            ∏ i : Fin N, x i ^ d i ∂(gaussianPi N) =
        ∫ u : Fin N → ℝ,
          (p.coeff d * ∏ i : Fin N, x i ^ d i) *
            radialNorm u ^ (d.sum fun _ e => e) ∂(gaussianPi N) := by
          apply integral_congr_ae
          filter_upwards [] with u
          ring
      _ = (p.coeff d * ∏ i : Fin N, x i ^ d i) *
          ∫ u : Fin N → ℝ, radialNorm u ^ (d.sum fun _ e => e)
            ∂(gaussianPi N) := by rw [integral_const_mul]
      _ = (p.coeff d * radialMoment N (d.sum fun _ e => e)) *
          ∏ i : Fin N, x i ^ d i := by
        simp only [radialMoment]
        ring
  · intro d hd
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (integrable_radialNorm_pow_gaussianPi
        (N := N) (q := d.sum fun _ e => e)).const_mul
          (p.coeff d * ∏ i : Fin N, x i ^ d i)

/-! ## Radialized Hermite tensor -/

/-- The Hermite tensor after integrating the ordinary Gaussian radius in each monomial. -/
def radializedHermiteTensorEntry {n k : ℕ}
    (x : Fin n → ℝ) (I : Fin k → Fin n) : ℝ :=
  MvPolynomial.eval x
    (radializeMvPolynomial (hermiteMultiPolynomial (multIdx I)))

lemma radializedHermiteTensorEntry_eq_integral {n k : ℕ}
    (x : Fin n → ℝ) (I : Fin k → Fin n) :
    radializedHermiteTensorEntry (k := k) x I =
      ∫ u : Fin n → ℝ,
        hermiteTensorEntry (k := k) (fun i => radialNorm u * x i) I
        ∂(gaussianPi n) := by
  unfold radializedHermiteTensorEntry
  rw [← integral_eval_radialNorm_smul_eq_eval_radializeMvPolynomial
    (hermiteMultiPolynomial (multIdx I)) x]
  apply integral_congr_ae
  filter_upwards [] with u
  simpa only [hermiteTensorEntry] using
    eval_hermiteMultiPolynomial (multIdx I) (fun i => radialNorm u * x i)

lemma integrable_radializedHermite_source {n k : ℕ}
    (x : Fin n → ℝ) (I : Fin k → Fin n) :
    Integrable
      (fun u : Fin n → ℝ =>
        hermiteTensorEntry (k := k) (fun i => radialNorm u * x i) I)
      (gaussianPi n) := by
  convert integrable_eval_radialNorm_smul
      (hermiteMultiPolynomial (multIdx I)) x using 1
  funext u
  simpa only [hermiteTensorEntry] using
    (eval_hermiteMultiPolynomial (multIdx I)
      (fun i => radialNorm u * x i)).symm

/-- The radialized Hermite tensor has the same orthogonal covariance as the Hermite tensor. -/
theorem radializedHermiteTensorEntry_mulVec_transpose {n k : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : IsCoIsometry Q)
    (x : Fin n → ℝ) :
    radializedHermiteTensorEntry (k := k) (Q *ᵥ x) =
      applyTensor Q.transpose (radializedHermiteTensorEntry (k := k) x) := by
  funext I
  rw [radializedHermiteTensorEntry_eq_integral]
  have hscale (u : Fin n → ℝ) :
      (fun i => radialNorm u * (Q *ᵥ x) i) =
        Q *ᵥ (fun i => radialNorm u * x i) := by
    funext i
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  calc
    ∫ u : Fin n → ℝ,
        hermiteTensorEntry (k := k) (fun i => radialNorm u * (Q *ᵥ x) i) I
        ∂(gaussianPi n) =
      ∫ u : Fin n → ℝ,
        applyTensor Q.transpose
          (hermiteTensorEntry (k := k) (fun i => radialNorm u * x i)) I
        ∂(gaussianPi n) := by
          apply integral_congr_ae
          filter_upwards [] with u
          rw [hscale u, hermiteTensorEntry_mulVec_transpose hQ]
    _ = applyTensor Q.transpose
        (fun J => ∫ u : Fin n → ℝ,
          hermiteTensorEntry (k := k) (fun i => radialNorm u * x i) J
          ∂(gaussianPi n)) I := by
      simp only [applyTensor]
      rw [MeasureTheory.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro J hJ
        rw [integral_mul_const]
      · intro J hJ
        exact (integrable_radializedHermite_source x J).mul_const _
    _ = applyTensor Q.transpose
        (radializedHermiteTensorEntry (k := k) x) I := by
      congr 1
      funext J
      exact (radializedHermiteTensorEntry_eq_integral x J).symm

/-! ## The radialized projected kernel -/

/-- The projected-Hermite kernel after independently radializing its two source tensors. -/
def radializedProjectedHermiteKernel {n k : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∫ θ : Fin n → ℝ,
    ∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix θ) (radializedHermiteTensorEntry (k := k) x) I *
        applyTensor (projPerpMatrix θ) (radializedHermiteTensorEntry (k := k) y) I
      ∂(sphereLaw n)

lemma measurable_radializedProjectedHermiteKernel_integrand {n k : ℕ}
    (x y : Fin n → ℝ) :
    Measurable (fun θ : Fin n → ℝ =>
      ∑ I : Fin k → Fin n,
        applyTensor (projPerpMatrix θ) (radializedHermiteTensorEntry (k := k) x) I *
          applyTensor (projPerpMatrix θ) (radializedHermiteTensorEntry (k := k) y) I) := by
  exact Finset.measurable_fun_sum Finset.univ fun I _ =>
    (measurable_applyTensor_projPerpMatrix (radializedHermiteTensorEntry x) I).mul
      (measurable_applyTensor_projPerpMatrix (radializedHermiteTensorEntry y) I)

/-- The radialized projected-Hermite kernel remains invariant under simultaneous rotations. -/
theorem radializedProjectedHermiteKernel_invariant {n k : ℕ} :
    ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsCoIsometry Q → ∀ a b : Fin n → ℝ,
      radializedProjectedHermiteKernel (k := k) (Q *ᵥ a) (Q *ᵥ b) =
        radializedProjectedHermiteKernel (k := k) a b := by
  intro Q hQ a b
  let G : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix θ)
          (radializedHermiteTensorEntry (k := k) (Q *ᵥ a)) I *
        applyTensor (projPerpMatrix θ)
          (radializedHermiteTensorEntry (k := k) (Q *ᵥ b)) I
  let G0 : (Fin n → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix θ) (radializedHermiteTensorEntry (k := k) a) I *
        applyTensor (projPerpMatrix θ) (radializedHermiteTensorEntry (k := k) b) I
  have hG : Measurable G := by
    dsimp [G]
    exact measurable_radializedProjectedHermiteKernel_integrand _ _
  have hchange := integral_comp_mulVec_sphereLaw (n := n) hQ hG
  have hconj (θ : Fin n → ℝ) :
      Q * projPerpMatrix θ * Q.transpose =
        projPerpMatrix (Q *ᵥ θ) := by
    simpa [Matrix.transpose_transpose] using
      (transpose_mul_projPerpMatrix_mul
        (Q := Q.transpose) (isCoIsometry_transpose hQ) θ)
  have hmat (θ : Fin n → ℝ) :
      Q.transpose * projPerpMatrix (Q *ᵥ θ) =
        projPerpMatrix θ * Q.transpose := by
    calc
      Q.transpose * projPerpMatrix (Q *ᵥ θ) =
          Q.transpose * (Q * projPerpMatrix θ * Q.transpose) := by rw [hconj]
      _ = (Q.transpose * Q) * projPerpMatrix θ * Q.transpose := by
        simp only [Matrix.mul_assoc]
      _ = projPerpMatrix θ * Q.transpose := by
        rw [mul_eq_one_comm.1 hQ, Matrix.one_mul]
  have hH (x : Fin n → ℝ) :
      radializedHermiteTensorEntry (k := k) (Q *ᵥ x) =
        applyTensor Q.transpose (radializedHermiteTensorEntry (k := k) x) :=
    radializedHermiteTensorEntry_mulVec_transpose hQ x
  have hproject (x : Fin n → ℝ) (θ : Fin n → ℝ) :
      applyTensor (projPerpMatrix (Q *ᵥ θ))
          (radializedHermiteTensorEntry (k := k) (Q *ᵥ x)) =
        applyTensor Q.transpose
          (applyTensor (projPerpMatrix θ)
            (radializedHermiteTensorEntry (k := k) x)) := by
    rw [hH]
    rw [applyTensor_comp]
    rw [hmat]
    rw [← applyTensor_comp]
  have hGcomp : ∀ θ : Fin n → ℝ, G (Q *ᵥ θ) = G0 θ := by
    intro θ
    dsimp [G, G0]
    calc
      ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix (Q *ᵥ θ))
              (radializedHermiteTensorEntry (k := k) (Q *ᵥ a)) I *
            applyTensor (projPerpMatrix (Q *ᵥ θ))
              (radializedHermiteTensorEntry (k := k) (Q *ᵥ b)) I =
        ∑ I : Fin k → Fin n,
          applyTensor Q.transpose
              (applyTensor (projPerpMatrix θ)
                (radializedHermiteTensorEntry (k := k) a)) I *
            applyTensor Q.transpose
              (applyTensor (projPerpMatrix θ)
                (radializedHermiteTensorEntry (k := k) b)) I := by
          apply Finset.sum_congr rfl
          intro I hI
          rw [hproject a θ, hproject b θ]
      _ = ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ) (radializedHermiteTensorEntry (k := k) a) I *
            applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) b) I := by
        exact sum_mul_applyTensor_transpose_coisometry hQ _ _
  calc
    radializedProjectedHermiteKernel (k := k) (Q *ᵥ a) (Q *ᵥ b) =
        ∫ θ : Fin n → ℝ, G θ ∂(sphereLaw n) := by rfl
    _ = ∫ θ : Fin n → ℝ, G (Q *ᵥ θ) ∂(sphereLaw n) := by
      exact hchange.symm
    _ = ∫ θ : Fin n → ℝ, G0 θ ∂(sphereLaw n) := by
      apply integral_congr_ae
      filter_upwards [] with θ
      exact hGcomp θ
    _ = radializedProjectedHermiteKernel (k := k) a b := by rfl

/-! ## Polynomial sections of the radialized kernel -/

/-- The explicit second-slot polynomial section of the radialized projected kernel. -/
def radializedProjectedHermiteSectionPolynomial {n k : ℕ}
    (x : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n,
    MvPolynomial.C
      (∫ θ : Fin n → ℝ,
        applyTensor (projPerpMatrix θ)
            (radializedHermiteTensorEntry (k := k) x) I *
          ∏ j : Fin k, projPerpMatrix θ (J j) (I j) ∂sphereLaw n) *
      radializeMvPolynomial (hermiteMultiPolynomial (multIdx J))

lemma totalDegree_radializedProjectedHermiteSectionPolynomial_le {n k : ℕ}
    (x : Fin n → ℝ) :
    (radializedProjectedHermiteSectionPolynomial (k := k) x).totalDegree ≤ k := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro I hI
  apply MvPolynomial.totalDegree_finsetSum_le
  intro J hJ
  calc
    (MvPolynomial.C _ *
        radializeMvPolynomial (hermiteMultiPolynomial (multIdx J))).totalDegree ≤
        (MvPolynomial.C _).totalDegree +
          (radializeMvPolynomial
            (hermiteMultiPolynomial (multIdx J))).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + (hermiteMultiPolynomial (multIdx J)).totalDegree := by
      exact add_le_add
        (by rw [MvPolynomial.totalDegree_C])
        (totalDegree_radializeMvPolynomial_le _)
    _ ≤ 0 + ∑ i : Fin n, multIdx J i := by
      simpa only [zero_add] using
        (totalDegree_hermiteMultiPolynomial_le (multIdx J))
    _ = k := by
      rw [zero_add]
      exact multiDegree_multIdx J

lemma integrable_projectedTensorSection_coefficient {n k : ℕ} (hn : 0 < n)
    (W : (Fin k → Fin n) → ℝ) (I J : Fin k → Fin n) :
    Integrable (fun θ : Fin n → ℝ =>
      applyTensor (projPerpMatrix θ) W I *
        ∏ j, projPerpMatrix θ (J j) (I j)) (sphereLaw n) := by
  have hproj (a b : Fin n) :
      Measurable (fun θ : Fin n → ℝ => projPerpMatrix θ a b) :=
    (measurable_matrix_entry a b).comp measurable_projPerpMatrix
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      applyTensor (projPerpMatrix θ) W I *
        ∏ j, projPerpMatrix θ (J j) (I j)) := by
    exact (measurable_applyTensor_projPerpMatrix W I).mul (measurable_projPerpMatrix_prod I J)
  refine integrable_of_ae_bound (C :=
    (∑ J' : Fin k → Fin n, ‖W J'‖ * (2 : ℝ) ^ k) * (2 : ℝ) ^ k) hmeas ?_
  filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
  have hentry (a b : Fin n) : ‖projPerpMatrix θ a b‖ ≤ (2 : ℝ) := by
    rw [projPerpMatrix_apply]
    calc
      ‖(if a = b then (1 : ℝ) else 0) - θ a * θ b‖ ≤
          ‖(if a = b then (1 : ℝ) else 0)‖ + ‖θ a * θ b‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (‖θ a‖ * ‖θ b‖) := by
        gcongr
        · by_cases hab : a = b <;> simp [hab]
        · rw [norm_mul]
      _ ≤ 1 + 1 * 1 := by
        gcongr
        · simpa [Real.norm_eq_abs] using hθ a
        · simpa [Real.norm_eq_abs] using hθ b
      _ = 2 := by norm_num
  have hprod (J' : Fin k → Fin n) :
      ‖∏ j : Fin k, projPerpMatrix θ (J' j) (I j)‖ ≤ (2 : ℝ) ^ k := by
    rw [norm_prod]
    calc
      ∏ j : Fin k, ‖projPerpMatrix θ (J' j) (I j)‖ ≤
          ∏ _j : Fin k, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun j hj => norm_nonneg _)
          (fun j hj => hentry (J' j) (I j))
      _ = (2 : ℝ) ^ k := by simp
  have hsum :
      ‖applyTensor (projPerpMatrix θ) W I‖ ≤
        ∑ J' : Fin k → Fin n, ‖W J'‖ * (2 : ℝ) ^ k := by
    unfold applyTensor
    calc
      ‖∑ J' : Fin k → Fin n,
          W J' * ∏ j, projPerpMatrix θ (J' j) (I j)‖ ≤
        ∑ J' : Fin k → Fin n,
          ‖W J' * ∏ j, projPerpMatrix θ (J' j) (I j)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ J' : Fin k → Fin n, ‖W J'‖ * (2 : ℝ) ^ k := by
        gcongr with J' hJ'
        rw [norm_mul]
        gcongr
        exact hprod J'
  calc
    ‖applyTensor (projPerpMatrix θ) W I *
        ∏ j, projPerpMatrix θ (J j) (I j)‖ =
      ‖applyTensor (projPerpMatrix θ) W I‖ *
        ‖∏ j, projPerpMatrix θ (J j) (I j)‖ := by rw [norm_mul]
    _ ≤ (∑ J' : Fin k → Fin n, ‖W J'‖ * (2 : ℝ) ^ k) *
        (2 : ℝ) ^ k := by
      gcongr
      exact hprod J

/-- Evaluation of the explicit section recovers the complete radialized projected kernel. -/
theorem eval_radializedProjectedHermiteSectionPolynomial {n k : ℕ} (hn : 0 < n)
    (x y : Fin n → ℝ) :
    MvPolynomial.eval y
        (radializedProjectedHermiteSectionPolynomial (k := k) x) =
      radializedProjectedHermiteKernel (k := k) x y := by
  simp only [radializedProjectedHermiteSectionPolynomial, MvPolynomial.eval_sum,
    MvPolynomial.eval_mul, MvPolynomial.eval_C]
  have hcoeff (I J : Fin k → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        applyTensor (projPerpMatrix θ)
            (radializedHermiteTensorEntry (k := k) x) I *
          ∏ j : Fin k, projPerpMatrix θ (J j) (I j))
        (sphereLaw n) :=
    integrable_projectedTensorSection_coefficient hn
      (radializedHermiteTensorEntry (k := k) x) I J
  have hinner (I : Fin k → Fin n) :
      ∑ J : Fin k → Fin n,
          (∫ θ : Fin n → ℝ,
            applyTensor (projPerpMatrix θ)
                (radializedHermiteTensorEntry (k := k) x) I *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j) ∂sphereLaw n) *
            MvPolynomial.eval y
              (radializeMvPolynomial (hermiteMultiPolynomial (multIdx J))) =
        ∫ θ : Fin n → ℝ,
          applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) y) I
          ∂sphereLaw n := by
    calc
      ∑ J : Fin k → Fin n,
          (∫ θ : Fin n → ℝ,
            applyTensor (projPerpMatrix θ)
                (radializedHermiteTensorEntry (k := k) x) I *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j) ∂sphereLaw n) *
            MvPolynomial.eval y
              (radializeMvPolynomial (hermiteMultiPolynomial (multIdx J))) =
        ∑ J : Fin k → Fin n,
          ∫ θ : Fin n → ℝ,
            (applyTensor (projPerpMatrix θ)
                (radializedHermiteTensorEntry (k := k) x) I *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
              MvPolynomial.eval y
                (radializeMvPolynomial (hermiteMultiPolynomial (multIdx J)))
            ∂sphereLaw n := by
          apply Finset.sum_congr rfl
          intro J hJ
          rw [integral_mul_const]
      _ = ∫ θ : Fin n → ℝ,
          applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) y) I
          ∂sphereLaw n := by
        apply projectedHermiteSection_inner_exchange
        intro J
        simpa [radializedHermiteTensorEntry,
          mul_assoc, mul_left_comm, mul_comm] using
          (hcoeff I J).mul_const
            (MvPolynomial.eval y
              (radializeMvPolynomial (hermiteMultiPolynomial (multIdx J))))
  have houter (I : Fin k → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        applyTensor (projPerpMatrix θ)
            (radializedHermiteTensorEntry (k := k) x) I *
          applyTensor (projPerpMatrix θ)
            (radializedHermiteTensorEntry (k := k) y) I)
        (sphereLaw n) := by
    have hsum : Integrable (fun θ : Fin n → ℝ =>
        ∑ J : Fin k → Fin n,
          applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) x) I *
            (radializedHermiteTensorEntry (k := k) y J *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j)))
        (sphereLaw n) := by
      apply integrable_finsetSum
      intro J hJ
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (hcoeff I J).mul_const (radializedHermiteTensorEntry (k := k) y J)
    simpa only [applyTensor, Finset.mul_sum] using hsum
  calc
    ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n,
        (∫ θ : Fin n → ℝ,
          applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) x) I *
            ∏ j : Fin k, projPerpMatrix θ (J j) (I j) ∂sphereLaw n) *
          MvPolynomial.eval y
            (radializeMvPolynomial (hermiteMultiPolynomial (multIdx J))) =
      ∑ I : Fin k → Fin n,
        ∫ θ : Fin n → ℝ,
          applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) y) I
          ∂sphereLaw n := by
        apply Finset.sum_congr rfl
        intro I hI
        exact hinner I
    _ = ∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) y) I
        ∂sphereLaw n := by
      exact (integral_finsetSum (μ := sphereLaw n)
        (Finset.univ : Finset (Fin k → Fin n))
        (fun I hI => houter I)).symm

/-! ## Finite projected-tensor expansion -/

/-- The bounded normal-direction coefficient shared by the original and radialized kernels. -/
def projectedTensorCoefficient {n k : ℕ}
    (I J L : Fin k → Fin n) : ℝ :=
  ∫ θ : Fin n → ℝ,
    (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
      ∏ r : Fin k, projPerpMatrix θ (L r) (I r)
    ∂sphereLaw n

lemma integrable_projectedTensorCoefficient {n k : ℕ} (hn : 0 < n)
    (I J L : Fin k → Fin n) :
    Integrable (fun θ : Fin n → ℝ =>
      (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
        ∏ r : Fin k, projPerpMatrix θ (L r) (I r))
      (sphereLaw n) := by
  have hproj (a b : Fin n) :
      Measurable (fun θ : Fin n → ℝ => projPerpMatrix θ a b) :=
    (measurable_matrix_entry a b).comp measurable_projPerpMatrix
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
        ∏ r : Fin k, projPerpMatrix θ (L r) (I r)) := by
    exact (Finset.measurable_prod _ (fun r _ => hproj (J r) (I r))).mul
      (Finset.measurable_prod _ (fun r _ => hproj (L r) (I r)))
  refine integrable_of_ae_bound (C := (2 : ℝ) ^ (2 * k)) hmeas ?_
  filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
  have hentry (a b : Fin n) :
      ‖projPerpMatrix θ a b‖ ≤ (2 : ℝ) := by
    rw [projPerpMatrix_apply]
    calc
      ‖(if a = b then (1 : ℝ) else 0) - θ a * θ b‖ ≤
          ‖(if a = b then (1 : ℝ) else 0)‖ + ‖θ a * θ b‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (‖θ a‖ * ‖θ b‖) := by
        gcongr
        · by_cases hab : a = b <;> simp [hab]
        · rw [norm_mul]
      _ ≤ 1 + 1 * 1 := by
        gcongr
        · simpa [Real.norm_eq_abs] using hθ a
        · simpa [Real.norm_eq_abs] using hθ b
      _ = 2 := by norm_num
  have hprod (K : Fin k → Fin n) :
      ‖∏ r : Fin k, projPerpMatrix θ (K r) (I r)‖ ≤ (2 : ℝ) ^ k := by
    rw [norm_prod]
    calc
      ∏ r : Fin k, ‖projPerpMatrix θ (K r) (I r)‖ ≤
          ∏ _r : Fin k, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun r hr => norm_nonneg _)
          (fun r hr => hentry (K r) (I r))
      _ = (2 : ℝ) ^ k := by simp
  calc
    ‖(∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
        ∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ =
      ‖∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ *
        ‖∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ := by rw [norm_mul]
    _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      gcongr
      · exact hprod J
      · exact hprod L
    _ = (2 : ℝ) ^ (2 * k) := by
      rw [← pow_add]
      congr 1
      omega

/-- Expanding the two projected tensors produces a finite sum of separable source factors. -/
theorem integral_projectedTensor_eq_sum_coefficients
    {n k : ℕ} (hn : 0 < n)
    (W Z : (Fin k → Fin n) → ℝ) :
    ∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ) W I *
            applyTensor (projPerpMatrix θ) Z I
        ∂sphereLaw n =
      ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
        projectedTensorCoefficient I J L * W L * Z J := by
  let c : (Fin k → Fin n) → (Fin k → Fin n) → (Fin k → Fin n) →
      (Fin n → ℝ) → ℝ := fun I J L θ =>
    (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
      ∏ r : Fin k, projPerpMatrix θ (L r) (I r)
  have hc (I J L : Fin k → Fin n) :
      Integrable (c I J L) (sphereLaw n) := by
    simpa [c] using integrable_projectedTensorCoefficient hn I J L
  calc
    ∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ) W I *
            applyTensor (projPerpMatrix θ) Z I
        ∂sphereLaw n =
      ∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
          c I J L θ * W L * Z J
        ∂sphereLaw n := by
          apply integral_congr_ae
          filter_upwards [] with θ
          simp only [applyTensor, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro I hI
          apply Finset.sum_congr rfl
          intro J hJ
          apply Finset.sum_congr rfl
          intro L hL
          dsimp [c]
          ring
    _ = ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
        ∫ θ : Fin n → ℝ, c I J L θ * W L * Z J ∂sphereLaw n := by
      rw [MeasureTheory.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro I hI
        rw [MeasureTheory.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro J hJ
          rw [MeasureTheory.integral_finsetSum]
          · intro L hL
            simpa only [mul_assoc] using (hc I J L).mul_const (W L * Z J)
        · intro J hJ
          exact integrable_finsetSum _ (fun L hL => by
            simpa only [mul_assoc] using (hc I J L).mul_const (W L * Z J))
      · intro I hI
        apply integrable_finsetSum
        intro J hJ
        exact integrable_finsetSum _ (fun L hL => by
          simpa only [mul_assoc] using (hc I J L).mul_const (W L * Z J))
    _ = ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
        projectedTensorCoefficient I J L * W L * Z J := by
      apply Finset.sum_congr rfl
      intro I hI
      apply Finset.sum_congr rfl
      intro J hJ
      apply Finset.sum_congr rfl
      intro L hL
      calc
        ∫ θ : Fin n → ℝ, c I J L θ * W L * Z J ∂sphereLaw n =
          ∫ θ : Fin n → ℝ, c I J L θ * (W L * Z J) ∂sphereLaw n := by
            apply integral_congr_ae
            filter_upwards [] with θ
            ring
        _ = (∫ θ : Fin n → ℝ, c I J L θ ∂sphereLaw n) *
            (W L * Z J) := by rw [integral_mul_const]
        _ = projectedTensorCoefficient I J L * W L * Z J := by
          rw [show c I J L = fun θ =>
            (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
              ∏ r : Fin k, projPerpMatrix θ (L r) (I r) by rfl]
          simp only [projectedTensorCoefficient]
          ring

lemma projectedHermiteKernel_eq_sum_coefficients {n k : ℕ} (hn : 0 < n)
    (x y : Fin n → ℝ) :
    projectedHermiteKernel (k := k) x y =
      ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
        projectedTensorCoefficient I J L *
          MvPolynomial.eval x (hermiteMultiPolynomial (multIdx L)) *
          MvPolynomial.eval y (hermiteMultiPolynomial (multIdx J)) := by
  rw [show projectedHermiteKernel (k := k) x y =
      ∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
        ∂sphereLaw n by rfl]
  rw [integral_projectedTensor_eq_sum_coefficients hn]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  apply Finset.sum_congr rfl
  intro L hL
  rw [eval_hermiteMultiPolynomial, eval_hermiteMultiPolynomial]
  rfl

lemma radializedProjectedHermiteKernel_eq_sum_coefficients
    {n k : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    radializedProjectedHermiteKernel (k := k) x y =
      ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
        projectedTensorCoefficient I J L *
          MvPolynomial.eval x
            (radializeMvPolynomial (hermiteMultiPolynomial (multIdx L))) *
          MvPolynomial.eval y
            (radializeMvPolynomial (hermiteMultiPolynomial (multIdx J))) := by
  rw [show radializedProjectedHermiteKernel (k := k) x y =
      ∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix θ)
              (radializedHermiteTensorEntry (k := k) y) I
        ∂sphereLaw n by rfl]
  rw [integral_projectedTensor_eq_sum_coefficients hn]
  rfl

lemma integrable_prod_eval_pair_radialization
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    (hG : Measurable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2))
    (hGint : Integrable (fun z : (Fin N → ℝ) × (Fin N → ℝ) => G z.1 z.2)
      ((sphereLaw N).prod (sphereLaw N)))
    (p q : MvPolynomial (Fin N) ℝ) :
    Integrable
        (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
          G (normalizePi z.1) (normalizePi z.2) *
            MvPolynomial.eval z.1 p * MvPolynomial.eval z.2 q)
        ((gaussianPi N).prod (gaussianPi N)) ∧
      Integrable
        (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
          G z.1 z.2 * MvPolynomial.eval z.1 (radializeMvPolynomial p) *
            MvPolynomial.eval z.2 (radializeMvPolynomial q))
        ((sphereLaw N).prod (sphereLaw N)) := by
  let γ := gaussianPi N
  let σ := sphereLaw N
  let U : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d e z =>
    G z.1 z.2 * p.coeff d * q.coeff e *
      (∏ i : Fin N, z.1 i ^ d i) * (∏ i : Fin N, z.2 i ^ e i)
  let S : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d e z =>
    U d e (normalizePi z.1, normalizePi z.2) *
      radialNorm z.1 ^ (d.sum fun _ a => a) *
      radialNorm z.2 ^ (e.sum fun _ a => a)
  let T : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) →
      ((Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun d e z =>
    (radialMoment N (d.sum fun _ a => a) *
      radialMoment N (e.sum fun _ a => a)) * U d e z
  have hUmeas (d e : Fin N →₀ ℕ) : Measurable (U d e) := by
    dsimp [U]
    fun_prop
  have hUint (d e : Fin N →₀ ℕ) : Integrable (U d e) (σ.prod σ) := by
    have hbase := integrable_mul_coordinateMonomials_sphere hN hG hGint d e
    apply (hbase.const_mul (p.coeff d * q.coeff e)).congr
    filter_upwards [] with z
    dsimp [U]
    ring
  have hSint (d e : Fin N →₀ ℕ) : Integrable (S d e) (γ.prod γ) := by
    simpa [S, γ, σ] using
      (integrable_prod_normalizePi_mul_radialNorm_pow hN
        (G := fun x y => U d e (x, y)) (hUmeas d e)
        (by simpa [σ] using hUint d e))
  have hTint (d e : Fin N →₀ ℕ) : Integrable (T d e) (σ.prod σ) := by
    simpa [T] using (hUint d e).const_mul
      (radialMoment N (d.sum fun _ a => a) *
        radialMoment N (e.sum fun _ a => a))
  have hsourcePoint : ∀ᵐ z ∂(γ.prod γ),
      G (normalizePi z.1) (normalizePi z.2) *
          MvPolynomial.eval z.1 p * MvPolynomial.eval z.2 q =
        ∑ d ∈ p.support, ∑ e ∈ q.support, S d e z := by
    have hne : MeasurableSet
        {z : (Fin N → ℝ) × (Fin N → ℝ) | z.1 ≠ 0 ∧ z.2 ≠ 0} := by
      exact ((measurableSet_eq_fun measurable_fst measurable_const).compl).inter
        ((measurableSet_eq_fun measurable_snd measurable_const).compl)
    have hpair : ∀ᵐ z ∂(γ.prod γ), z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      apply (Measure.ae_prod_iff_ae_ae hne).2
      filter_upwards [ae_ne_zero_gaussianPi hN] with x hx
      filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
      exact ⟨hx, hy⟩
    filter_upwards [hpair] with z hz
    rw [eval_eq_radial_support_sum p hz.1,
      eval_eq_radial_support_sum q hz.2]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    dsimp [S, U]
    ring
  have htargetPoint (z : (Fin N → ℝ) × (Fin N → ℝ)) :
      G z.1 z.2 * MvPolynomial.eval z.1 (radializeMvPolynomial p) *
          MvPolynomial.eval z.2 (radializeMvPolynomial q) =
        ∑ d ∈ p.support, ∑ e ∈ q.support, T d e z := by
    rw [eval_radializeMvPolynomial, eval_radializeMvPolynomial]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    dsimp [T, U]
    ring
  constructor
  · apply (integrable_finsetSum p.support (fun d hd =>
      integrable_finsetSum q.support (fun e he => hSint d e))).congr
    filter_upwards [hsourcePoint] with z hz
    exact hz.symm
  · apply (integrable_finsetSum p.support (fun d hd =>
      integrable_finsetSum q.support (fun e he => hTint d e))).congr
    exact ae_of_all _ (fun z => (htargetPoint z).symm)

/-- Integrability of the source side of the polar decomposition of the `h₃` pairing: for `G`
integrable on the product of two spheres, `G(x/|x|, y/|y|) · K(x, y)`, with `K` the
projected-Hermite kernel, is integrable for two independent standard Gaussians `x, y`.  It is
used when the post-limit kernel is split into the three terms of Proposition 6.2.1. -/
lemma integrable_projectedHermiteKernel_normalizePi
    {n k : ℕ} (hn : 0 < n)
    {G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hG : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2))
    (hGint : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2)
      ((sphereLaw n).prod (sphereLaw n))) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      G (normalizePi z.1) (normalizePi z.2) *
        projectedHermiteKernel (k := k) z.1 z.2)
      ((gaussianPi n).prod (gaussianPi n)) := by
  let p : (Fin k → Fin n) → MvPolynomial (Fin n) ℝ := fun J =>
    hermiteMultiPolynomial (multIdx J)
  let c : (Fin k → Fin n) → (Fin k → Fin n) → (Fin k → Fin n) → ℝ :=
    fun I J L => projectedTensorCoefficient I J L
  let S : (Fin k → Fin n) → (Fin k → Fin n) → (Fin k → Fin n) →
      ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun I J L z =>
    c I J L *
      (G (normalizePi z.1) (normalizePi z.2) *
        MvPolynomial.eval z.1 (p L) * MvPolynomial.eval z.2 (p J))
  have hSint (I J L : Fin k → Fin n) :
      Integrable (S I J L) ((gaussianPi n).prod (gaussianPi n)) := by
    exact (integrable_prod_eval_pair_radialization hn hG hGint (p L) (p J)).1.const_mul
      (c I J L)
  have hsum : Integrable
      (fun z => ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
        S I J L z) ((gaussianPi n).prod (gaussianPi n)) := by
    apply integrable_finsetSum
    intro I hI
    apply integrable_finsetSum
    intro J hJ
    exact integrable_finsetSum _ (fun L hL => hSint I J L)
  apply hsum.congr
  filter_upwards [] with z
  rw [projectedHermiteKernel_eq_sum_coefficients hn]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  apply Finset.sum_congr rfl
  intro L hL
  dsimp [S, c, p]
  ring

/-- Polar decomposition of the Gaussian `h₃` pairing: integrating `G(x/|x|, y/|y|) · K(x, y)`
over two independent standard Gaussians equals integrating `G · K_rad` over two independent
uniform points of the sphere, where `K_rad` is the radialized projected-Hermite kernel. -/
theorem integral_projectedHermiteKernel_normalizePi_eq_radialized
    {n k : ℕ} (hn : 0 < n)
    {G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hG : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2))
    (hGint : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2)
      ((sphereLaw n).prod (sphereLaw n))) :
    ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          projectedHermiteKernel (k := k) z.1 z.2
        ∂((gaussianPi n).prod (gaussianPi n)) =
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G z.1 z.2 * radializedProjectedHermiteKernel (k := k) z.1 z.2
        ∂((sphereLaw n).prod (sphereLaw n)) := by
  let p : (Fin k → Fin n) → MvPolynomial (Fin n) ℝ := fun J =>
    hermiteMultiPolynomial (multIdx J)
  let c : (Fin k → Fin n) → (Fin k → Fin n) → (Fin k → Fin n) → ℝ :=
    fun I J L => projectedTensorCoefficient I J L
  let S : (Fin k → Fin n) → (Fin k → Fin n) → (Fin k → Fin n) →
      ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun I J L z =>
    c I J L *
      (G (normalizePi z.1) (normalizePi z.2) *
        MvPolynomial.eval z.1 (p L) * MvPolynomial.eval z.2 (p J))
  let T : (Fin k → Fin n) → (Fin k → Fin n) → (Fin k → Fin n) →
      ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ := fun I J L z =>
    c I J L *
      (G z.1 z.2 * MvPolynomial.eval z.1 (radializeMvPolynomial (p L)) *
        MvPolynomial.eval z.2 (radializeMvPolynomial (p J)))
  have hpair (J L : Fin k → Fin n) :=
    integrable_prod_eval_pair_radialization hn hG hGint (p L) (p J)
  have hSint (I J L : Fin k → Fin n) :
      Integrable (S I J L) ((gaussianPi n).prod (gaussianPi n)) := by
    exact (hpair J L).1.const_mul (c I J L)
  have hTint (I J L : Fin k → Fin n) :
      Integrable (T I J L) ((sphereLaw n).prod (sphereLaw n)) := by
    exact (hpair J L).2.const_mul (c I J L)
  have hterm (I J L : Fin k → Fin n) :
      ∫ z, S I J L z ∂((gaussianPi n).prod (gaussianPi n)) =
        ∫ z, T I J L z ∂((sphereLaw n).prod (sphereLaw n)) := by
    have hrad := integral_prod_eval_eq_radializeMvPolynomial
      hn hG hGint (p L) (p J)
    calc
      ∫ z, S I J L z ∂((gaussianPi n).prod (gaussianPi n)) =
          c I J L *
            ∫ z,
              G (normalizePi z.1) (normalizePi z.2) *
                MvPolynomial.eval z.1 (p L) * MvPolynomial.eval z.2 (p J)
              ∂((gaussianPi n).prod (gaussianPi n)) := by
        dsimp [S]
        rw [integral_const_mul]
      _ = c I J L *
            ∫ z,
              G z.1 z.2 *
                MvPolynomial.eval z.1 (radializeMvPolynomial (p L)) *
                MvPolynomial.eval z.2 (radializeMvPolynomial (p J))
              ∂((sphereLaw n).prod (sphereLaw n)) := by rw [hrad]
      _ = ∫ z, T I J L z ∂((sphereLaw n).prod (sphereLaw n)) := by
        dsimp [T]
        rw [integral_const_mul]
  have hsourcePoint (z : (Fin n → ℝ) × (Fin n → ℝ)) :
      G (normalizePi z.1) (normalizePi z.2) *
          projectedHermiteKernel (k := k) z.1 z.2 =
        ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
          S I J L z := by
    rw [projectedHermiteKernel_eq_sum_coefficients hn]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    apply Finset.sum_congr rfl
    intro L hL
    dsimp [S, c, p]
    ring
  have htargetPoint (z : (Fin n → ℝ) × (Fin n → ℝ)) :
      G z.1 z.2 * radializedProjectedHermiteKernel (k := k) z.1 z.2 =
        ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
          T I J L z := by
    rw [radializedProjectedHermiteKernel_eq_sum_coefficients hn]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    apply Finset.sum_congr rfl
    intro L hL
    dsimp [T, c, p]
    ring
  calc
    ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          projectedHermiteKernel (k := k) z.1 z.2
        ∂((gaussianPi n).prod (gaussianPi n)) =
      ∫ z, ∑ I, ∑ J, ∑ L, S I J L z
        ∂((gaussianPi n).prod (gaussianPi n)) := by
          apply integral_congr_ae
          exact ae_of_all _ hsourcePoint
    _ = ∑ I, ∑ J, ∑ L,
        ∫ z, S I J L z ∂((gaussianPi n).prod (gaussianPi n)) := by
      rw [MeasureTheory.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro I hI
        rw [MeasureTheory.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro J hJ
          exact MeasureTheory.integral_finsetSum _ (fun L hL => hSint I J L)
        · intro J hJ
          exact integrable_finsetSum _ (fun L hL => hSint I J L)
      · intro I hI
        apply integrable_finsetSum
        intro J hJ
        exact integrable_finsetSum _ (fun L hL => hSint I J L)
    _ = ∑ I, ∑ J, ∑ L,
        ∫ z, T I J L z ∂((sphereLaw n).prod (sphereLaw n)) := by
      apply Finset.sum_congr rfl
      intro I hI
      apply Finset.sum_congr rfl
      intro J hJ
      apply Finset.sum_congr rfl
      intro L hL
      exact hterm I J L
    _ = ∫ z, ∑ I, ∑ J, ∑ L, T I J L z
        ∂((sphereLaw n).prod (sphereLaw n)) := by
      rw [MeasureTheory.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro I hI
        rw [MeasureTheory.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro J hJ
          exact (MeasureTheory.integral_finsetSum _
            (fun L hL => hTint I J L)).symm
        · intro J hJ
          exact integrable_finsetSum _ (fun L hL => hTint I J L)
      · intro I hI
        apply integrable_finsetSum
        intro J hJ
        exact integrable_finsetSum _ (fun L hL => hTint I J L)
    _ = ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G z.1 z.2 * radializedProjectedHermiteKernel (k := k) z.1 z.2
        ∂((sphereLaw n).prod (sphereLaw n)) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => (htargetPoint z).symm)

/-! ## The Gaussian `h₃` pairing as a zonal polynomial -/

/-- There is a one-variable polynomial `q` of degree at most `k` such that, for every
integrable `G` on the product of two spheres, the Gaussian projected-Hermite pairing
`𝔼_{x,y Gaussian} G(x/|x|, y/|y|) K(x, y)` equals the spherical pairing
`𝔼_{x,y uniform on the sphere} G(x, y) q(⟨x, y⟩)`. -/
theorem exists_projectedHermiteKernel_gaussian_zonal
    {n k : ℕ} (hn : 0 < n) {i j : Fin n} (hij : i ≠ j) :
    ∃ q : Polynomial ℝ, q.degree ≤ (k : WithBot ℕ) ∧
      ∀ (G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
      Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2) →
      Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => G z.1 z.2)
        ((sphereLaw n).prod (sphereLaw n)) →
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          G (normalizePi z.1) (normalizePi z.2) *
            projectedHermiteKernel (k := k) z.1 z.2
          ∂((gaussianPi n).prod (gaussianPi n)) =
        ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
          G z.1 z.2 * q.eval (z.1 ⬝ᵥ z.2)
          ∂((sphereLaw n).prod (sphereLaw n)) := by
  let p := radializedProjectedHermiteSectionPolynomial (k := k)
    (Pi.single i (1 : ℝ))
  have hK : ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsCoIsometry Q → ∀ a b,
      a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 →
        radializedProjectedHermiteKernel (k := k) (Q *ᵥ a) (Q *ᵥ b) =
          radializedProjectedHermiteKernel (k := k) a b := by
    intro Q hQ a b ha hb
    exact radializedProjectedHermiteKernel_invariant Q hQ a b
  have hp : ∀ y : Fin n → ℝ,
      radializedProjectedHermiteKernel (k := k) (Pi.single i (1 : ℝ)) y =
        MvPolynomial.eval y p := by
    intro y
    exact (eval_radializedProjectedHermiteSectionPolynomial hn
      (Pi.single i (1 : ℝ)) y).symm
  obtain ⟨q, hq, hval⟩ := Gaussian.exists_zonal_polynomial hK hij p hp
  refine ⟨q, hq.trans ?_, ?_⟩
  · exact WithBot.coe_le_coe.mpr
      (totalDegree_radializedProjectedHermiteSectionPolynomial_le
        (k := k) (Pi.single i (1 : ℝ)))
  intro G hG hGint
  have hpolar := integral_projectedHermiteKernel_normalizePi_eq_radialized
    (k := k) hn hG hGint
  have hae := ae_dotProduct_self_sphereLaw (n := n) hn
  have hset : MeasurableSet
      {z : (Fin n → ℝ) × (Fin n → ℝ) |
        z.1 ⬝ᵥ z.1 = 1 ∧ z.2 ⬝ᵥ z.2 = 1} := by
    exact (measurableSet_eq_fun
      (measurable_dotProduct_self.comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun
        (measurable_dotProduct_self.comp measurable_snd) measurable_const)
  have hunit : ∀ᵐ z ∂((sphereLaw n).prod (sphereLaw n)),
      z.1 ⬝ᵥ z.1 = 1 ∧ z.2 ⬝ᵥ z.2 = 1 := by
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hae] with x hx
    filter_upwards [hae] with y hy
    exact ⟨hx, hy⟩
  calc
    ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G (normalizePi z.1) (normalizePi z.2) *
          projectedHermiteKernel (k := k) z.1 z.2
        ∂((gaussianPi n).prod (gaussianPi n)) =
      ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G z.1 z.2 * radializedProjectedHermiteKernel (k := k) z.1 z.2
        ∂((sphereLaw n).prod (sphereLaw n)) := hpolar
    _ = ∫ z : (Fin n → ℝ) × (Fin n → ℝ),
        G z.1 z.2 * q.eval (z.1 ⬝ᵥ z.2)
        ∂((sphereLaw n).prod (sphereLaw n)) := by
      apply integral_congr_ae
      filter_upwards [hunit] with z hz
      rw [hval z.1 z.2 hz.1 hz.2]

end

end UniqueGames.EldanMoshkovitz
