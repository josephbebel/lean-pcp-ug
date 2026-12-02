import UniqueGames.EldanMoshkovitz.ProjectedHermite.Kernel
import UniqueGames.EldanMoshkovitz.Sphere.ZonalKernel

/-!
# Polynomial sections of the unrestricted projected-Hermite kernel

In the proof of Proposition 6.2.1 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To
Boolean Unique Games*, the `h₃` term has the kernel

```text
𝔼_θ ⟪P_{θ^⊥} H⁽ᵏ⁾(x), P_{θ^⊥} H⁽ᵏ⁾(y)⟫,
```

`projectedHermiteKernel`, where `θ` is uniform on the unit sphere and `H⁽ᵏ⁾` is the degree-`k`
Hermite tensor. This file shows that for every fixed `x` the section `y ↦ K(x, y)` is the
evaluation of an explicit multivariate polynomial of total degree at most `k`, written in the
product Hermite basis (`eval_projectedHermiteSectionPolynomial`). Combined with the rotation
invariance of the kernel, this gives the zonal representation
`exists_projectedHermiteKernel_zonal`: against any test function, the double sphere integral of
`K` equals that of `q(⟨x, y⟩)` for a one-variable polynomial `q` of degree at most `k`. The
two slab-limit terms of Proposition 6.2.2 are treated separately.
-/

namespace UniqueGames.EldanMoshkovitz
open Gaussian

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-! ## Hermite polynomials in the coordinate variables -/

/-- The multivariate polynomial whose evaluation is the product Hermite tensor entry. -/
def hermiteMultiPolynomial {n : ℕ} (α : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i) (Polynomial.hermite (α i))

lemma eval_polynomial_aeval_X {n : ℕ} (x : Fin n → ℝ) (i : Fin n)
    (p : Polynomial ℤ) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i) p) =
      Polynomial.aeval (x i) p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [← Polynomial.eval₂_at_apply
    (p := p.map (algebraMap ℤ (MvPolynomial (Fin n) ℝ)))
    (MvPolynomial.eval x) (MvPolynomial.X i)]
  rw [Polynomial.eval₂_map]
  rw [show (MvPolynomial.eval x).comp
    (algebraMap ℤ (MvPolynomial (Fin n) ℝ)) = algebraMap ℤ ℝ by
      ext r
      simp]
  rw [MvPolynomial.eval_X, Polynomial.aeval_def]

lemma eval_hermiteMultiPolynomial {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (hermiteMultiPolynomial α) = hermiteMulti α x := by
  simp only [hermiteMultiPolynomial, MvPolynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i hi
  simpa only [hermiteMulti] using
    (eval_polynomial_aeval_X x i (Polynomial.hermite (α i)))

lemma totalDegree_aeval_X_le {n : ℕ} (i : Fin n) (p : Polynomial ℤ) :
    (Polynomial.aeval (MvPolynomial.X i) p : MvPolynomial (Fin n) ℝ).totalDegree ≤
      p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  calc
    (p.coeff d • MvPolynomial.X i ^ d : MvPolynomial (Fin n) ℝ).totalDegree ≤
        (MvPolynomial.X i ^ d : MvPolynomial (Fin n) ℝ).totalDegree :=
      MvPolynomial.totalDegree_smul_le _ _
    _ = d := MvPolynomial.totalDegree_X_pow _ _
    _ ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hd)

lemma totalDegree_hermiteMultiPolynomial_le {n : ℕ} (α : Fin n → ℕ) :
    (hermiteMultiPolynomial α).totalDegree ≤ ∑ i : Fin n, α i := by
  calc
    (hermiteMultiPolynomial α).totalDegree ≤
        ∑ i : Fin n,
          (Polynomial.aeval (MvPolynomial.X i) (Polynomial.hermite (α i)) :
            MvPolynomial (Fin n) ℝ).totalDegree :=
      MvPolynomial.totalDegree_finsetProd (Finset.univ : Finset (Fin n)) _
    _ ≤ ∑ i : Fin n, α i := by
      gcongr with i hi
      simpa only [Polynomial.natDegree_hermite] using
        (totalDegree_aeval_X_le i (Polynomial.hermite (α i)))

/-! ## Explicit polynomial for an `h₃` section -/

/-- For fixed `x`, the polynomial in `y` obtained by expanding the second Hermite tensor of
`projectedHermiteKernel x y` in the product Hermite basis: the sum over index tuples `I, J` of
`𝔼_θ [(P_θ H⁽ᵏ⁾(x))_I ∏_j (P_θ)_{J_j I_j}] · H_J(y)`, with `P_θ = projPerpMatrix θ`. -/
def projectedHermiteSectionPolynomial {n k : ℕ}
    (x : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n,
    MvPolynomial.C
      (∫ θ : Fin n → ℝ,
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          ∏ j : Fin k, projPerpMatrix θ (J j) (I j) ∂sphereLaw n) *
      hermiteMultiPolynomial (multIdx J)

lemma eval_projectedHermitePolynomial {n k : ℕ}
    (Pm : Matrix (Fin n) (Fin n) ℝ) (I : Fin k → Fin n) (y : Fin n → ℝ) :
    MvPolynomial.eval y
        (∑ J : Fin k → Fin n,
          MvPolynomial.C (∏ j : Fin k, Pm (J j) (I j)) *
            hermiteMultiPolynomial (multIdx J)) =
      applyTensor Pm (hermiteTensorEntry (k := k) y) I := by
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_hermiteMultiPolynomial]
  simp only [applyTensor, hermiteTensorEntry]
  apply Finset.sum_congr rfl
  intro J hJ
  ring

lemma totalDegree_projectedHermiteSectionPolynomial_le {n k : ℕ}
    (x : Fin n → ℝ) :
    (projectedHermiteSectionPolynomial (k := k) x).totalDegree ≤ k := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro I hI
  apply MvPolynomial.totalDegree_finsetSum_le
  intro J hJ
  calc
    (MvPolynomial.C _ * hermiteMultiPolynomial (multIdx J)).totalDegree ≤
        (MvPolynomial.C _).totalDegree +
          (hermiteMultiPolynomial (multIdx J)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i : Fin n, multIdx J i := by
      exact add_le_add
        (by rw [MvPolynomial.totalDegree_C])
        (totalDegree_hermiteMultiPolynomial_le _)
    _ = k := by
      rw [zero_add]
      exact multiDegree_multIdx J

/-! ## Sphere integrability of the coefficient functions -/

lemma integrable_projectedHermiteSection_coefficient {n k : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (I J : Fin k → Fin n) :
    Integrable (fun θ : Fin n → ℝ =>
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
        ∏ j, projPerpMatrix θ (J j) (I j)) (sphereLaw n) := by
  have hproj (a b : Fin n) :
      Measurable (fun θ : Fin n → ℝ => projPerpMatrix θ a b) :=
    (measurable_matrix_entry a b).comp measurable_projPerpMatrix
  have hmeas : Measurable (fun θ : Fin n → ℝ =>
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
        ∏ j, projPerpMatrix θ (J j) (I j)) := by
    have hprod (K : Fin k → Fin n) :
        Measurable (fun θ => ∏ j, projPerpMatrix θ (K j) (I j)) :=
      Finset.measurable_fun_prod Finset.univ fun j _ => hproj (K j) (I j)
    have hTensor :
        Measurable (fun θ => applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) := by
      unfold applyTensor
      exact Finset.measurable_fun_sum Finset.univ fun K _ =>
        (measurable_const (a := hermiteTensorEntry x K)).mul (hprod K)
    exact hTensor.mul (hprod J)
  refine integrable_of_ae_bound hmeas (C :=
    (∑ J' : Fin k → Fin n, ‖hermiteTensorEntry x J'‖ * (2 : ℝ) ^ k) *
      (2 : ℝ) ^ k) ?_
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
          ∏ j : Fin k, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun j hj => norm_nonneg _)
          (fun j hj => hentry (J' j) (I j))
      _ = (2 : ℝ) ^ k := by simp
  have hsum :
      ‖applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I‖ ≤
        ∑ J' : Fin k → Fin n, ‖hermiteTensorEntry x J'‖ * (2 : ℝ) ^ k := by
    unfold applyTensor
    calc
      ‖∑ J' : Fin k → Fin n, hermiteTensorEntry x J' *
          ∏ j, projPerpMatrix θ (J' j) (I j)‖ ≤
        ∑ J' : Fin k → Fin n,
          ‖hermiteTensorEntry x J' * ∏ j, projPerpMatrix θ (J' j) (I j)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ J' : Fin k → Fin n,
          ‖hermiteTensorEntry x J'‖ * (2 : ℝ) ^ k := by
        gcongr with J' hJ'
        rw [norm_mul]
        gcongr
        exact hprod J'
  calc
    ‖applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
        ∏ j, projPerpMatrix θ (J j) (I j)‖ =
      ‖applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I‖ *
        ‖∏ j, projPerpMatrix θ (J j) (I j)‖ := by rw [norm_mul]
    _ ≤ (∑ J' : Fin k → Fin n, ‖hermiteTensorEntry x J'‖ * (2 : ℝ) ^ k) *
        (2 : ℝ) ^ k := by
      gcongr
      exact hprod J

/-! ## Evaluation of the section -/

lemma projectedHermiteSection_inner_exchange {n k : ℕ}
    (A : (Fin n → ℝ) → ℝ) (hy : (Fin k → Fin n) → ℝ)
    (I : Fin k → Fin n)
    (hterm : ∀ J,
      Integrable (fun θ =>
        A θ * (hy J * ∏ j, projPerpMatrix θ (J j) (I j)))
        (sphereLaw n)) :
    ∑ J,
        ∫ θ, (A θ * ∏ j, projPerpMatrix θ (J j) (I j)) * hy J
          ∂sphereLaw n =
      ∫ θ, A θ * applyTensor (projPerpMatrix θ) (fun J => hy J) I
        ∂sphereLaw n := by
  calc
    ∑ J, ∫ θ, (A θ * ∏ j, projPerpMatrix θ (J j) (I j)) * hy J ∂sphereLaw n
        = ∑ J, ∫ θ, A θ * (hy J * ∏ j, projPerpMatrix θ (J j) (I j))
            ∂sphereLaw n := by
          apply Finset.sum_congr rfl
          intro J hJ
          apply integral_congr_ae
          filter_upwards [] with θ
          ring
    _ = ∫ θ, ∑ J, A θ * (hy J * ∏ j, projPerpMatrix θ (J j) (I j))
          ∂sphereLaw n := by
          exact (integral_finsetSum (μ := sphereLaw n)
            (Finset.univ : Finset (Fin k → Fin n))
            (fun J hJ => hterm J)).symm
    _ = ∫ θ, A θ * applyTensor (projPerpMatrix θ) (fun J => hy J) I
          ∂sphereLaw n := by
          apply integral_congr_ae
          filter_upwards [] with θ
          rw [applyTensor, Finset.mul_sum]

/-- Evaluating `projectedHermiteSectionPolynomial x` at `y` gives `projectedHermiteKernel x y`. -/
theorem eval_projectedHermiteSectionPolynomial {n k : ℕ} (hn : 0 < n)
    (x y : Fin n → ℝ) :
    MvPolynomial.eval y (projectedHermiteSectionPolynomial (k := k) x) =
      projectedHermiteKernel (k := k) x y := by
  simp only [projectedHermiteSectionPolynomial, MvPolynomial.eval_sum,
    MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_hermiteMultiPolynomial]
  have hcoeff (I J : Fin k → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          ∏ j : Fin k, projPerpMatrix θ (J j) (I j))
        (sphereLaw n) :=
    integrable_projectedHermiteSection_coefficient hn x I J
  have hinner (I : Fin k → Fin n) :
      ∑ J : Fin k → Fin n,
          (∫ θ : Fin n → ℝ,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j) ∂sphereLaw n) *
            hermiteTensorEntry y J =
        ∫ θ : Fin n → ℝ,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            ∂sphereLaw n := by
    calc
      ∑ J : Fin k → Fin n,
          (∫ θ : Fin n → ℝ,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j) ∂sphereLaw n) *
            hermiteTensorEntry y J =
          ∑ J : Fin k → Fin n,
            ∫ θ : Fin n → ℝ,
              (applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                ∏ j : Fin k, projPerpMatrix θ (J j) (I j)) *
                hermiteTensorEntry y J ∂sphereLaw n := by
            apply Finset.sum_congr rfl
            intro J hJ
            rw [integral_mul_const]
      _ = ∫ θ : Fin n → ℝ,
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            ∂sphereLaw n := by
            apply projectedHermiteSection_inner_exchange
            intro J
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (hcoeff I J).mul_const (hermiteTensorEntry y J)
  have houter (I : Fin k → Fin n) :
      Integrable (fun θ : Fin n → ℝ =>
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I)
        (sphereLaw n) := by
    have hsum : Integrable (fun θ : Fin n → ℝ =>
        ∑ J : Fin k → Fin n,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            (hermiteTensorEntry y J *
              ∏ j : Fin k, projPerpMatrix θ (J j) (I j)))
        (sphereLaw n) := by
      apply integrable_finsetSum
      intro J hJ
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (hcoeff I J).mul_const (hermiteTensorEntry y J)
    simpa only [applyTensor, Finset.mul_sum] using hsum
  calc
    ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n,
        (∫ θ : Fin n → ℝ,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            ∏ j : Fin k, projPerpMatrix θ (J j) (I j) ∂sphereLaw n) *
        hermiteTensorEntry y J =
      ∑ I : Fin k → Fin n,
        ∫ θ : Fin n → ℝ,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
          ∂sphereLaw n := by
        apply Finset.sum_congr rfl
        intro I hI
        exact hinner I
    _ = ∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
            applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
          ∂sphereLaw n := by
        exact (integral_finsetSum (μ := sphereLaw n)
          (Finset.univ : Finset (Fin k → Fin n))
          (fun I hI => houter I)).symm

/-! ## The zonal `h₃` step -/

/-- Zonal form of the `h₃` kernel: for every test function `F` there is a polynomial `q` of
degree at most `k` such that the double integral of `projectedHermiteKernel x y * F x y` over
the sphere equals that of `q (x ⬝ᵥ y) * F x y`. The hypothesis `i ≠ j` (two distinct
coordinates) forces `n ≥ 2`. -/
theorem exists_projectedHermiteKernel_zonal {n k : ℕ} (hn : 0 < n)
    {i j : Fin n} (hij : i ≠ j)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) :
    ∃ q : Polynomial ℝ, q.degree ≤ (k : WithBot ℕ) ∧
      ∫ x, ∫ y, projectedHermiteKernel (k := k) x y * F x y
          ∂sphereLaw n ∂sphereLaw n =
        ∫ x, ∫ y, q.eval (x ⬝ᵥ y) * F x y
          ∂sphereLaw n ∂sphereLaw n := by
  have hK : ∀ Q : Matrix (Fin n) (Fin n) ℝ, IsCoIsometry Q → ∀ a b,
      a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 →
        projectedHermiteKernel (k := k) (Q *ᵥ a) (Q *ᵥ b) =
          projectedHermiteKernel (k := k) a b := by
    intro Q hQ a b ha hb
    exact projectedHermiteKernel_invariant Q hQ a b
  have hp : ∀ y : Fin n → ℝ,
      projectedHermiteKernel (k := k) (Pi.single i (1 : ℝ)) y =
        MvPolynomial.eval y
          (projectedHermiteSectionPolynomial (k := k)
            (Pi.single i (1 : ℝ))) := by
    intro y
    exact (eval_projectedHermiteSectionPolynomial hn
      (Pi.single i (1 : ℝ)) y).symm
  obtain ⟨q, hq, hint⟩ :=
    exists_zonal_polynomial_sphereLaw hK hij
      (projectedHermiteSectionPolynomial (k := k) (Pi.single i (1 : ℝ))) hp F
  refine ⟨q, ?_, hint⟩
  exact hq.trans (WithBot.coe_le_coe.mpr
    (totalDegree_projectedHermiteSectionPolynomial_le
      (k := k) (Pi.single i (1 : ℝ))))

end

end UniqueGames.EldanMoshkovitz
