import UniqueGames.EldanMoshkovitz.EvenSource.TwoSphere
import Gaussian.Borell.BivariateIBP.ProductGrowth

/-!
# Even source degree, target level four: the coefficient square

Part of the lower-leakage estimate in §6 of Eldan–Moshkovitz (ECCC TR20-093).  For source degree
`K = 2*s+6` and target level four, the square of the level-four part of the restriction
`(f^{=K})|_V`, after four Gaussian integrations by parts, is

```text
(4!)⁻¹ ∑ J : Fin 4 → Fin m,
  ((K!)⁻¹ ∑ I : Fin K → Fin n, b_K(f)(I) ·
    ∑ p,q,r,t A(J₀,I_p) A(J₁,I'_q) A(J₂,I''_r) A(J₃,I'''_t) ·
      ∫ H_{K-4}(Aᵀy) dγᵐ) )²
```

(`norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_of_contraction`), where `I'`, `I''`, `I'''`
are `I` with the contracted slots successively removed.  When the row space of `A` is the
hyperplane normal to a unit vector `θ`, the residual integral is
`normalEvenHermiteCoeff (s+1) · ∏ U θ(U)` over the residual tuple `U`
(`norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_even_of_normal`).

The sum over `(I,p,q,r,t)` is then reindexed by inserting four target indices into a residual
tuple, and the inserted tuple is transported to a canonical path with the target indices in front
(`evenFourPathAggregate_barycenter_eq_canonical`).  The result,
`evenFourPathAggregate_applyRectTensor`, writes the level-four coefficient as the contraction of
`evenFourPathAggregate (barycenter K f) (Aᵀ A)` against the rows of `A`; the frame-to-sphere
estimate in `UniqueGames.EldanMoshkovitz.EvenSource.FourSphere` starts from it.  No source
coefficient or frequency is expanded.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The target index pair `(a, b)` as a tuple `Fin 2 → Fin m`. -/
def targetTwoIndex {m : ℕ} (a b : Fin m) : Fin 2 → Fin m :=
  Fin.cases a (fun _ : Fin 1 => b)

/-- The target index triple `(a, b, c)` as a tuple `Fin 3 → Fin m`. -/
def targetThreeIndex {m : ℕ} (a b c : Fin m) : Fin 3 → Fin m :=
  Fin.cases a (fun j : Fin 2 => Fin.cases b (fun _ : Fin 1 => c) j)

/-- The target index quadruple `(a, b, c, d)` as a tuple `Fin 4 → Fin m`. -/
def targetFourIndex {m : ℕ} (a b c d : Fin m) : Fin 4 → Fin m :=
  Fin.cases a (fun j : Fin 3 =>
    Fin.cases b (fun j : Fin 2 => Fin.cases c (fun _ : Fin 1 => d) j) j)

lemma targetFourIndex_explicit {m : ℕ} (a b c d : Fin m) :
    targetFourIndex a b c d = fourIndex a b c d := by
  funext j
  fin_cases j <;> rfl

set_option maxHeartbeats 4000000 in
lemma hermiteTensorEntry_four_eq_targetThree_mul_coord_sub
    {m : ℕ} (y : Fin m → ℝ) (a b c d : Fin m) :
    hermiteTensorEntry y (targetFourIndex a b c d) =
      y a * hermiteTensorEntry y (targetThreeIndex b c d) -
        (if a = b then 1 else 0) * hermiteTensorEntry y
          (targetTwoIndex c d) -
        (if a = c then 1 else 0) * hermiteTensorEntry y
          (targetTwoIndex b d) -
        (if a = d then 1 else 0) * hermiteTensorEntry y
          (targetTwoIndex b c) := by
  rw [hermiteTensorEntry_four_rec_source]
  have hzero : targetFourIndex a b c d 0 = a := by rfl
  have htail : Fin.tail (targetFourIndex a b c d) =
      targetThreeIndex b c d := by
    funext j
    fin_cases j <;> rfl
  have hremove0 : Fin.removeNth (0 : Fin 3)
      (Fin.tail (targetFourIndex a b c d)) = targetTwoIndex c d := by
    funext j
    fin_cases j <;> rfl
  have hremove1 : Fin.removeNth (1 : Fin 3)
      (Fin.tail (targetFourIndex a b c d)) = targetTwoIndex b d := by
    funext j
    fin_cases j <;> rfl
  have hremove2 : Fin.removeNth (2 : Fin 3)
      (Fin.tail (targetFourIndex a b c d)) = targetTwoIndex b c := by
    funext j
    fin_cases j <;> rfl
  rw [hzero]
  simp only [Fin.sum_univ_three]
  rw [hremove0, hremove1, hremove2, htail]
  have hT1 : targetThreeIndex b c d 1 = c := by rfl
  have hT2 : targetThreeIndex b c d 2 = d := by rfl
  rw [hT1, hT2]
  simp [targetThreeIndex]
  simp [eq_comm]
  ring

lemma gradient_targetThreeIndex
    {m : ℕ} (y : Fin m → ℝ) (a b c d : Fin m) :
    gradient' (fun z : Fin m → ℝ => hermiteTensorEntry z (targetThreeIndex b c d)) y a =
      (if a = b then 1 else 0) * hermiteTensorEntry y (targetTwoIndex c d) +
      (if a = c then 1 else 0) * hermiteTensorEntry y (targetTwoIndex b d) +
      (if a = d then 1 else 0) * hermiteTensorEntry y (targetTwoIndex b c) := by
  have h := gradient_hermiteTensorEntry_three
    (A := (1 : Matrix (Fin m) (Fin m) ℝ))
    (I := targetThreeIndex b c d) a y
  have hT0 : targetThreeIndex b c d 0 = b := by rfl
  have hT1 : targetThreeIndex b c d 1 = c := by rfl
  have hT2 : targetThreeIndex b c d 2 = d := by rfl
  have h2cd0 : targetTwoIndex c d 0 = c := by rfl
  have h2cd1 : targetTwoIndex c d 1 = d := by
    change Fin.cases c (fun _ : Fin 1 => d) ((0 : Fin 1).succ) = d
    rw [Fin.cases_succ]
  have h2bd1 : targetTwoIndex b d 1 = d := by
    change Fin.cases b (fun _ : Fin 1 => d) ((0 : Fin 1).succ) = d
    rw [Fin.cases_succ]
  have h2bc1 : targetTwoIndex b c 1 = c := by
    change Fin.cases b (fun _ : Fin 1 => c) ((0 : Fin 1).succ) = c
    rw [Fin.cases_succ]
  have hcd : hermiteTensorEntry y (targetTwoIndex c d) =
      y c * y d - (if c = d then 1 else 0) := by
    rw [hermiteTensorEntry_two]
    rw [h2cd0, h2cd1]
  have hbd : hermiteTensorEntry y (targetTwoIndex b d) =
      y b * y d - (if b = d then 1 else 0) := by
    rw [hermiteTensorEntry_two]
    have h2bd0 : targetTwoIndex b d 0 = b := by rfl
    rw [h2bd0, h2bd1]
  have hbc : hermiteTensorEntry y (targetTwoIndex b c) =
      y b * y c - (if b = c then 1 else 0) := by
    rw [hermiteTensorEntry_two]
    have h2bc0 : targetTwoIndex b c 0 = b := by rfl
    rw [h2bc0, h2bc1]
  have hIdfun : (fun z : Fin m → ℝ =>
      embed (1 : Matrix (Fin m) (Fin m) ℝ) z) = (fun z => z) := by
    funext z
    funext i
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.one_apply]
  have hfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetThreeIndex b c d)) =
      (fun z => hermiteTensorEntry z (targetThreeIndex b c d)) := by
    funext z
    exact congrArg (fun v => hermiteTensorEntry v (targetThreeIndex b c d))
      (congrFun hIdfun z)
  rw [hfun, hT0, hT1, hT2] at h
  rw [hcd, hbd, hbc]
  simpa [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.one_apply] using h

set_option maxHeartbeats 3000000 in
lemma mul_fderiv_polynomial_growth
    {m : ℕ} {F G : (Fin m → ℝ) → ℝ}
    (hF_cont : ContDiff ℝ 2 F) (hG_cont : ContDiff ℝ 2 G)
    {CF pF CG pG CFd pFd CGd pGd : ℝ}
    (hCF : 0 < CF) (hpF : 0 ≤ pF) (hCG : 0 < CG) (hpG : 0 ≤ pG)
    (hCFd : 0 < CFd) (hpFd : 0 ≤ pFd) (hCGd : 0 < CGd) (hpGd : 0 ≤ pGd)
    (hF_bound : ∀ z, ‖F z‖ ≤ CF * (1 + ‖z‖ ^ pF))
    (hG_bound : ∀ z, ‖G z‖ ≤ CG * (1 + ‖z‖ ^ pG))
    (hF_deriv_bound : ∀ z, ‖fderiv ℝ F z‖ ≤ CFd * (1 + ‖z‖ ^ pFd))
    (hG_deriv_bound : ∀ z, ‖fderiv ℝ G z‖ ≤ CGd * (1 + ‖z‖ ^ pGd)) :
    ∃ (C p : ℝ), 0 < C ∧ 0 ≤ p ∧
      ∀ z, ‖fderiv ℝ (fun w => F w * G w) z‖ ≤ C * (1 + ‖z‖ ^ p) := by
  have hfirst (i : Fin m) := Gaussian.mul_gradient'_polynomial_growth hF_cont
    hCG hpG hCFd hpFd hG_bound hF_deriv_bound i
  have hsecond (i : Fin m) := Gaussian.mul_gradient'_polynomial_growth hG_cont
    hCF hpF hCGd hpGd hF_bound hG_deriv_bound i
  choose C₁ p₁ hC₁ hp₁ hbound₁ using hfirst
  choose C₂ p₂ hC₂ hp₂ hbound₂ using hsecond
  let pTot : ℝ := (Finset.univ : Finset (Fin m)).sum
      (fun i => p₁ i + p₂ i)
  have hpTot : 0 ≤ pTot := by
    dsimp [pTot]
    exact Finset.sum_nonneg (fun i _ => add_nonneg (hp₁ i) (hp₂ i))
  have hpow_lift {q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ pTot)
      (r : ℝ) (hr : 0 ≤ r) : 1 + r ^ q ≤ 2 * (1 + r ^ pTot) := by
    by_cases hr1 : r ≤ 1
    · have hqpow : r ^ q ≤ 1 := Real.rpow_le_one hr hr1 hq
      nlinarith [Real.rpow_nonneg hr pTot]
    · have hr1' : 1 ≤ r := le_of_not_ge hr1
      have hpow : r ^ q ≤ r ^ pTot :=
        Real.rpow_le_rpow_of_exponent_le hr1' hqp
      nlinarith [Real.rpow_nonneg hr pTot]
  have hp₁P (i : Fin m) : p₁ i ≤ pTot := by
    have hi : p₁ i + p₂ i ≤ pTot := by
      dsimp [pTot]
      exact Finset.single_le_sum
        (fun j _ => add_nonneg (hp₁ j) (hp₂ j)) (Finset.mem_univ i)
    linarith [hp₂ i]
  have hp₂P (i : Fin m) : p₂ i ≤ pTot := by
    have hi : p₁ i + p₂ i ≤ pTot := by
      dsimp [pTot]
      exact Finset.single_le_sum
        (fun j _ => add_nonneg (hp₁ j) (hp₂ j)) (Finset.mem_univ i)
    linarith [hp₁ i]
  let H : (Fin m → ℝ) → ℝ := fun w => F w * G w
  have hH_cont : ContDiff ℝ 2 H := by
    simpa [H] using hF_cont.mul hG_cont
  have hgrad (z : Fin m → ℝ) (i : Fin m) :
      gradient' H z i = gradient' F z i * G z + F z * gradient' G z i := by
    have hprod : (F * G) = (fun w => F w * G w) := by
      funext w
      rfl
    dsimp [H]
    rw [← hprod]
    exact Gaussian.gradient'_mul F G z
      ((hF_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt)
      ((hG_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt) i
  have hterm₁ (z : Fin m → ℝ) (i : Fin m) :
      ‖G z * gradient' F z i‖ ≤
        2 * C₁ i * (1 + ‖z‖ ^ pTot) := by
    calc
      ‖G z * gradient' F z i‖ ≤ C₁ i * (1 + ‖z‖ ^ p₁ i) := hbound₁ i z
      _ ≤ C₁ i * (2 * (1 + ‖z‖ ^ pTot)) := by
        exact mul_le_mul_of_nonneg_left
          (hpow_lift (hp₁ i) (hp₁P i) ‖z‖ (norm_nonneg z)) (le_of_lt (hC₁ i))
      _ = 2 * C₁ i * (1 + ‖z‖ ^ pTot) := by ring
  have hterm₂ (z : Fin m → ℝ) (i : Fin m) :
      ‖F z * gradient' G z i‖ ≤
        2 * C₂ i * (1 + ‖z‖ ^ pTot) := by
    calc
      ‖F z * gradient' G z i‖ ≤ C₂ i * (1 + ‖z‖ ^ p₂ i) := hbound₂ i z
      _ ≤ C₂ i * (2 * (1 + ‖z‖ ^ pTot)) := by
        exact mul_le_mul_of_nonneg_left
          (hpow_lift (hp₂ i) (hp₂P i) ‖z‖ (norm_nonneg z)) (le_of_lt (hC₂ i))
      _ = 2 * C₂ i * (1 + ‖z‖ ^ pTot) := by ring
  have hgrad_bound (z : Fin m → ℝ) (i : Fin m) :
      ‖gradient' H z i‖ ≤
        (2 * C₁ i + 2 * C₂ i) * (1 + ‖z‖ ^ pTot) := by
    rw [hgrad]
    calc
      ‖gradient' F z i * G z + F z * gradient' G z i‖ ≤
          ‖gradient' F z i * G z‖ + ‖F z * gradient' G z i‖ := norm_add_le _ _
      _ ≤ 2 * C₁ i * (1 + ‖z‖ ^ pTot) +
          2 * C₂ i * (1 + ‖z‖ ^ pTot) := by
            exact add_le_add (by simpa [mul_comm] using hterm₁ z i) (hterm₂ z i)
      _ = (2 * C₁ i + 2 * C₂ i) * (1 + ‖z‖ ^ pTot) := by ring
  let D : ℝ := ∑ i : Fin m, (2 * C₁ i + 2 * C₂ i)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact Finset.sum_nonneg (fun i _ => add_nonneg (mul_nonneg (by norm_num) (le_of_lt (hC₁ i)))
      (mul_nonneg (by norm_num) (le_of_lt (hC₂ i))))
  refine ⟨D + 1, pTot, by linarith, hpTot, ?_⟩
  intro z
  calc
    ‖fderiv ℝ H z‖ ≤ ∑ i : Fin m, ‖gradient' H z i‖ :=
      Gaussian.OrnsteinUhlenbeck.norm_fderiv_le_sum_norm_gradient' H
        (hH_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) z
    _ ≤ ∑ i : Fin m, (2 * C₁ i + 2 * C₂ i) * (1 + ‖z‖ ^ pTot) := by
      exact Finset.sum_le_sum (fun i _ => hgrad_bound z i)
    _ = D * (1 + ‖z‖ ^ pTot) := by
      simp [D, Finset.sum_mul]
    _ ≤ (D + 1) * (1 + ‖z‖ ^ pTot) := by
      have hfactor : 0 ≤ 1 + ‖z‖ ^ pTot := by positivity
      nlinarith

set_option maxHeartbeats 8000000 in
lemma integral_hermiteTensorEntry_restrict_mul_four_pair_gaussianIBP
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 4) → Fin n) (a b c d : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetFourIndex a b c d)
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y a *
            hermiteTensorEntry y (targetThreeIndex b c d)
          ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry (embed A z) I
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetThreeIndex b c d)
  let H4 : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFourIndex a b c d)
  let H2cd : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetTwoIndex c d)
  let H2bd : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetTwoIndex b d)
  let H2bc : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetTwoIndex b c)
  let H : (Fin m → ℝ) → ℝ := fun z => F z * G z
  have hF_cont : ContDiff ℝ 2 F := by
    simpa [F] using contDiff_hermiteTensorEntry_restrict A I
  obtain ⟨CF, pF, hCF, hFbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth A I
  obtain ⟨CFd, pFd, hCFd, hFderivbound⟩ :=
    hermiteTensorEntry_restrict_fderiv_polynomial_growth A I
  have hF_bound : ∀ z : Fin m → ℝ,
      ‖F z‖ ≤ CF * (1 + ‖z‖ ^ (pF : ℝ)) := by
    intro z
    simpa [F, Real.rpow_natCast] using hFbound z
  have hF_deriv_bound : ∀ z : Fin m → ℝ,
      ‖fderiv ℝ F z‖ ≤ CFd * (1 + ‖z‖ ^ (pFd : ℝ)) := by
    intro z
    simpa [F, Real.rpow_natCast] using hFderivbound z
  have hIdfun : (fun z : Fin m → ℝ =>
      embed (1 : Matrix (Fin m) (Fin m) ℝ) z) = (fun z => z) := by
    funext z
    funext i
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.one_apply]
  have hId (z : Fin m → ℝ) :
      embed (1 : Matrix (Fin m) (Fin m) ℝ) z = z := congrFun hIdfun z
  have hGfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetThreeIndex b c d)) = G := by
    funext z
    simp [G, hId z]
  have hH4fun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetFourIndex a b c d)) = H4 := by
    funext z
    simp [H4, hId z]
  have hH2cdfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetTwoIndex c d)) = H2cd := by
    funext z
    simp [H2cd, hId z]
  have hH2bdfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetTwoIndex b d)) = H2bd := by
    funext z
    simp [H2bd, hId z]
  have hH2bcfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetTwoIndex b c)) = H2bc := by
    funext z
    simp [H2bc, hId z]
  have hG_cont : ContDiff ℝ 2 G := by
    have h := contDiff_hermiteTensorEntry_restrict
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetThreeIndex b c d)
    rw [hGfun] at h
    exact h
  have hG_bound : ∃ CG pG : ℝ, 0 < CG ∧ 0 ≤ pG ∧
      ∀ z : Fin m → ℝ, ‖G z‖ ≤ CG * (1 + ‖z‖ ^ pG) := by
    obtain ⟨CG, pG, hCG, hpG, hbound⟩ :=
      hermiteTensorEntry_three_polynomial_growth
        (A := (1 : Matrix (Fin m) (Fin m) ℝ))
        (I := targetThreeIndex b c d)
    refine ⟨CG, pG, hCG, hpG, ?_⟩
    intro z
    have hpoint := congrFun hGfun z
    have h := hbound z
    rw [hpoint] at h
    exact h
  obtain ⟨CG, pG, hCG, hpG, hG_bound⟩ := hG_bound
  have hG_deriv_bound : ∃ CGd pGd : ℝ, 0 < CGd ∧ 0 ≤ pGd ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ G z‖ ≤ CGd * (1 + ‖z‖ ^ pGd) := by
    obtain ⟨CGd, pGd, hCGd, hbound⟩ :=
      hermiteTensorEntry_restrict_fderiv_polynomial_growth
        (A := (1 : Matrix (Fin m) (Fin m) ℝ))
        (I := targetThreeIndex b c d)
    refine ⟨CGd, (pGd : ℝ), hCGd, by positivity, ?_⟩
    intro z
    have hbound' := hbound z
    rw [hGfun] at hbound'
    simpa [Real.rpow_natCast] using hbound'
  obtain ⟨CGd, pGd, hCGd, hpGd, hG_deriv_bound⟩ := hG_deriv_bound
  have hproduct_bound {Q R : (Fin m → ℝ) → ℝ} {CQ q CR r : ℝ}
      (hCQ : 0 < CQ) (hq : 0 ≤ q) (hCR : 0 < CR) (hr : 0 ≤ r)
      (hQ : ∀ z : Fin m → ℝ, ‖Q z‖ ≤ CQ * (1 + ‖z‖ ^ q))
      (hR : ∀ z : Fin m → ℝ, ‖R z‖ ≤ CR * (1 + ‖z‖ ^ r)) :
      ∀ z : Fin m → ℝ,
        ‖Q z * R z‖ ≤ 4 * CQ * CR * (1 + ‖z‖ ^ (q + r)) := by
    intro z
    calc
      ‖Q z * R z‖ = ‖Q z‖ * ‖R z‖ := norm_mul _ _
      _ ≤ (CQ * (1 + ‖z‖ ^ q)) * (CR * (1 + ‖z‖ ^ r)) := by
        exact mul_le_mul (hQ z) (hR z) (norm_nonneg _) (by positivity)
      _ = CQ * CR * ((1 + ‖z‖ ^ q) * (1 + ‖z‖ ^ r)) := by ring
      _ ≤ CQ * CR * (4 * (1 + ‖z‖ ^ (q + r))) := by
        exact mul_le_mul_of_nonneg_left
          (Gaussian.polyGrowthProductExponentSumBoundNorm hq hr z) (by positivity)
      _ = 4 * CQ * CR * (1 + ‖z‖ ^ (q + r)) := by ring
  have hFG_bound : ∀ z : Fin m → ℝ,
      ‖F z * G z‖ ≤ 4 * CF * CG *
        (1 + ‖z‖ ^ ((pF : ℝ) + pG)) := by
    exact hproduct_bound hCF (by positivity) hCG hpG hF_bound hG_bound
  have hH_cont : ContDiff ℝ 2 H := by
    simpa [H] using hF_cont.mul hG_cont
  obtain ⟨CHd, pHd, hCHd, hpHd, hH_deriv_bound⟩ :=
    mul_fderiv_polynomial_growth hF_cont hG_cont
      hCF (by positivity) hCG hpG hCFd (by positivity) hCGd hpGd
      hF_bound hG_bound hF_deriv_bound hG_deriv_bound
  have hgradFprod := Gaussian.mul_gradient'_polynomial_growth hF_cont
    hCG hpG hCFd (by positivity) hG_bound hF_deriv_bound
  choose Cfg pfg hCfg hpfg hgradFprod using hgradFprod
  have hFgradGprod := Gaussian.mul_gradient'_polynomial_growth hG_cont
    hCF (by positivity) hCGd hpGd hF_bound hG_deriv_bound
  choose Cgf pgf hCgf hpgf hFgradGprod using hFgradGprod
  have hFGrowth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖H z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    refine ⟨4 * CF * CG, (pF : ℝ) + pG, by positivity, by positivity, ?_⟩
    intro z
    simpa [H] using hFG_bound z
  have hIBP := Gaussian.gaussianIBP_poly (g := H) (i := a)
    ((hH_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one)
    hFGrowth (by exact ⟨CHd, pHd, hCHd, hpHd, hH_deriv_bound⟩)
  have hIBP' :
      ∫ y : Fin m → ℝ, y a * (F y * G y)
          ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ, gradient' H y a
          ∂(_root_.gaussianPi m) := by
    simpa only [H, _root_.gaussianPi] using hIBP
  let δab : ℝ := if a = b then 1 else 0
  let δac : ℝ := if a = c then 1 else 0
  let δad : ℝ := if a = d then 1 else 0
  have hrec (z : Fin m → ℝ) :
      H4 z = z a * G z - δab * H2cd z - δac * H2bd z - δad * H2bc z := by
    simpa [H4, G, H2cd, H2bd, H2bc, δab, δac, δad] using
      hermiteTensorEntry_four_eq_targetThree_mul_coord_sub z a b c d
  have hgradG (z : Fin m → ℝ) :
      gradient' G z a = δab * H2cd z + δac * H2bd z + δad * H2bc z := by
    simpa [G, H2cd, H2bd, H2bc, δab, δac, δad] using
      gradient_targetThreeIndex z a b c d
  obtain ⟨C4, p4, hC4, h4bound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetFourIndex a b c d)
  have hH4_bound : ∀ z : Fin m → ℝ,
      ‖H4 z‖ ≤ C4 * (1 + ‖z‖ ^ (p4 : ℝ)) := by
    intro z
    have h := h4bound z
    rw [congrFun hH4fun z] at h
    simpa [Real.rpow_natCast] using h
  obtain ⟨C2cd, p2cd, hC2cd, h2cdbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetTwoIndex c d)
  obtain ⟨C2bd, p2bd, hC2bd, h2bdbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetTwoIndex b d)
  obtain ⟨C2bc, p2bc, hC2bc, h2bcbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetTwoIndex b c)
  have hH2cd_bound : ∀ z : Fin m → ℝ,
      ‖H2cd z‖ ≤ C2cd * (1 + ‖z‖ ^ (p2cd : ℝ)) := by
    intro z
    have h := h2cdbound z
    rw [congrFun hH2cdfun z] at h
    simpa [Real.rpow_natCast] using h
  have hH2bd_bound : ∀ z : Fin m → ℝ,
      ‖H2bd z‖ ≤ C2bd * (1 + ‖z‖ ^ (p2bd : ℝ)) := by
    intro z
    have h := h2bdbound z
    rw [congrFun hH2bdfun z] at h
    simpa [Real.rpow_natCast] using h
  have hH2bc_bound : ∀ z : Fin m → ℝ,
      ‖H2bc z‖ ≤ C2bc * (1 + ‖z‖ ^ (p2bc : ℝ)) := by
    intro z
    have h := h2bcbound z
    rw [congrFun hH2bcfun z] at h
    simpa [Real.rpow_natCast] using h
  have hH4_cont : ContDiff ℝ 2 H4 := by
    have h := contDiff_hermiteTensorEntry_restrict
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetFourIndex a b c d)
    rw [hH4fun] at h
    exact h
  have hH2cd_cont : ContDiff ℝ 2 H2cd := by
    have h := contDiff_hermiteTensorEntry_restrict
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetTwoIndex c d)
    rw [hH2cdfun] at h
    exact h
  have hH2bd_cont : ContDiff ℝ 2 H2bd := by
    have h := contDiff_hermiteTensorEntry_restrict
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetTwoIndex b d)
    rw [hH2bdfun] at h
    exact h
  have hH2bc_cont : ContDiff ℝ 2 H2bc := by
    have h := contDiff_hermiteTensorEntry_restrict
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetTwoIndex b c)
    rw [hH2bcfun] at h
    exact h
  have hF4_bound : ∀ z : Fin m → ℝ,
      ‖F z * H4 z‖ ≤ 4 * CF * C4 *
        (1 + ‖z‖ ^ ((pF : ℝ) + p4)) := by
    exact hproduct_bound hCF (by positivity) hC4 (by positivity)
      hF_bound hH4_bound
  have hF2cd_bound : ∀ z : Fin m → ℝ,
      ‖F z * H2cd z‖ ≤ 4 * CF * C2cd *
        (1 + ‖z‖ ^ ((pF : ℝ) + p2cd)) := by
    exact hproduct_bound hCF (by positivity) hC2cd (by positivity)
      hF_bound hH2cd_bound
  have hF2bd_bound : ∀ z : Fin m → ℝ,
      ‖F z * H2bd z‖ ≤ 4 * CF * C2bd *
        (1 + ‖z‖ ^ ((pF : ℝ) + p2bd)) := by
    exact hproduct_bound hCF (by positivity) hC2bd (by positivity)
      hF_bound hH2bd_bound
  have hF2bc_bound : ∀ z : Fin m → ℝ,
      ‖F z * H2bc z‖ ≤ 4 * CF * C2bc *
        (1 + ‖z‖ ^ ((pF : ℝ) + p2bc)) := by
    exact hproduct_bound hCF (by positivity) hC2bc (by positivity)
      hF_bound hH2bc_bound
  have hcoord_bound (i : Fin m) (z : Fin m → ℝ) :
      ‖z i‖ ≤ 1 * (1 + ‖z‖ ^ (1 : ℝ)) := by
    calc
      ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
      _ ≤ 1 * (1 + ‖z‖ ^ (1 : ℝ)) := by
        simp only [Real.rpow_one]
        nlinarith [norm_nonneg z]
  have hmain_bound : ∀ z : Fin m → ℝ,
      ‖F z * (z a * G z)‖ ≤ 4 * (4 * CF * CG) *
        (1 + ‖z‖ ^ ((pF : ℝ) + pG + 1)) := by
    have h := hproduct_bound
      (Q := fun w : Fin m → ℝ => F w * G w)
      (R := fun w : Fin m → ℝ => w a)
      (CQ := 4 * CF * CG) (q := (pF : ℝ) + pG)
      (CR := (1 : ℝ)) (r := (1 : ℝ))
      (by positivity) (by positivity) (by norm_num) (by norm_num)
      hFG_bound (hcoord_bound a)
    intro z
    convert h z using 1 <;> ring_nf
  have hgradF_G_bound : ∀ z : Fin m → ℝ,
      ‖gradient' F z a * G z‖ ≤ Cfg a *
        (1 + ‖z‖ ^ pfg a) := by
    intro z
    simpa [mul_comm] using hgradFprod a z
  have hF_gradG_bound : ∀ z : Fin m → ℝ,
      ‖F z * gradient' G z a‖ ≤ Cgf a *
        (1 + ‖z‖ ^ pgf a) := by
    intro z
    exact hFgradGprod a z
  have integrable_of_bound {g : (Fin m → ℝ) → ℝ}
      (hg : Continuous g) {K r : ℝ} (hK : 0 < K) (hr : 0 ≤ r)
      (hbound : ∀ z : Fin m → ℝ, ‖g z‖ ≤ K * (1 + ‖z‖ ^ r)) :
      Integrable g (_root_.gaussianPi m) := by
    exact Integrable.mono'
      (polynomial_times_gaussian_integrable K r hr)
      hg.aestronglyMeasurable (ae_of_all _ hbound)
  have hF4_int : Integrable (fun z => F z * H4 z)
      (_root_.gaussianPi m) :=
    integrable_of_bound
      (hF_cont.continuous.mul hH4_cont.continuous)
      (by positivity) (by positivity) hF4_bound
  have hF2cd_int : Integrable (fun z => F z * H2cd z)
      (_root_.gaussianPi m) :=
    integrable_of_bound
      (hF_cont.continuous.mul hH2cd_cont.continuous)
      (by positivity) (by positivity) hF2cd_bound
  have hF2bd_int : Integrable (fun z => F z * H2bd z)
      (_root_.gaussianPi m) :=
    integrable_of_bound
      (hF_cont.continuous.mul hH2bd_cont.continuous)
      (by positivity) (by positivity) hF2bd_bound
  have hF2bc_int : Integrable (fun z => F z * H2bc z)
      (_root_.gaussianPi m) :=
    integrable_of_bound
      (hF_cont.continuous.mul hH2bc_cont.continuous)
      (by positivity) (by positivity) hF2bc_bound
  have hmain_int : Integrable (fun z => F z * (z a * G z))
      (_root_.gaussianPi m) :=
    integrable_of_bound
      (hF_cont.continuous.mul ((continuous_apply a).mul hG_cont.continuous))
      (by positivity) (by positivity) hmain_bound
  have hgradF_G_int : Integrable (fun z => gradient' F z a * G z)
      (_root_.gaussianPi m) :=
    integrable_of_bound
      ((continuous_gradient' F hF_cont a).mul hG_cont.continuous)
      (hCfg a) (hpfg a) hgradF_G_bound
  have hF_gradG_int : Integrable (fun z => F z * gradient' G z a)
      (_root_.gaussianPi m) :=
    integrable_of_bound
      (hF_cont.continuous.mul (continuous_gradient' G hG_cont a))
      (hCgf a) (hpgf a) hF_gradG_bound
  have hδab_int : Integrable (fun z => δab * (F z * H2cd z))
      (_root_.gaussianPi m) := hF2cd_int.const_mul δab
  have hδac_int : Integrable (fun z => δac * (F z * H2bd z))
      (_root_.gaussianPi m) := hF2bd_int.const_mul δac
  have hδad_int : Integrable (fun z => δad * (F z * H2bc z))
      (_root_.gaussianPi m) := hF2bc_int.const_mul δad
  have hHgrad (z : Fin m → ℝ) :
      gradient' H z a = gradient' F z a * G z + F z * gradient' G z a := by
    have hprod : (F * G) = (fun w => F w * G w) := by
      funext w
      rfl
    dsimp [H]
    rw [← hprod]
    exact Gaussian.gradient'_mul F G z
      ((hF_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt)
      ((hG_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt) a
  have hleft :
      (∫ z : Fin m → ℝ, F z * (z a * G z)
          ∂(_root_.gaussianPi m)) =
        ∫ z : Fin m → ℝ, z a * (F z * G z)
          ∂(_root_.gaussianPi m) := by
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  have hgrad_expand :
      (∫ z : Fin m → ℝ, gradient' H z a
          ∂(_root_.gaussianPi m)) =
        (∫ z : Fin m → ℝ, gradient' F z a * G z
            ∂(_root_.gaussianPi m)) +
          ∫ z : Fin m → ℝ, F z * gradient' G z a
            ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ,
          (gradient' F z a * G z + F z * gradient' G z a)
            ∂(_root_.gaussianPi m) := by
              apply integral_congr_ae
              filter_upwards [] with z
              exact hHgrad z
      _ = _ := by
        rw [integral_add hgradF_G_int hF_gradG_int]
  have hgradG_expand :
      (∫ z : Fin m → ℝ, F z * gradient' G z a
          ∂(_root_.gaussianPi m)) =
        (∫ z : Fin m → ℝ, δab * (F z * H2cd z)
            ∂(_root_.gaussianPi m)) +
          (∫ z : Fin m → ℝ, δac * (F z * H2bd z)
            ∂(_root_.gaussianPi m)) +
          ∫ z : Fin m → ℝ, δad * (F z * H2bc z)
            ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ,
          (δab * (F z * H2cd z) + δac * (F z * H2bd z)) +
            δad * (F z * H2bc z)
            ∂(_root_.gaussianPi m) := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [hgradG]
              ring
      _ = _ := by
        have hadd₁ :
            (∫ z : Fin m → ℝ,
                δab * (F z * H2cd z) + δac * (F z * H2bd z)
                ∂(_root_.gaussianPi m)) =
              (∫ z : Fin m → ℝ, δab * (F z * H2cd z)
                  ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δac * (F z * H2bd z)
                  ∂(_root_.gaussianPi m) := by
          simpa only [Pi.add_apply] using
            (integral_add hδab_int hδac_int)
        calc
          _ = (∫ z : Fin m → ℝ,
                δab * (F z * H2cd z) + δac * (F z * H2bd z)
                ∂(_root_.gaussianPi m)) +
              ∫ z : Fin m → ℝ, δad * (F z * H2bc z)
                ∂(_root_.gaussianPi m) := by
            simpa only [Pi.add_apply] using
              (integral_add (hδab_int.add hδac_int) hδad_int)
          _ = _ := by rw [hadd₁]
  have hmain_eq :
      (∫ z : Fin m → ℝ, F z * (z a * G z)
          ∂(_root_.gaussianPi m)) =
        (∫ z : Fin m → ℝ, gradient' F z a * G z
            ∂(_root_.gaussianPi m)) +
          ∫ z : Fin m → ℝ, F z * gradient' G z a
            ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ, z a * (F z * G z)
          ∂(_root_.gaussianPi m) := hleft
      _ = ∫ z : Fin m → ℝ, gradient' H z a
          ∂(_root_.gaussianPi m) := hIBP'
      _ = _ := hgrad_expand
  have hfour_expand :
      (∫ z : Fin m → ℝ, F z * H4 z
          ∂(_root_.gaussianPi m)) =
        ((∫ z : Fin m → ℝ, F z * (z a * G z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δab * (F z * H2cd z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δac * (F z * H2bd z)
            ∂(_root_.gaussianPi m) -
          ∫ z : Fin m → ℝ, δad * (F z * H2bc z)
            ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ,
          (F z * (z a * G z) - δab * (F z * H2cd z) -
            δac * (F z * H2bd z)) - δad * (F z * H2bc z)
            ∂(_root_.gaussianPi m) := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [hrec]
              ring
      _ = _ := by
        have hsub₁ :
            (∫ z : Fin m → ℝ,
                F z * (z a * G z) - δab * (F z * H2cd z)
                ∂(_root_.gaussianPi m)) =
              (∫ z : Fin m → ℝ, F z * (z a * G z)
                  ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δab * (F z * H2cd z)
                  ∂(_root_.gaussianPi m) := by
          simpa only [Pi.sub_apply] using
            (integral_sub hmain_int hδab_int)
        have hsub₂ :
            (∫ z : Fin m → ℝ,
                (F z * (z a * G z) - δab * (F z * H2cd z)) -
                  δac * (F z * H2bd z)
                ∂(_root_.gaussianPi m)) =
              (∫ z : Fin m → ℝ, F z * (z a * G z)
                  ∂(_root_.gaussianPi m) -
                ∫ z : Fin m → ℝ, δab * (F z * H2cd z)
                  ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δac * (F z * H2bd z)
                  ∂(_root_.gaussianPi m) := by
          calc
            _ = (∫ z : Fin m → ℝ,
                  F z * (z a * G z) - δab * (F z * H2cd z)
                  ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δac * (F z * H2bd z)
                  ∂(_root_.gaussianPi m) := by
              simpa only [Pi.sub_apply] using
                (integral_sub (hmain_int.sub hδab_int) hδac_int)
            _ = _ := by rw [hsub₁]
        calc
          _ = (∫ z : Fin m → ℝ,
                (F z * (z a * G z) - δab * (F z * H2cd z)) -
                  δac * (F z * H2bd z)
                ∂(_root_.gaussianPi m)) -
              ∫ z : Fin m → ℝ, δad * (F z * H2bc z)
                ∂(_root_.gaussianPi m) := by
            simpa only [Pi.sub_apply] using
              (integral_sub ((hmain_int.sub hδab_int).sub hδac_int)
                hδad_int)
          _ = _ := by rw [hsub₂]
  change (∫ z : Fin m → ℝ, F z * H4 z
      ∂(_root_.gaussianPi m)) =
    ∫ z : Fin m → ℝ, gradient' F z a * G z
      ∂(_root_.gaussianPi m)
  calc
    _ = ((∫ z : Fin m → ℝ, F z * (z a * G z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δab * (F z * H2cd z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δac * (F z * H2bd z)
            ∂(_root_.gaussianPi m) -
          ∫ z : Fin m → ℝ, δad * (F z * H2bc z)
            ∂(_root_.gaussianPi m) := hfour_expand
    _ = ((∫ z : Fin m → ℝ, gradient' F z a * G z
              ∂(_root_.gaussianPi m)) +
          ∫ z : Fin m → ℝ, F z * gradient' G z a
            ∂(_root_.gaussianPi m) -
          ∫ z : Fin m → ℝ, δab * (F z * H2cd z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δac * (F z * H2bd z)
            ∂(_root_.gaussianPi m) -
          ∫ z : Fin m → ℝ, δad * (F z * H2bc z)
            ∂(_root_.gaussianPi m) := by rw [hmain_eq]
    _ = ∫ z : Fin m → ℝ, gradient' F z a * G z
          ∂(_root_.gaussianPi m) := by
      rw [hgradG_expand]
      ring

set_option maxHeartbeats 5000000 in
/-- Four Gaussian integrations by parts: the Gaussian integral of a restricted source Hermite
tensor entry against the target entry `H(a, b, c, d)` is the sum over four successively
contracted source slots of the row entries of `A`, times the integral of the restricted residual
entry. -/
lemma integral_hermiteTensorEntry_restrict_mul_four_pair_eq_integral_fourth_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 4) → Fin n) (a b c d : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetFourIndex a b c d)
          ∂(_root_.gaussianPi m) =
      ∑ p : Fin (k + 4), A a (I p) *
        (∑ q : Fin (k + 3), A b ((Fin.removeNth p I) q) *
          (∑ r : Fin (k + 2),
            A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
              (∑ t : Fin (k + 1),
                A d ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
                  (∫ y : Fin m → ℝ,
                    hermiteTensorEntry (embed A y)
                      (Fin.removeNth t
                        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))
                    ∂(_root_.gaussianPi m))))) := by
  classical
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetThreeIndex b c d)
  have htarget3_mem : MemLp G 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetThreeIndex b c d)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetThreeIndex b c d))
  have hpoly_mem : ∀ (t : ℕ) (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hinner_int (p : Fin (k + 4)) :
      Integrable
        (fun y : Fin m → ℝ =>
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
        (_root_.gaussianPi m) := by
    exact (hpoly_mem (k + 3) (Fin.removeNth p I)).integrable_mul htarget3_mem
  have houter_int (p : Fin (k + 4)) :
      Integrable
        (fun y : Fin m → ℝ =>
          A a (I p) *
            (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y))
        (_root_.gaussianPi m) :=
    (hinner_int p).const_mul _
  have hpoint :
      (fun y : Fin m → ℝ =>
        gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y a * G y) =
      (fun y : Fin m → ℝ =>
        ∑ p : Fin (k + 4), A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)) := by
    funext y
    rw [gradient_hermiteTensorEntry_restrict]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hfirst := integral_hermiteTensorEntry_restrict_mul_four_pair_gaussianIBP
    (A := A) (I := I) (a := a) (b := b) (c := c) (d := d)
  calc
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetFourIndex a b c d)
          ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ =>
            hermiteTensorEntry (embed A z) I) y a * G y
          ∂(_root_.gaussianPi m) := by
      simpa [G] using hfirst
    _ = ∫ y : Fin m → ℝ,
        ∑ p : Fin (k + 4), A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
          ∂(_root_.gaussianPi m) := by
      rw [hpoint]
    _ = ∑ p : Fin (k + 4),
        ∫ y : Fin m → ℝ,
          A a (I p) *
            (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
            ∂(_root_.gaussianPi m) := by
      rw [integral_finsetSum]
      intro p hp
      exact houter_int p
    _ = ∑ p : Fin (k + 4), A a (I p) *
        (∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y
          ∂(_root_.gaussianPi m)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [integral_const_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      apply congrArg (fun x : ℝ => A a (I p) * x)
      have htriple :=
        integral_hermiteTensorEntry_restrict_mul_three_pair_eq_integral_triple_contraction
          (A := A) (I := Fin.removeNth p I) (a := b) (b := c) (c := d)
      change (∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) *
            hermiteTensorEntry y
              (Fin.cases b
                (fun j : Fin 2 => Fin.cases c (fun _ : Fin 1 => d) j))
            ∂(_root_.gaussianPi m)) = _
      exact htriple

set_option maxHeartbeats 5000000 in
lemma barycenter_four_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (a b c d : Fin m) :
    barycenter 4
        (mvEval (restrictPoly A (levelTruncMv (n := n) (k + 4) f)))
        (targetFourIndex a b c d) =
      (Nat.factorial (k + 4) : ℝ)⁻¹ *
        ∑ I : Fin (k + 4) → Fin n, barycenter (k + 4) f I *
          (∑ p : Fin (k + 4), A a (I p) *
            (∑ q : Fin (k + 3), A b ((Fin.removeNth p I) q) *
              (∑ r : Fin (k + 2),
                A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                  (∑ t : Fin (k + 1),
                    A d ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
                      (∫ y : Fin m → ℝ,
                        hermiteTensorEntry (embed A y)
                          (Fin.removeNth t
                            (Fin.removeNth r
                              (Fin.removeNth q (Fin.removeNth p I))))
                        ∂(_root_.gaussianPi m)))))) := by
  classical
  have hpoly_mem : ∀ (t : ℕ) (J : Fin t → Fin n),
      MemLp (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) 2
        (_root_.gaussianPi m) := by
    intro t J
    have hmem := memLp_mvEval (restrictPoly A (hermiteMv (multIdx J)))
    have hfun :
        (fun y : Fin m → ℝ => hermiteTensorEntry (embed A y) J) =
          mvEval (restrictPoly A (hermiteMv (multIdx J))) := by
      funext y
      rw [mvEval_restrictPoly]
      simpa [hermiteTensorEntry] using
        (congrFun (mvEval_hermiteMv (n := n) (multIdx J)) (embed A y)).symm
    rw [hfun]
    exact hmem
  have hpoint :
      (fun y : Fin m → ℝ =>
        mvEval (restrictPoly A (levelTruncMv (n := n) (k + 4) f)) y *
          hermiteTensorEntry y (targetFourIndex a b c d)) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial (k + 4) : ℝ)⁻¹ *
          ∑ I : Fin (k + 4) → Fin n, barycenter (k + 4) f I *
            (hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (targetFourIndex a b c d))) := by
    funext y
    rw [← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
    change mvEval (tensorPolyOfBarycenter (barycenter (k + 4) f))
        (embed A y) * hermiteTensorEntry y (targetFourIndex a b c d) = _
    rw [mvEval_tensorPolyOfBarycenter, mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial (k + 4) : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    ring
  rw [barycenter, hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp_rw [integral_hermiteTensorEntry_restrict_mul_four_pair_eq_integral_fourth_contraction]
  · intro I hI
    have hprod :
        Integrable
          (fun y : Fin m → ℝ =>
            hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (targetFourIndex a b c d))
          (_root_.gaussianPi m) := by
      have hprod0 :=
        (hpoly_mem (k + 4) I).integrable_mul
          (hermiteMulti_memLp_two_gaussianPi (n := m)
            (multIdx (targetFourIndex a b c d)))
      apply hprod0.congr
      filter_upwards [] with y
      simp [Pi.mul_apply, hermiteTensorEntry]
    simpa [hermiteTensorEntry, mul_assoc] using
      hprod.const_mul (barycenter (k + 4) f I)

set_option maxHeartbeats 5000000 in
/-- The target-level-four square of `(f^{=k+4})|_V` for an arbitrary matrix `A`, with the four
contraction slots and the residual Hermite integral kept inside the sum. -/
lemma norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 4
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (k + 4) f)))‖ ^ 2 =
      (Nat.factorial 4 : ℝ)⁻¹ *
        ∑ J : Fin 4 → Fin m,
          ((Nat.factorial (k + 4) : ℝ)⁻¹ *
            ∑ I : Fin (k + 4) → Fin n, barycenter (k + 4) f I *
              (∑ p : Fin (k + 4), A (J 0) (I p) *
                (∑ q : Fin (k + 3), A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin (k + 2),
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (∑ t : Fin (k + 1),
                        A (J 3)
                            ((Fin.removeNth r
                              (Fin.removeNth q (Fin.removeNth p I))) t) *
                          (∫ y : Fin m → ℝ,
                            hermiteTensorEntry (embed A y)
                              (Fin.removeNth t
                                (Fin.removeNth r
                                  (Fin.removeNth q (Fin.removeNth p I))))
                            ∂(_root_.gaussianPi m))))))) ^ 2 := by
  classical
  let p : MvPolynomial (Fin m) ℝ :=
    restrictPoly A (levelTruncMv (n := n) (k + 4) f)
  have hparse := hsNormSqBarycenter_eq_factorial_mul_levelProj
    (n := m) 4 (mvEval p) (memLp_mvEval p)
  change ‖levelProjL2 (n := m) 4
      ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 = _
  calc
    ‖levelProjL2 (n := m) 4
        ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 =
        (Nat.factorial 4 : ℝ)⁻¹ * hsNormSqBarycenter 4 (mvEval p) := by
      rw [hparse]
      field_simp
    _ = (Nat.factorial 4 : ℝ)⁻¹ *
        ∑ J : Fin 4 → Fin m, (barycenter 4 (mvEval p) J) ^ 2 := by
      rfl
    _ = _ := by
      apply congrArg (fun z : ℝ => (Nat.factorial 4 : ℝ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro J hJ
      have hJidx :
          targetFourIndex (J 0) (J 1) (J 2) (J 3) = J := by
        funext j
        fin_cases j <;> rfl
      have hcoeff := barycenter_four_restrictPoly_levelTruncMv_of_contraction
        (A := A) (f := f) (k := k)
        (a := J 0) (b := J 1) (c := J 2) (d := J 3)
      have hcoeff_sq := congrArg (fun z : ℝ => z ^ 2) hcoeff
      simpa [p, hJidx] using hcoeff_sq

set_option maxHeartbeats 5000000 in
lemma barycenter_four_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (a b c d : Fin m) :
    barycenter 4
        (mvEval (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 6) f)))
        (targetFourIndex a b c d) =
      (Nat.factorial (2 * s + 6) : ℝ)⁻¹ *
        ∑ I : Fin (2 * s + 6) → Fin n, barycenter (2 * s + 6) f I *
          (∑ p : Fin (2 * s + 6), A a (I p) *
            (∑ q : Fin (2 * s + 5), A b ((Fin.removeNth p I) q) *
              (∑ r : Fin (2 * s + 4),
                A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                  (∑ t : Fin (2 * s + 3),
                    A d ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
                      (normalEvenHermiteCoeff (s + 1) *
                        ∏ j : Fin (2 * s + 2), θ
                          ((Fin.removeNth t
                            (Fin.removeNth r
                              (Fin.removeNth q (Fin.removeNth p I)))) j)))))) := by
  have hnormal (J : Fin (2 * s + 2) → Fin n) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) J
          ∂(_root_.gaussianPi m) =
        normalEvenHermiteCoeff (s + 1) * ∏ j : Fin (2 * s + 2), θ (J j) := by
    simpa only [Nat.mul_succ] using
      (integral_hermiteTensorEntry_even_of_normal
        hmn A hA hθ hAθ (s + 1) J)
  have h := barycenter_four_restrictPoly_levelTruncMv_of_contraction
    (A := A) (f := f) (k := 2 * s + 2)
    (a := a) (b := b) (c := c) (d := d)
  simp_rw [hnormal] at h
  convert h using 1

set_option maxHeartbeats 5000000 in
/-- The target-level-four square of the restricted degree-`2*s+6` part, for a co-isometry `A`
normal to the unit vector `θ`: the residual Hermite integral is replaced by
`normalEvenHermiteCoeff (s+1)` times the residual `θ`-product. -/
lemma norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 4
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 6) f)))‖ ^ 2 =
      (Nat.factorial 4 : ℝ)⁻¹ *
        ∑ J : Fin 4 → Fin m,
          ((Nat.factorial (2 * s + 6) : ℝ)⁻¹ *
            ∑ I : Fin (2 * s + 6) → Fin n, barycenter (2 * s + 6) f I *
              (∑ p : Fin (2 * s + 6), A (J 0) (I p) *
                (∑ q : Fin (2 * s + 5), A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin (2 * s + 4),
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (∑ t : Fin (2 * s + 3),
                        A (J 3)
                            ((Fin.removeNth r
                              (Fin.removeNth q (Fin.removeNth p I))) t) *
                          (normalEvenHermiteCoeff (s + 1) *
                            ∏ j : Fin (2 * s + 2), θ
                              ((Fin.removeNth t
                                (Fin.removeNth r
                                  (Fin.removeNth q (Fin.removeNth p I)))) j))))))) ^ 2 := by
  have hnormal (J : Fin (2 * s + 2) → Fin n) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) J
          ∂(_root_.gaussianPi m) =
        normalEvenHermiteCoeff (s + 1) * ∏ j : Fin (2 * s + 2), θ (J j) := by
    simpa only [Nat.mul_succ] using
      (integral_hermiteTensorEntry_even_of_normal
        hmn A hA hθ hAθ (s + 1) J)
  have h := norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_of_contraction
    (A := A) (f := f) (k := 2 * s + 2)
  simp_rw [hnormal] at h
  convert h using 1

/-! ## The four-slot reindex

The reindex has source

```text
∑ I,p,q,r,t, b(I) · c · P(R(I,p,q,r,t)) · 1[path(I,p,q,r,t)=K]
```

with `I : Fin (2*s+6) → Fin n`, `p : Fin (2*s+6)`, `q : Fin (2*s+5)`,
`r : Fin (2*s+4)`, and `t : Fin (2*s+3)`.  Its target is the sum over `(p,q,r,t,R)` with `I`
equal to four successive insertions of `K` into `R`.  The indicator is eliminated by this
bijection; the normal coefficient and the residual pair product are unchanged.  The
canonical-path identities that follow combine the symmetry of the barycenter with the number of
insertion choices.
-/

/-- The four contracted indices of a source tuple: `I p`, then the entries at `q`, `r`, `t` of
`I` with the earlier contracted slots successively removed. -/
def evenFourPathIndex {n s : ℕ}
    (I : Fin (2 * s + 6) → Fin n) (p : Fin (2 * s + 6))
    (q : Fin (2 * s + 5)) (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3)) :
    Fin 4 → Fin n :=
  Fin.cases (I p) (fun j : Fin 3 =>
    Fin.cases ((Fin.removeNth p I) q) (fun j : Fin 2 =>
      Fin.cases ((Fin.removeNth q (Fin.removeNth p I)) r)
        (fun _ : Fin 1 =>
          (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) j) j)

/-- The residual tuple of length `2*s+2` left after removing slots `p`, `q`, `r`, `t`. -/
def evenFourResidualIndex {n s : ℕ}
    (I : Fin (2 * s + 6) → Fin n) (p : Fin (2 * s + 6))
    (q : Fin (2 * s + 5)) (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3)) :
    Fin (2 * s + 2) → Fin n :=
  Fin.removeNth t
    (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))

/-- The target-level-four coefficient tensor before projection: at the target path `K`, the sum
over source tuples `I` and contracted slots `p, q, r, t` whose contracted indices equal `K`, of
`b I` times the normal Hermite constant and the residual pair product built from `pm`. -/
def evenFourPathAggregate {n s : ℕ}
    (b : (Fin (2 * s + 6) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 4 → Fin n) : ℝ :=
  ∑ I : Fin (2 * s + 6) → Fin n, ∑ p : Fin (2 * s + 6),
    ∑ q : Fin (2 * s + 5), ∑ r : Fin (2 * s + 4),
      ∑ t : Fin (2 * s + 3),
        b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) pm
            (evenFourResidualIndex I p q r t) *
            (if evenFourPathIndex I p q r t = K then 1 else 0)

/-- The source tuple obtained by inserting `K 3, K 2, K 1, K 0` into `R` at slots `t, r, q, p`;
the inverse of the pair (`evenFourPathIndex`, `evenFourResidualIndex`). -/
def evenFourInsertedPath {n s : ℕ}
    (p : Fin (2 * s + 6)) (q : Fin (2 * s + 5))
    (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3))
    (K : Fin 4 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    Fin (2 * s + 6) → Fin n :=
  p.insertNth (K 0)
    (q.insertNth (K 1)
      (r.insertNth (K 2)
        (t.insertNth (K 3) R)))

lemma evenFourInsertedPath_path {n s : ℕ}
    (p : Fin (2 * s + 6)) (q : Fin (2 * s + 5))
    (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3))
    (K : Fin 4 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    evenFourPathIndex (evenFourInsertedPath p q r t K R) p q r t = K := by
  funext j
  fin_cases j <;>
    simp [evenFourPathIndex, evenFourInsertedPath] <;> rfl

lemma evenFourInsertedPath_residual {n s : ℕ}
    (p : Fin (2 * s + 6)) (q : Fin (2 * s + 5))
    (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3))
    (K : Fin 4 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    evenFourResidualIndex (evenFourInsertedPath p q r t K R) p q r t = R := by
  simp [evenFourResidualIndex, evenFourInsertedPath]

lemma evenFourPathAggregate_eq_inserted
    {n s : ℕ} (b : (Fin (2 * s + 6) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 4 → Fin n) :
    evenFourPathAggregate b pm K =
      ∑ p : Fin (2 * s + 6), ∑ q : Fin (2 * s + 5),
        ∑ r : Fin (2 * s + 4), ∑ t : Fin (2 * s + 3),
          ∑ R : Fin (2 * s + 2) → Fin n,
            b (evenFourInsertedPath p q r t K R) *
              (normalEvenHermiteCoeff (s + 1) *
                evenPairProductOfProjTwo (s := s + 1) pm R) := by
  classical
  unfold evenFourPathAggregate
  have hsum (p : Fin (2 * s + 6)) (q : Fin (2 * s + 5))
      (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3))
      (F : (Fin (2 * s + 6) → Fin n) → ℝ) :
      (∑ I : Fin (2 * s + 6) → Fin n,
        F I * (if evenFourPathIndex I p q r t = K then 1 else 0)) =
        ∑ R : Fin (2 * s + 2) → Fin n,
          F (evenFourInsertedPath p q r t K R) := by
    let tset : Finset (Fin (2 * s + 6) → Fin n) :=
      (Finset.univ : Finset (Fin (2 * s + 6) → Fin n)).filter
        (fun I => evenFourPathIndex I p q r t = K)
    have hfilter :
        (∑ I ∈ tset, F I) =
          ∑ I : Fin (2 * s + 6) → Fin n,
            F I * (if evenFourPathIndex I p q r t = K then 1 else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hI
      by_cases h : evenFourPathIndex I p q r t = K <;> simp [h]
    have hbij :
        (∑ R : Fin (2 * s + 2) → Fin n,
          F (evenFourInsertedPath p q r t K R)) = ∑ I ∈ tset, F I := by
      refine Finset.sum_bij
        (fun R _ => evenFourInsertedPath p q r t K R) ?_ ?_ ?_ ?_
      · intro R hR
        simp [tset, evenFourInsertedPath_path]
      · intro R₁ hR₁ R₂ hR₂ h
        have hres := congrArg
          (fun I => evenFourResidualIndex I p q r t) h
        simpa [evenFourInsertedPath_residual] using hres
      · intro I hI
        refine ⟨evenFourResidualIndex I p q r t, Finset.mem_univ _, ?_⟩
        have hpath := (Finset.mem_filter.1 hI).2
        apply (Fin.insertNth_eq_iff).2
        constructor
        · have h0 := congrFun hpath (0 : Fin 4)
          simpa [evenFourPathIndex, evenFourInsertedPath] using h0.symm
        · apply (Fin.insertNth_eq_iff).2
          constructor
          · have h1 := congrFun hpath (1 : Fin 4)
            have hpath1 :
                evenFourPathIndex I p q r t 1 =
                  (Fin.removeNth p I) q := by
              simp only [evenFourPathIndex]
              rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) by rfl,
                Fin.cases_succ]
              rfl
            rw [hpath1] at h1
            exact h1.symm
          · apply (Fin.insertNth_eq_iff).2
            constructor
            · have h2 := congrFun hpath (2 : Fin 4)
              have hpath2 :
                  evenFourPathIndex I p q r t 2 =
                    (Fin.removeNth q (Fin.removeNth p I)) r := by
                simp only [evenFourPathIndex]
                rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) by rfl,
                  Fin.cases_succ]
                rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by rfl,
                  Fin.cases_succ]
                rfl
              rw [hpath2] at h2
              exact h2.symm
            · apply (Fin.insertNth_eq_iff).2
              constructor
              · have h3 := congrFun hpath (3 : Fin 4)
                have hpath3 :
                    evenFourPathIndex I p q r t 3 =
                      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
                  simp only [evenFourPathIndex]
                  rw [show (3 : Fin 4) = Fin.succ (2 : Fin 3) by rfl,
                    Fin.cases_succ]
                  rw [show (2 : Fin 3) = Fin.succ (1 : Fin 2) by rfl,
                    Fin.cases_succ]
                  rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl,
                    Fin.cases_succ]
                rw [hpath3] at h3
                exact h3.symm
              · simp [evenFourResidualIndex]
      · intro R hR
        rfl
    rw [← hfilter, hbij]
  calc
    (∑ I : Fin (2 * s + 6) → Fin n, ∑ p : Fin (2 * s + 6),
        ∑ q : Fin (2 * s + 5), ∑ r : Fin (2 * s + 4),
          ∑ t : Fin (2 * s + 3),
            b I * normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm
                (evenFourResidualIndex I p q r t) *
                (if evenFourPathIndex I p q r t = K then 1 else 0)) =
      ∑ p : Fin (2 * s + 6), ∑ q : Fin (2 * s + 5),
        ∑ r : Fin (2 * s + 4), ∑ t : Fin (2 * s + 3),
          ∑ I : Fin (2 * s + 6) → Fin n,
            b I * normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm
                (evenFourResidualIndex I p q r t) *
                (if evenFourPathIndex I p q r t = K then 1 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 6), ∑ q : Fin (2 * s + 5),
        ∑ r : Fin (2 * s + 4), ∑ t : Fin (2 * s + 3),
          ∑ R : Fin (2 * s + 2) → Fin n,
            b (evenFourInsertedPath p q r t K R) *
              (normalEvenHermiteCoeff (s + 1) *
                evenPairProductOfProjTwo (s := s + 1) pm R) := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro t ht
        rw [hsum p q r t (fun I =>
          b I * normalEvenHermiteCoeff (s + 1) *
            evenPairProductOfProjTwo (s := s + 1) pm
              (evenFourResidualIndex I p q r t))]
        apply Finset.sum_congr rfl
        intro R hR
        rw [evenFourInsertedPath_residual]
        ring

/-- The embedding of the residual slots as the last `2*s+2` slots of `Fin (2*s+6)`. -/
def evenFourTailSlotGeneral {s : ℕ} : Fin (2 * s + 2) → Fin (2 * s + 6) :=
  fun j => Fin.cast (by omega) (Fin.natAdd 4 j)

/-- The slot permutation sending the contracted slots `p, q, r, t` to `0, 1, 2, 3` and the
residual slots to the tail; `evenFourInsertedPath` is `evenFourCanonicalPath` composed with it. -/
def evenFourTransportSlotGeneral {s : ℕ}
    (p : Fin (2 * s + 6)) (q : Fin (2 * s + 5))
    (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3)) :
    Fin (2 * s + 6) → Fin (2 * s + 6) :=
  @Fin.insertNth (2 * s + 5)
      (fun _ : Fin (2 * s + 6) => Fin (2 * s + 6)) p
      (0 : Fin (2 * s + 6))
    (@Fin.insertNth (2 * s + 4)
      (fun _ : Fin (2 * s + 5) => Fin (2 * s + 6)) q
      (1 : Fin (2 * s + 6))
      (@Fin.insertNth (2 * s + 3)
        (fun _ : Fin (2 * s + 4) => Fin (2 * s + 6)) r
        (2 : Fin (2 * s + 6))
        (@Fin.insertNth (2 * s + 2)
          (fun _ : Fin (2 * s + 3) => Fin (2 * s + 6)) t
          (3 : Fin (2 * s + 6))
          (evenFourTailSlotGeneral (s := s)))))

/-- The canonical inserted path: the four target indices `K 0, …, K 3` in front, followed by
`R`. -/
def evenFourCanonicalPath {n s : ℕ} (K : Fin 4 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) : Fin (2 * s + 6) → Fin n :=
  (0 : Fin (2 * s + 6)).insertNth (K 0)
    ((0 : Fin (2 * s + 5)).insertNth (K 1)
      ((0 : Fin (2 * s + 4)).insertNth (K 2)
        ((0 : Fin (2 * s + 3)).insertNth (K 3) R)))

lemma evenFourTransportSlotGeneral_injective {s : ℕ}
    (p : Fin (2 * s + 6)) (q : Fin (2 * s + 5))
    (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3)) :
    Function.Injective (evenFourTransportSlotGeneral p q r t) := by
  have htail : Function.Injective (evenFourTailSlotGeneral (s := s)) := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa [evenFourTailSlotGeneral] using hv
  have htail_ne_three (j : Fin (2 * s + 2)) :
      evenFourTailSlotGeneral (s := s) j ≠ (3 : Fin (2 * s + 6)) := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [evenFourTailSlotGeneral, Fin.natAdd] at hv
    have hmod : 3 % (2 * s + 6) = 3 := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hv
    omega
  have htail_ne_two (j : Fin (2 * s + 2)) :
      evenFourTailSlotGeneral (s := s) j ≠ (2 : Fin (2 * s + 6)) := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [evenFourTailSlotGeneral, Fin.natAdd] at hv
    have hmod : 2 % (2 * s + 6) = 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hv
    omega
  have htail_ne_one (j : Fin (2 * s + 2)) :
      evenFourTailSlotGeneral (s := s) j ≠ (1 : Fin (2 * s + 6)) := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [evenFourTailSlotGeneral, Fin.natAdd] at hv
    omega
  have htail_ne_zero (j : Fin (2 * s + 2)) :
      evenFourTailSlotGeneral (s := s) j ≠ (0 : Fin (2 * s + 6)) := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [evenFourTailSlotGeneral, Fin.natAdd] at hv
  let S3 : Fin (2 * s + 3) → Fin (2 * s + 6) :=
    @Fin.insertNth (2 * s + 2)
      (fun _ : Fin (2 * s + 3) => Fin (2 * s + 6)) t
      (3 : Fin (2 * s + 6)) (evenFourTailSlotGeneral (s := s))
  have hS3 : Function.Injective S3 := by
    exact insertNth_injective_of_injective t 3
      (evenFourTailSlotGeneral (s := s)) htail htail_ne_three
  have hS3_ne_two (j : Fin (2 * s + 3)) : S3 j ≠ (2 : Fin (2 * s + 6)) := by
    simpa only using
      (@insertNth_ne_of_ne_of_ne (2 * s + 2) (2 * s + 6) t
        (3 : Fin (2 * s + 6)) (2 : Fin (2 * s + 6))
        (evenFourTailSlotGeneral (s := s))
        (by
          intro h
          have hv := congrArg Fin.val h
          change 3 % (2 * s + 6) = 2 % (2 * s + 6) at hv
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          omega)
        htail_ne_two j)
  have hS3_ne_one (j : Fin (2 * s + 3)) : S3 j ≠ (1 : Fin (2 * s + 6)) := by
    simpa only using
      (@insertNth_ne_of_ne_of_ne (2 * s + 2) (2 * s + 6) t
        (3 : Fin (2 * s + 6)) (1 : Fin (2 * s + 6))
        (evenFourTailSlotGeneral (s := s))
        (by
          intro h
          have hv := congrArg Fin.val h
          change 3 % (2 * s + 6) = 1 % (2 * s + 6) at hv
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          omega)
        htail_ne_one j)
  have hS3_ne_zero (j : Fin (2 * s + 3)) : S3 j ≠ (0 : Fin (2 * s + 6)) := by
    simpa only using
      (@insertNth_ne_of_ne_of_ne (2 * s + 2) (2 * s + 6) t
        (3 : Fin (2 * s + 6)) (0 : Fin (2 * s + 6))
        (evenFourTailSlotGeneral (s := s))
        (by
          intro h
          have hv := congrArg Fin.val h
          change 3 % (2 * s + 6) = 0 % (2 * s + 6) at hv
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          omega)
        htail_ne_zero j)
  let S2 : Fin (2 * s + 4) → Fin (2 * s + 6) :=
    @Fin.insertNth (2 * s + 3)
      (fun _ : Fin (2 * s + 4) => Fin (2 * s + 6)) r
      (2 : Fin (2 * s + 6)) S3
  have hS2 : Function.Injective S2 := by
    exact insertNth_injective_of_injective r 2 S3 hS3 hS3_ne_two
  have hS2_ne_one (j : Fin (2 * s + 4)) : S2 j ≠ (1 : Fin (2 * s + 6)) := by
    simpa only using
      (@insertNth_ne_of_ne_of_ne (2 * s + 3) (2 * s + 6) r
        (2 : Fin (2 * s + 6)) (1 : Fin (2 * s + 6)) S3
        (by
          intro h
          have hv := congrArg Fin.val h
          change 2 % (2 * s + 6) = 1 % (2 * s + 6) at hv
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          omega)
        hS3_ne_one j)
  have hS2_ne_zero (j : Fin (2 * s + 4)) : S2 j ≠ (0 : Fin (2 * s + 6)) := by
    simpa only using
      (@insertNth_ne_of_ne_of_ne (2 * s + 3) (2 * s + 6) r
        (2 : Fin (2 * s + 6)) (0 : Fin (2 * s + 6)) S3
        (by
          intro h
          have hv := congrArg Fin.val h
          change 2 % (2 * s + 6) = 0 % (2 * s + 6) at hv
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          omega)
        hS3_ne_zero j)
  let S1 : Fin (2 * s + 5) → Fin (2 * s + 6) :=
    @Fin.insertNth (2 * s + 4)
      (fun _ : Fin (2 * s + 5) => Fin (2 * s + 6)) q
      (1 : Fin (2 * s + 6)) S2
  have hS1 : Function.Injective S1 := by
    exact insertNth_injective_of_injective q 1 S2 hS2 hS2_ne_one
  have hS1_ne_zero (j : Fin (2 * s + 5)) : S1 j ≠ (0 : Fin (2 * s + 6)) := by
    simpa only using
      (@insertNth_ne_of_ne_of_ne (2 * s + 4) (2 * s + 6) q
        (1 : Fin (2 * s + 6)) (0 : Fin (2 * s + 6)) S2
        (by
          intro h
          have hv := congrArg Fin.val h
          change 1 % (2 * s + 6) = 0 % (2 * s + 6) at hv
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          omega)
        hS2_ne_zero j)
  exact insertNth_injective_of_injective p 0 S1 hS1 hS1_ne_zero

lemma evenFourInsertedPath_eq_canonical_comp {n s : ℕ}
    (p : Fin (2 * s + 6)) (q : Fin (2 * s + 5))
    (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3))
    (K : Fin 4 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    evenFourInsertedPath p q r t K R =
      evenFourCanonicalPath K R ∘ evenFourTransportSlotGeneral p q r t := by
  let S : Fin (2 * s + 6) → Fin n := evenFourCanonicalPath K R
  have h0 : S 0 = K 0 := by simp [S, evenFourCanonicalPath]
  have h1 : S 1 = K 1 := by simp [S, evenFourCanonicalPath]
  have h2 : S 2 = K 2 := by
    simp [S, evenFourCanonicalPath]
    rfl
  have h3 : S 3 = K 3 := by
    simp [S, evenFourCanonicalPath]
    rfl
  have htail_index (j : Fin (2 * s + 2)) :
      evenFourTailSlotGeneral (s := s) j =
        Fin.succ (Fin.succ (Fin.succ (Fin.succ j))) := by
    apply Fin.ext
    simp [evenFourTailSlotGeneral, Fin.natAdd]
    omega
  have htail : S ∘ evenFourTailSlotGeneral (s := s) = R := by
    funext j
    simp only [Function.comp_apply]
    rw [htail_index]
    simp [S, evenFourCanonicalPath]
  have hcomp1 := evenTwo_comp_insertNth S p 0
    (q.insertNth 1 (r.insertNth 2
      (t.insertNth 3 (evenFourTailSlotGeneral (s := s)))))
  have hcomp2 := evenTwo_comp_insertNth S q 1
    (r.insertNth 2 (t.insertNth 3 (evenFourTailSlotGeneral (s := s))))
  have hcomp3 := evenTwo_comp_insertNth S r 2
    (t.insertNth 3 (evenFourTailSlotGeneral (s := s)))
  have hcomp4 := evenTwo_comp_insertNth S t 3
    (evenFourTailSlotGeneral (s := s))
  calc
    evenFourInsertedPath p q r t K R =
        p.insertNth (S 0)
          (q.insertNth (S 1)
            (r.insertNth (S 2)
              (t.insertNth (S 3)
                (S ∘ evenFourTailSlotGeneral (s := s))))) := by
          simp [evenFourInsertedPath, h0, h1, h2, h3, htail]
    _ = S ∘ p.insertNth 0
        (q.insertNth 1 (r.insertNth 2
          (t.insertNth 3 (evenFourTailSlotGeneral (s := s))))) := by
          rw [hcomp1, hcomp2, hcomp3, hcomp4]
    _ = evenFourCanonicalPath K R ∘
        evenFourTransportSlotGeneral p q r t := by rfl

lemma barycenter_evenFourInsertedPath_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ)
    (p : Fin (2 * s + 6)) (q : Fin (2 * s + 5))
    (r : Fin (2 * s + 4)) (t : Fin (2 * s + 3))
    (K : Fin 4 → Fin n) (R : Fin (2 * s + 2) → Fin n) :
    barycenter (2 * s + 6) f (evenFourInsertedPath p q r t K R) =
      barycenter (2 * s + 6) f (evenFourCanonicalPath K R) := by
  rw [evenFourInsertedPath_eq_canonical_comp]
  simpa [evenFourTransportSlotGeneral,
    evenFourTransportSlotGeneral_injective] using
    (barycenter_comp_perm
      (Equiv.ofBijective (evenFourTransportSlotGeneral p q r t)
        (Finite.injective_iff_bijective.1
          (evenFourTransportSlotGeneral_injective p q r t)))
      f (evenFourCanonicalPath K R))

lemma evenFourPathAggregate_barycenter_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ) (pm : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin 4 → Fin n) :
    evenFourPathAggregate (barycenter (2 * s + 6) f) pm K =
      ((2 * s + 6) * (2 * s + 5) * (2 * s + 4) * (2 * s + 3) : ℝ) *
        ∑ R : Fin (2 * s + 2) → Fin n,
          barycenter (2 * s + 6) f (evenFourCanonicalPath K R) *
            (normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm R) := by
  rw [evenFourPathAggregate_eq_inserted]
  simp_rw [barycenter_evenFourInsertedPath_eq_canonical]
  let F : (Fin (2 * s + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * s + 6) f (evenFourCanonicalPath K R) *
      (normalEvenHermiteCoeff (s + 1) *
        evenPairProductOfProjTwo (s := s + 1) pm R)
  change (∑ p : Fin (2 * s + 6), ∑ q : Fin (2 * s + 5),
      ∑ r : Fin (2 * s + 4), ∑ t : Fin (2 * s + 3),
        ∑ R : Fin (2 * s + 2) → Fin n, F R) =
    ((2 * s + 6) * (2 * s + 5) * (2 * s + 4) * (2 * s + 3) : ℝ) *
      ∑ R, F R
  calc
    (∑ p : Fin (2 * s + 6), ∑ q : Fin (2 * s + 5),
        ∑ r : Fin (2 * s + 4), ∑ t : Fin (2 * s + 3),
          ∑ R : Fin (2 * s + 2) → Fin n, F R) =
      ∑ p : Fin (2 * s + 6), ∑ q : Fin (2 * s + 5),
        ∑ r : Fin (2 * s + 4), ∑ R : Fin (2 * s + 2) → Fin n,
          ∑ t : Fin (2 * s + 3), F R := by
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro q hq
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 6), ∑ q : Fin (2 * s + 5),
        ∑ R : Fin (2 * s + 2) → Fin n, ∑ r : Fin (2 * s + 4),
          ∑ t : Fin (2 * s + 3), F R := by
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro q hq
            rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 6), ∑ R : Fin (2 * s + 2) → Fin n,
        ∑ q : Fin (2 * s + 5), ∑ r : Fin (2 * s + 4),
          ∑ t : Fin (2 * s + 3), F R := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.sum_comm]
    _ = ∑ R : Fin (2 * s + 2) → Fin n, ∑ p : Fin (2 * s + 6),
        ∑ q : Fin (2 * s + 5), ∑ r : Fin (2 * s + 4),
          ∑ t : Fin (2 * s + 3), F R := by
            rw [Finset.sum_comm]
    _ = ((2 * s + 6) * (2 * s + 5) * (2 * s + 4) * (2 * s + 3) : ℝ) *
        ∑ R, F R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          push_cast
          ring

/-- The normal-specialized level-four coefficient sum is the contraction of
`evenFourPathAggregate b (Aᵀ A)` against the rows of `A` (`applyRectTensor`). -/
lemma evenFourPathAggregate_applyRectTensor
    {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : (Fin (2 * s + 6) → Fin n) → ℝ)
    (J : Fin 4 → Fin m) :
    ∑ I : Fin (2 * s + 6) → Fin n, b I *
        (∑ p : Fin (2 * s + 6), A (J 0) (I p) *
          (∑ q : Fin (2 * s + 5), A (J 1) ((Fin.removeNth p I) q) *
            (∑ r : Fin (2 * s + 4), A (J 2)
              ((Fin.removeNth q (Fin.removeNth p I)) r) *
              (∑ t : Fin (2 * s + 3), A (J 3)
                ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t) *
                (normalEvenHermiteCoeff (s + 1) *
                  evenPairProductOfProjTwo (s := s + 1)
                    (A.transpose * A) (evenFourResidualIndex I p q r t)))))) =
      applyRectTensor A (evenFourPathAggregate b (A.transpose * A)) J := by
  classical
  unfold applyRectTensor evenFourPathAggregate
  simp only [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let G : (Fin 4 → Fin n) → (Fin (2 * s + 6) → Fin n) →
      Fin (2 * s + 6) → Fin (2 * s + 5) → Fin (2 * s + 4) →
        Fin (2 * s + 3) → ℝ := fun K I p q r t =>
    (b I * normalEvenHermiteCoeff (s + 1) *
      evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
        (evenFourResidualIndex I p q r t) *
      (if evenFourPathIndex I p q r t = K then 1 else 0)) *
        ∏ j : Fin 4, A (J j) (K j)
  change _ = ∑ K : Fin 4 → Fin n, ∑ I, ∑ p, ∑ q, ∑ r, ∑ t,
    G K I p q r t
  have hswap :
      (∑ K : Fin 4 → Fin n, ∑ I : Fin (2 * s + 6) → Fin n,
        ∑ p : Fin (2 * s + 6), ∑ q : Fin (2 * s + 5),
          ∑ r : Fin (2 * s + 4), ∑ t : Fin (2 * s + 3), G K I p q r t) =
        ∑ I : Fin (2 * s + 6) → Fin n, ∑ p : Fin (2 * s + 6),
          ∑ q : Fin (2 * s + 5), ∑ r : Fin (2 * s + 4),
            ∑ t : Fin (2 * s + 3), ∑ K : Fin 4 → Fin n, G K I p q r t := by
    calc
      _ = ∑ I : Fin (2 * s + 6) → Fin n, ∑ K : Fin 4 → Fin n,
          ∑ p : Fin (2 * s + 6), ∑ q : Fin (2 * s + 5),
            ∑ r : Fin (2 * s + 4), ∑ t : Fin (2 * s + 3), G K I p q r t := by
              rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 6) → Fin n, ∑ p : Fin (2 * s + 6),
          ∑ K : Fin 4 → Fin n, ∑ q : Fin (2 * s + 5),
            ∑ r : Fin (2 * s + 4), ∑ t : Fin (2 * s + 3), G K I p q r t := by
              apply Finset.sum_congr rfl
              intro I hI
              rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 6) → Fin n, ∑ p : Fin (2 * s + 6),
          ∑ q : Fin (2 * s + 5), ∑ K : Fin 4 → Fin n,
            ∑ r : Fin (2 * s + 4), ∑ t : Fin (2 * s + 3), G K I p q r t := by
              apply Finset.sum_congr rfl
              intro I hI
              apply Finset.sum_congr rfl
              intro p hp
              rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 6) → Fin n, ∑ p : Fin (2 * s + 6),
          ∑ q : Fin (2 * s + 5), ∑ r : Fin (2 * s + 4),
            ∑ K : Fin 4 → Fin n, ∑ t : Fin (2 * s + 3), G K I p q r t := by
              apply Finset.sum_congr rfl
              intro I hI
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro q hq
              rw [Finset.sum_comm]
      _ = ∑ I : Fin (2 * s + 6) → Fin n, ∑ p : Fin (2 * s + 6),
          ∑ q : Fin (2 * s + 5), ∑ r : Fin (2 * s + 4),
            ∑ t : Fin (2 * s + 3), ∑ K : Fin 4 → Fin n, G K I p q r t := by
              apply Finset.sum_congr rfl
              intro I hI
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro q hq
              apply Finset.sum_congr rfl
              intro r hr
              rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  have hpath :
      ∑ K : Fin 4 → Fin n, G K I p q r t =
        (b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
            (evenFourResidualIndex I p q r t)) *
          ∏ j : Fin 4, A (J j) (evenFourPathIndex I p q r t j) := by
    dsimp [G]
    calc
      _ = ∑ K : Fin 4 → Fin n,
          ((b I * normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) (A.transpose * A)
                (evenFourResidualIndex I p q r t)) *
            (if evenFourPathIndex I p q r t = K then 1 else 0)) *
              ∏ j : Fin 4, A (J j) (K j) := by rfl
      _ = _ := by
        rw [Finset.sum_eq_single (evenFourPathIndex I p q r t)]
        · simp
        · intro K hK hne
          have hne' : evenFourPathIndex I p q r t ≠ K := by
            intro h
            exact hne h.symm
          simp [hne']
        · simp
  rw [hpath]
  have hpath0 : evenFourPathIndex I p q r t 0 = I p := by
    simp [evenFourPathIndex]
  have hpath1 : evenFourPathIndex I p q r t 1 =
      (Fin.removeNth p I) q := by
    simp only [evenFourPathIndex]
    rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) by rfl, Fin.cases_succ]
    rfl
  have hpath2 : evenFourPathIndex I p q r t 2 =
      (Fin.removeNth q (Fin.removeNth p I)) r := by
    simp only [evenFourPathIndex]
    rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by rfl, Fin.cases_succ]
    rfl
  have hpath3 : evenFourPathIndex I p q r t 3 =
      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
    simp only [evenFourPathIndex]
    rw [show (3 : Fin 4) = Fin.succ (2 : Fin 3) by rfl, Fin.cases_succ]
    rw [show (2 : Fin 3) = Fin.succ (1 : Fin 2) by rfl, Fin.cases_succ]
    rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl, Fin.cases_succ]
  simp only [Fin.prod_univ_succ]
  rw [hpath0]
  have hpath1' : evenFourPathIndex I p q r t (Fin.succ (0 : Fin 3)) =
      (Fin.removeNth p I) q := by
    change evenFourPathIndex I p q r t (1 : Fin 4) = _
    exact hpath1
  rw [hpath1']
  have hpath2' :
      evenFourPathIndex I p q r t (Fin.succ (Fin.succ (0 : Fin 2))) =
        (Fin.removeNth q (Fin.removeNth p I)) r := by
    change evenFourPathIndex I p q r t (2 : Fin 4) = _
    exact hpath2
  rw [hpath2']
  have hpath3' :
      evenFourPathIndex I p q r t
          (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) =
        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
    change evenFourPathIndex I p q r t (3 : Fin 4) = _
    exact hpath3
  rw [hpath3']
  simp only [Fin.prod_univ_zero]
  have hJ1 : J (Fin.succ (0 : Fin 3)) = J (1 : Fin 4) := by rfl
  have hJ2 :
      J (Fin.succ (Fin.succ (0 : Fin 2))) = J (2 : Fin 4) := by rfl
  have hJ3 :
      J (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) = J (3 : Fin 4) := by rfl
  rw [hJ1, hJ2, hJ3]
  ring


end
end UniqueGames.EldanMoshkovitz
