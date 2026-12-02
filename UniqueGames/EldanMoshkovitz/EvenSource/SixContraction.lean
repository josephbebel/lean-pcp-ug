import UniqueGames.EldanMoshkovitz.OddSource.Five
import UniqueGames.EldanMoshkovitz.EvenSource.CarrierReindex

/-!
# Target level six, source degree `2*s+8`: the contraction

Part of the lower-leakage estimate in §6 of Eldan–Moshkovitz (ECCC TR20-093), at source degree
`2*s+8` and target level six.  The starting point is the coefficient integral

```text
∫ F(y) · H₆(a,b,c,d,e,g)(y) dγᵐ,
```

with `F(y) = H_{2*s+8}(Aᵀy)[I]`.  The target-six Hermite recurrence, product Gaussian integration
by parts, and the target-five contraction give six successive contractions of the source tuple
against rows of `A` and a residual Hermite integral
(`integral_hermiteTensorEntry_restrict_mul_six_pair_eq_integral_sixth_contraction`).  For a
co-isometry normal to a unit vector `θ` the residual integral is a normal Hermite constant times a
`θ`-product, which gives the target-level-six square
`norm_sq_levelProjL2_six_restrictPoly_levelTruncMv_even_of_normal`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The target index sextuple `(a, b, c, d, e, g)` as a tuple `Fin 6 → Fin m`. -/
def targetSixIndex {m : ℕ} (a b c d e g : Fin m) : Fin 6 → Fin m :=
  Fin.cases a (fun j : Fin 5 =>
    Fin.cases b (fun j : Fin 4 =>
      Fin.cases c (fun j : Fin 3 =>
        Fin.cases d (fun j : Fin 2 =>
          Fin.cases e (fun _ : Fin 1 => g) j) j) j) j)

set_option maxHeartbeats 5000000 in
lemma hermiteTensorEntry_six_eq_targetFive_mul_coord_sub
    {m : ℕ} (y : Fin m → ℝ) (a b c d e g : Fin m) :
    hermiteTensorEntry y (targetSixIndex a b c d e g) =
      y a * hermiteTensorEntry y (targetFiveIndex b c d e g) -
        (if a = b then 1 else 0) * hermiteTensorEntry y (targetFourIndex c d e g) -
        (if a = c then 1 else 0) * hermiteTensorEntry y (targetFourIndex b d e g) -
        (if a = d then 1 else 0) * hermiteTensorEntry y (targetFourIndex b c e g) -
        (if a = e then 1 else 0) * hermiteTensorEntry y (targetFourIndex b c d g) -
        (if a = g then 1 else 0) * hermiteTensorEntry y (targetFourIndex b c d e) := by
  let z : Fin 6 → Fin m → ℝ := fun j i => if i = targetSixIndex a b c d e g j then 1 else 0
  have hz : hermiteTensorForm y z =
      hermiteTensorEntry y (targetSixIndex a b c d e g) := by
    exact hermiteTensorForm_basis y (targetSixIndex a b c d e g)
  have hrec := hermiteTensorForm_succ_succ (k := 4) y z
  calc
    hermiteTensorEntry y (targetSixIndex a b c d e g) = hermiteTensorForm y z := hz.symm
    _ = (y ⬝ᵥ z 0) * hermiteTensorForm y (Fin.tail z)
        - ∑ j : Fin 5, (z 0 ⬝ᵥ z j.succ) *
            hermiteTensorForm y (Fin.removeNth j (Fin.tail z)) := hrec
    _ = _ := by
      have htail : Fin.tail z =
          (fun j : Fin 5 => fun i : Fin m =>
            if i = (Fin.tail (targetSixIndex a b c d e g)) j then 1 else 0) := by
        funext j i
        rfl
      have hremove (j : Fin 5) : Fin.removeNth j (Fin.tail z) =
          (fun l : Fin 4 => fun i : Fin m =>
            if i = (Fin.removeNth j (Fin.tail (targetSixIndex a b c d e g))) l
            then 1 else 0) := by
        funext l i
        rfl
      have htailI : Fin.tail (targetSixIndex a b c d e g) =
          targetFiveIndex b c d e g := by
        funext j
        fin_cases j <;> rfl
      have hremove0 : Fin.removeNth (0 : Fin 5)
          (Fin.tail (targetSixIndex a b c d e g)) =
          targetFourIndex c d e g := by
        funext j
        fin_cases j <;> rfl
      have hremove1 : Fin.removeNth (1 : Fin 5)
          (Fin.tail (targetSixIndex a b c d e g)) =
          targetFourIndex b d e g := by
        funext j
        fin_cases j <;> rfl
      have hremove2 : Fin.removeNth (2 : Fin 5)
          (Fin.tail (targetSixIndex a b c d e g)) =
          targetFourIndex b c e g := by
        funext j
        fin_cases j <;> rfl
      have hremove3 : Fin.removeNth (3 : Fin 5)
          (Fin.tail (targetSixIndex a b c d e g)) =
          targetFourIndex b c d g := by
        funext j
        fin_cases j <;> rfl
      have hremove4 : Fin.removeNth (4 : Fin 5)
          (Fin.tail (targetSixIndex a b c d e g)) =
          targetFourIndex b c d e := by
        funext j
        fin_cases j <;> rfl
      have hI0 : targetSixIndex a b c d e g 0 = a := by rfl
      have hI1 : targetSixIndex a b c d e g 1 = b := by rfl
      have hI2 : targetSixIndex a b c d e g 2 = c := by rfl
      have hI3 : targetSixIndex a b c d e g 3 = d := by rfl
      have hI4 : targetSixIndex a b c d e g 4 = e := by rfl
      have hI5 : targetSixIndex a b c d e g 5 = g := by rfl
      have hs0 : Fin.succ (0 : Fin 5) = (1 : Fin 6) := by rfl
      have hs1 : Fin.succ (1 : Fin 5) = (2 : Fin 6) := by rfl
      have hs2 : Fin.succ (2 : Fin 5) = (3 : Fin 6) := by rfl
      have hs3 : Fin.succ (3 : Fin 5) = (4 : Fin 6) := by rfl
      have hs4 : Fin.succ (4 : Fin 5) = (5 : Fin 6) := by rfl
      simp_rw [hremove]
      rw [htail, hermiteTensorForm_basis]
      simp_rw [hermiteTensorForm_basis]
      simp only [Fin.sum_univ_five]
      rw [hremove0, hremove1, hremove2, hremove3, hremove4, htailI]
      simp only [z]
      rw [hs0, hs1, hs2, hs3, hs4]
      rw [hI0, hI1, hI2, hI3, hI4, hI5]
      simp [dotProduct, eq_comm]
      ring_nf

set_option maxHeartbeats 5000000 in
lemma gradient_targetFiveIndex
    {m : ℕ} (y : Fin m → ℝ) (a b c d e g : Fin m) :
    gradient' (fun z : Fin m → ℝ =>
      hermiteTensorEntry z (targetFiveIndex b c d e g)) y a =
      (if a = b then 1 else 0) * hermiteTensorEntry y (targetFourIndex c d e g) +
      (if a = c then 1 else 0) * hermiteTensorEntry y (targetFourIndex b d e g) +
      (if a = d then 1 else 0) * hermiteTensorEntry y (targetFourIndex b c e g) +
      (if a = e then 1 else 0) * hermiteTensorEntry y (targetFourIndex b c d g) +
      (if a = g then 1 else 0) * hermiteTensorEntry y (targetFourIndex b c d e) := by
  have h := gradient_hermiteTensorEntry_restrict
    (A := (1 : Matrix (Fin m) (Fin m) ℝ))
    (I := targetFiveIndex b c d e g) a y
  have hIdfun : (fun z : Fin m → ℝ => embed (1 : Matrix (Fin m) (Fin m) ℝ) z) =
      (fun z => z) := by
    funext z
    funext i
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.one_apply]
  have hfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetFiveIndex b c d e g)) =
      (fun z => hermiteTensorEntry z (targetFiveIndex b c d e g)) := by
    funext z
    exact congrArg (fun v => hermiteTensorEntry v (targetFiveIndex b c d e g))
      (congrFun hIdfun z)
  rw [hfun] at h
  have hId : embed (1 : Matrix (Fin m) (Fin m) ℝ) y = y := congrFun hIdfun y
  rw [hId] at h
  rw [Fin.sum_univ_five] at h
  have htail : Fin.tail (targetFiveIndex b c d e g) =
      targetFourIndex c d e g := by
    funext j
    fin_cases j <;> rfl
  have hremove0 : Fin.removeNth (0 : Fin 5)
      (targetFiveIndex b c d e g) = targetFourIndex c d e g := by
    funext j
    fin_cases j <;> rfl
  have hremove1 : Fin.removeNth (1 : Fin 5)
      (targetFiveIndex b c d e g) = targetFourIndex b d e g := by
    funext j
    fin_cases j <;> rfl
  have hremove2 : Fin.removeNth (2 : Fin 5)
      (targetFiveIndex b c d e g) = targetFourIndex b c e g := by
    funext j
    fin_cases j <;> rfl
  have hremove3 : Fin.removeNth (3 : Fin 5)
      (targetFiveIndex b c d e g) = targetFourIndex b c d g := by
    funext j
    fin_cases j <;> rfl
  have hremove4 : Fin.removeNth (4 : Fin 5)
      (targetFiveIndex b c d e g) = targetFourIndex b c d e := by
    funext j
    fin_cases j <;> rfl
  have hF0 : targetFiveIndex b c d e g 0 = b := by rfl
  have hF1 : targetFiveIndex b c d e g 1 = c := by rfl
  have hF2 : targetFiveIndex b c d e g 2 = d := by rfl
  have hF3 : targetFiveIndex b c d e g 3 = e := by rfl
  have hF4 : targetFiveIndex b c d e g 4 = g := by rfl
  rw [hremove0, hremove1, hremove2, hremove3, hremove4] at h
  rw [hF0, hF1, hF2, hF3, hF4] at h
  simpa [targetFiveIndex, targetFourIndex, Matrix.one_apply, eq_comm] using h

set_option maxHeartbeats 10000000 in
lemma integral_restrict_mul_coord_mul_targetFive_gaussianIBP
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 6) → Fin n) (a b c d e g : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          (y a * hermiteTensorEntry y (targetFiveIndex b c d e g))
          ∂(_root_.gaussianPi m) =
      (∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y a *
            hermiteTensorEntry y (targetFiveIndex b c d e g)
          ∂(_root_.gaussianPi m)) +
        ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) I *
            gradient' (fun z : Fin m → ℝ =>
              hermiteTensorEntry z (targetFiveIndex b c d e g)) y a
          ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry (embed A z) I
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFiveIndex b c d e g)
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
  have hGfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetFiveIndex b c d e g)) = G := by
    funext z
    exact congrArg (fun v => hermiteTensorEntry v (targetFiveIndex b c d e g))
      (congrFun hIdfun z)
  have hG_cont : ContDiff ℝ 2 G := by
    have h := contDiff_hermiteTensorEntry_restrict
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetFiveIndex b c d e g)
    rw [hGfun] at h
    exact h
  obtain ⟨CG, pGN, hCG, hGbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetFiveIndex b c d e g)
  let pG : ℝ := pGN
  have hpG : 0 ≤ pG := by
    dsimp [pG]
    positivity
  have hG_bound : ∀ z : Fin m → ℝ,
      ‖G z‖ ≤ CG * (1 + ‖z‖ ^ (pG : ℝ)) := by
    intro z
    have h := hGbound z
    have hpoint := congrFun hGfun z
    rw [hpoint] at h
    simpa [pG, Real.rpow_natCast] using h
  obtain ⟨CGd, pGdN, hCGd, hGderivbound⟩ :=
    hermiteTensorEntry_restrict_fderiv_polynomial_growth
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetFiveIndex b c d e g)
  let pGd : ℝ := pGdN
  have hpGd : 0 ≤ pGd := by
    dsimp [pGd]
    positivity
  have hG_deriv_bound : ∀ z : Fin m → ℝ,
      ‖fderiv ℝ G z‖ ≤ CGd * (1 + ‖z‖ ^ (pGd : ℝ)) := by
    intro z
    have h := hGderivbound z
    rw [hGfun] at h
    simpa [G, pGd, Real.rpow_natCast] using h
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
  have hgradF_G_bound : ∀ z : Fin m → ℝ,
      ‖gradient' F z a * G z‖ ≤ Cfg a * (1 + ‖z‖ ^ pfg a) := by
    intro z
    simpa [mul_comm] using hgradFprod a z
  have hF_gradG_bound : ∀ z : Fin m → ℝ,
      ‖F z * gradient' G z a‖ ≤ Cgf a * (1 + ‖z‖ ^ pgf a) := by
    intro z
    exact hFgradGprod a z
  have integrable_of_bound {g : (Fin m → ℝ) → ℝ}
      (hg : Continuous g) {K r : ℝ} (hK : 0 < K) (hr : 0 ≤ r)
      (hbound : ∀ z : Fin m → ℝ, ‖g z‖ ≤ K * (1 + ‖z‖ ^ r)) :
      Integrable g (_root_.gaussianPi m) := by
    exact Integrable.mono'
      (polynomial_times_gaussian_integrable K r hr)
      hg.aestronglyMeasurable (ae_of_all _ hbound)
  have hgradF_G_int : Integrable (fun z => gradient' F z a * G z)
      (_root_.gaussianPi m) :=
    integrable_of_bound ((continuous_gradient' F hF_cont a).mul hG_cont.continuous)
      (hCfg a) (hpfg a) hgradF_G_bound
  have hF_gradG_int : Integrable (fun z => F z * gradient' G z a)
      (_root_.gaussianPi m) :=
    integrable_of_bound
      (hF_cont.continuous.mul (continuous_gradient' G hG_cont a))
      (hCgf a) (hpgf a) hF_gradG_bound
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
      _ = _ := by rw [integral_add hgradF_G_int hF_gradG_int]
  change (∫ y : Fin m → ℝ, F y * (y a * G y)
      ∂(_root_.gaussianPi m)) =
    (∫ y : Fin m → ℝ, gradient' F y a * G y
        ∂(_root_.gaussianPi m)) +
      ∫ y : Fin m → ℝ, F y * gradient' G y a
        ∂(_root_.gaussianPi m)
  calc
    _ = ∫ y : Fin m → ℝ, y a * (F y * G y)
        ∂(_root_.gaussianPi m) := by
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = ∫ y : Fin m → ℝ, gradient' H y a
        ∂(_root_.gaussianPi m) := hIBP'
    _ = _ := hgrad_expand

set_option maxHeartbeats 10000000 in
lemma integral_hermiteTensorEntry_restrict_mul_six_pair_gaussianIBP
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 6) → Fin n) (a b c d e g : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetSixIndex a b c d e g)
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y a *
            hermiteTensorEntry y (targetFiveIndex b c d e g)
          ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry (embed A z) I
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFiveIndex b c d e g)
  let H6 : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetSixIndex a b c d e g)
  let H4cdeg : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFourIndex c d e g)
  let H4bdeg : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFourIndex b d e g)
  let H4bceg : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFourIndex b c e g)
  let H4bcdg : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFourIndex b c d g)
  let H4bcde : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFourIndex b c d e)
  let δab : ℝ := if a = b then 1 else 0
  let δac : ℝ := if a = c then 1 else 0
  let δad : ℝ := if a = d then 1 else 0
  let δae : ℝ := if a = e then 1 else 0
  let δag : ℝ := if a = g then 1 else 0
  have hrec (z : Fin m → ℝ) :
      H6 z = z a * G z - δab * H4cdeg z - δac * H4bdeg z -
        δad * H4bceg z - δae * H4bcdg z - δag * H4bcde z := by
    simpa [H6, G, H4cdeg, H4bdeg, H4bceg, H4bcdg, H4bcde,
      δab, δac, δad, δae, δag] using
      hermiteTensorEntry_six_eq_targetFive_mul_coord_sub z a b c d e g
  have hgradG (z : Fin m → ℝ) :
      gradient' G z a = δab * H4cdeg z + δac * H4bdeg z +
        δad * H4bceg z + δae * H4bcdg z + δag * H4bcde z := by
    simpa [G, H4cdeg, H4bdeg, H4bceg, H4bcdg, H4bcde,
      δab, δac, δad, δae, δag] using
      gradient_targetFiveIndex z a b c d e g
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
  have htarget6_mem : MemLp H6 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetSixIndex a b c d e g)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetSixIndex a b c d e g))
  have htarget4cdeg_mem : MemLp H4cdeg 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFourIndex c d e g)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFourIndex c d e g))
  have htarget4bdeg_mem : MemLp H4bdeg 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFourIndex b d e g)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFourIndex b d e g))
  have htarget4bceg_mem : MemLp H4bceg 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFourIndex b c e g)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFourIndex b c e g))
  have htarget4bcdg_mem : MemLp H4bcdg 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFourIndex b c d g)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFourIndex b c d g))
  have htarget4bcde_mem : MemLp H4bcde 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFourIndex b c d e)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFourIndex b c d e))
  have hF6_int : Integrable (fun z => F z * H6 z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetSixIndex a b c d e g))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 6) I).integrable_mul htarget6_mem
  have hF4cdeg_int : Integrable (fun z => F z * H4cdeg z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFourIndex c d e g))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 6) I).integrable_mul htarget4cdeg_mem
  have hF4bdeg_int : Integrable (fun z => F z * H4bdeg z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFourIndex b d e g))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 6) I).integrable_mul htarget4bdeg_mem
  have hF4bceg_int : Integrable (fun z => F z * H4bceg z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFourIndex b c e g))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 6) I).integrable_mul htarget4bceg_mem
  have hF4bcdg_int : Integrable (fun z => F z * H4bcdg z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFourIndex b c d g))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 6) I).integrable_mul htarget4bcdg_mem
  have hF4bcde_int : Integrable (fun z => F z * H4bcde z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFourIndex b c d e))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 6) I).integrable_mul htarget4bcde_mem
  have hδab_int : Integrable (fun z => δab * (F z * H4cdeg z))
      (_root_.gaussianPi m) := hF4cdeg_int.const_mul δab
  have hδac_int : Integrable (fun z => δac * (F z * H4bdeg z))
      (_root_.gaussianPi m) := hF4bdeg_int.const_mul δac
  have hδad_int : Integrable (fun z => δad * (F z * H4bceg z))
      (_root_.gaussianPi m) := hF4bceg_int.const_mul δad
  have hδae_int : Integrable (fun z => δae * (F z * H4bcdg z))
      (_root_.gaussianPi m) := hF4bcdg_int.const_mul δae
  have hδag_int : Integrable (fun z => δag * (F z * H4bcde z))
      (_root_.gaussianPi m) := hF4bcde_int.const_mul δag
  have hcorr_int : Integrable (fun z =>
      δab * (F z * H4cdeg z) + δac * (F z * H4bdeg z) +
        δad * (F z * H4bceg z) + δae * (F z * H4bcdg z) +
          δag * (F z * H4bcde z))
      (_root_.gaussianPi m) :=
    (((hδab_int.add hδac_int).add hδad_int).add hδae_int).add hδag_int
  have hmain_int : Integrable (fun z => F z * (z a * G z))
      (_root_.gaussianPi m) := by
    apply (hF6_int.add hcorr_int).congr
    filter_upwards [] with z
    change F z * H6 z +
        (δab * (F z * H4cdeg z) + δac * (F z * H4bdeg z) +
          δad * (F z * H4bceg z) + δae * (F z * H4bcdg z) +
            δag * (F z * H4bcde z)) = F z * (z a * G z)
    rw [hrec z]
    ring
  have hmain_eq :
      (∫ z : Fin m → ℝ, F z * (z a * G z)
          ∂(_root_.gaussianPi m)) =
        (∫ z : Fin m → ℝ, gradient' F z a * G z
            ∂(_root_.gaussianPi m)) +
          ∫ z : Fin m → ℝ, F z * gradient' G z a
            ∂(_root_.gaussianPi m) := by
    simpa [F, G] using
      (integral_restrict_mul_coord_mul_targetFive_gaussianIBP
        (A := A) (I := I) (a := a) (b := b) (c := c) (d := d)
        (e := e) (g := g))
  have hgradG_expand :
      (∫ z : Fin m → ℝ, F z * gradient' G z a
          ∂(_root_.gaussianPi m)) =
        (∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
            ∂(_root_.gaussianPi m)) +
          (∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
            ∂(_root_.gaussianPi m)) +
          (∫ z : Fin m → ℝ, δad * (F z * H4bceg z)
            ∂(_root_.gaussianPi m)) +
          (∫ z : Fin m → ℝ, δae * (F z * H4bcdg z)
            ∂(_root_.gaussianPi m)) +
          ∫ z : Fin m → ℝ, δag * (F z * H4bcde z)
            ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ,
          (((δab * (F z * H4cdeg z) + δac * (F z * H4bdeg z)) +
            δad * (F z * H4bceg z)) + δae * (F z * H4bcdg z)) +
              δag * (F z * H4bcde z)
            ∂(_root_.gaussianPi m) := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [hgradG]
              ring
      _ = _ := by
        have h₁ :
            (∫ z : Fin m → ℝ,
                δab * (F z * H4cdeg z) + δac * (F z * H4bdeg z)
                ∂(_root_.gaussianPi m)) =
              (∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
                  ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
                  ∂(_root_.gaussianPi m) := by
          simpa only [Pi.add_apply] using integral_add hδab_int hδac_int
        have h₂ :
            (∫ z : Fin m → ℝ,
                (δab * (F z * H4cdeg z) + δac * (F z * H4bdeg z)) +
                  δad * (F z * H4bceg z)
                ∂(_root_.gaussianPi m)) =
              ((∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
                  ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
                  ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δad * (F z * H4bceg z)
                  ∂(_root_.gaussianPi m) := by
          calc
            _ = (∫ z : Fin m → ℝ,
                δab * (F z * H4cdeg z) + δac * (F z * H4bdeg z)
                ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δad * (F z * H4bceg z)
                  ∂(_root_.gaussianPi m) := by
              simpa only [Pi.add_apply] using
                integral_add (hδab_int.add hδac_int) hδad_int
            _ = _ := by rw [h₁]
        have h₃ :
            (∫ z : Fin m → ℝ,
                ((δab * (F z * H4cdeg z) + δac * (F z * H4bdeg z)) +
                  δad * (F z * H4bceg z)) + δae * (F z * H4bcdg z)
                ∂(_root_.gaussianPi m)) =
              (((∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
                  ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
                  ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δad * (F z * H4bceg z)
                  ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δae * (F z * H4bcdg z)
                  ∂(_root_.gaussianPi m) := by
          calc
            _ = (∫ z : Fin m → ℝ,
                (δab * (F z * H4cdeg z) + δac * (F z * H4bdeg z)) +
                  δad * (F z * H4bceg z)
                ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δae * (F z * H4bcdg z)
                  ∂(_root_.gaussianPi m) := by
              simpa only [Pi.add_apply] using
                integral_add ((hδab_int.add hδac_int).add hδad_int) hδae_int
            _ = _ := by rw [h₂]
        calc
          _ = (∫ z : Fin m → ℝ,
                ((δab * (F z * H4cdeg z) + δac * (F z * H4bdeg z)) +
                  δad * (F z * H4bceg z)) + δae * (F z * H4bcdg z)
                ∂(_root_.gaussianPi m)) +
              ∫ z : Fin m → ℝ, δag * (F z * H4bcde z)
                ∂(_root_.gaussianPi m) := by
            simpa only [Pi.add_apply] using
              integral_add (((hδab_int.add hδac_int).add hδad_int).add hδae_int)
                hδag_int
          _ = _ := by rw [h₃]
  have hsix_expand :
      (∫ z : Fin m → ℝ, F z * H6 z
          ∂(_root_.gaussianPi m)) =
        (((((∫ z : Fin m → ℝ, F z * (z a * G z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δad * (F z * H4bceg z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δae * (F z * H4bcdg z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δag * (F z * H4bcde z)
            ∂(_root_.gaussianPi m) := by
    have h₁ :
        (∫ z : Fin m → ℝ,
            F z * (z a * G z) - δab * (F z * H4cdeg z)
            ∂(_root_.gaussianPi m)) =
          (∫ z : Fin m → ℝ, F z * (z a * G z)
              ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
              ∂(_root_.gaussianPi m) := by
      simpa only [Pi.sub_apply] using integral_sub hmain_int hδab_int
    have h₂ :
        (∫ z : Fin m → ℝ,
            (F z * (z a * G z) - δab * (F z * H4cdeg z)) -
              δac * (F z * H4bdeg z)
            ∂(_root_.gaussianPi m)) =
          ((∫ z : Fin m → ℝ, F z * (z a * G z)
              ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
              ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
              ∂(_root_.gaussianPi m) := by
      calc
        _ = (∫ z : Fin m → ℝ,
            F z * (z a * G z) - δab * (F z * H4cdeg z)
            ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
              ∂(_root_.gaussianPi m) := by
          simpa only [Pi.sub_apply] using
            integral_sub (hmain_int.sub hδab_int) hδac_int
        _ = _ := by rw [h₁]
    have h₃ :
        (∫ z : Fin m → ℝ,
            ((F z * (z a * G z) - δab * (F z * H4cdeg z)) -
              δac * (F z * H4bdeg z)) - δad * (F z * H4bceg z)
            ∂(_root_.gaussianPi m)) =
          (((∫ z : Fin m → ℝ, F z * (z a * G z)
              ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
              ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
              ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δad * (F z * H4bceg z)
              ∂(_root_.gaussianPi m) := by
      calc
        _ = (∫ z : Fin m → ℝ,
            (F z * (z a * G z) - δab * (F z * H4cdeg z)) -
              δac * (F z * H4bdeg z)
            ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δad * (F z * H4bceg z)
              ∂(_root_.gaussianPi m) := by
          simpa only [Pi.sub_apply] using
            integral_sub ((hmain_int.sub hδab_int).sub hδac_int) hδad_int
        _ = _ := by rw [h₂]
    have h₄ :
        (∫ z : Fin m → ℝ,
            (((F z * (z a * G z) - δab * (F z * H4cdeg z)) -
              δac * (F z * H4bdeg z)) - δad * (F z * H4bceg z)) -
                δae * (F z * H4bcdg z)
            ∂(_root_.gaussianPi m)) =
          ((((∫ z : Fin m → ℝ, F z * (z a * G z)
              ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
              ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
              ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δad * (F z * H4bceg z)
              ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δae * (F z * H4bcdg z)
              ∂(_root_.gaussianPi m) := by
      calc
        _ = (∫ z : Fin m → ℝ,
            ((F z * (z a * G z) - δab * (F z * H4cdeg z)) -
              δac * (F z * H4bdeg z)) - δad * (F z * H4bceg z)
            ∂(_root_.gaussianPi m)) -
            ∫ z : Fin m → ℝ, δae * (F z * H4bcdg z)
              ∂(_root_.gaussianPi m) := by
          simpa only [Pi.sub_apply] using
            integral_sub (((hmain_int.sub hδab_int).sub hδac_int).sub hδad_int)
              hδae_int
        _ = _ := by rw [h₃]
    calc
      _ = ∫ z : Fin m → ℝ,
          (((((F z * (z a * G z) - δab * (F z * H4cdeg z)) -
            δac * (F z * H4bdeg z)) - δad * (F z * H4bceg z)) -
              δae * (F z * H4bcdg z)) - δag * (F z * H4bcde z))
            ∂(_root_.gaussianPi m) := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [hrec z]
              ring
      _ = _ := by
        calc
          _ = (∫ z : Fin m → ℝ,
              (((F z * (z a * G z) - δab * (F z * H4cdeg z)) -
                δac * (F z * H4bdeg z)) - δad * (F z * H4bceg z)) -
                  δae * (F z * H4bcdg z)
              ∂(_root_.gaussianPi m)) -
              ∫ z : Fin m → ℝ, δag * (F z * H4bcde z)
                ∂(_root_.gaussianPi m) := by
            simpa only [Pi.sub_apply] using
            integral_sub ((((hmain_int.sub hδab_int).sub hδac_int).sub hδad_int).sub
                hδae_int) hδag_int
          _ = _ := by rw [h₄]
  change (∫ z : Fin m → ℝ, F z * H6 z
      ∂(_root_.gaussianPi m)) =
    ∫ z : Fin m → ℝ, gradient' F z a * G z
      ∂(_root_.gaussianPi m)
  calc
    _ = (((((∫ z : Fin m → ℝ, F z * (z a * G z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δad * (F z * H4bceg z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δae * (F z * H4bcdg z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δag * (F z * H4bcde z)
            ∂(_root_.gaussianPi m) := hsix_expand
    _ =
        (∫ z : Fin m → ℝ, gradient' F z a * G z
            ∂(_root_.gaussianPi m)) +
          ∫ z : Fin m → ℝ, F z * gradient' G z a
            ∂(_root_.gaussianPi m) -
          ((∫ z : Fin m → ℝ, δab * (F z * H4cdeg z)
              ∂(_root_.gaussianPi m)) +
            ∫ z : Fin m → ℝ, δac * (F z * H4bdeg z)
              ∂(_root_.gaussianPi m) +
            ∫ z : Fin m → ℝ, δad * (F z * H4bceg z)
              ∂(_root_.gaussianPi m) +
            ∫ z : Fin m → ℝ, δae * (F z * H4bcdg z)
              ∂(_root_.gaussianPi m) +
            ∫ z : Fin m → ℝ, δag * (F z * H4bcde z)
              ∂(_root_.gaussianPi m)) := by
      rw [hmain_eq]
      ring
    _ = _ := by
      rw [hgradG_expand]
      ring

set_option maxHeartbeats 7000000 in
/-- Six Gaussian integrations by parts: the Gaussian integral of a restricted source Hermite
tensor entry against the target entry `H(a, b, c, d, e, g)` is the sum over six successively
contracted source slots of the row entries of `A`, times the integral of the restricted residual
entry. -/
lemma integral_hermiteTensorEntry_restrict_mul_six_pair_eq_integral_sixth_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 6) → Fin n) (a b c d e g : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetSixIndex a b c d e g)
          ∂(_root_.gaussianPi m) =
      ∑ p : Fin (k + 6), A a (I p) *
        (∑ q : Fin (k + 5), A b ((Fin.removeNth p I) q) *
          (∑ r : Fin (k + 4),
            A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
              (∑ t : Fin (k + 3),
                A d ((Fin.removeNth r
                  (Fin.removeNth q (Fin.removeNth p I))) t) *
                  (∑ u : Fin (k + 2),
                    A e ((Fin.removeNth t
                      (Fin.removeNth r
                        (Fin.removeNth q (Fin.removeNth p I)))) u) *
                      (∑ v : Fin (k + 1),
                        A g ((Fin.removeNth u
                          (Fin.removeNth t
                            (Fin.removeNth r
                              (Fin.removeNth q (Fin.removeNth p I))))) v) *
                          (∫ y : Fin m → ℝ,
                            hermiteTensorEntry (embed A y)
                              (Fin.removeNth v
                                (Fin.removeNth u
                                  (Fin.removeNth t
                                    (Fin.removeNth r
                                      (Fin.removeNth q
                                        (Fin.removeNth p I))))))
                            ∂(_root_.gaussianPi m))))))) := by
  classical
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFiveIndex b c d e g)
  have htarget5_mem : MemLp G 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFiveIndex b c d e g)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFiveIndex b c d e g))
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
  have hinner_int (p : Fin (k + 6)) :
      Integrable
        (fun y : Fin m → ℝ =>
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
        (_root_.gaussianPi m) := by
    exact (hpoly_mem (k + 5) (Fin.removeNth p I)).integrable_mul htarget5_mem
  have houter_int (p : Fin (k + 6)) :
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
        ∑ p : Fin (k + 6), A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)) := by
    funext y
    rw [gradient_hermiteTensorEntry_restrict]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hfirst := integral_hermiteTensorEntry_restrict_mul_six_pair_gaussianIBP
    (A := A) (I := I) (a := a) (b := b) (c := c) (d := d) (e := e) (g := g)
  calc
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetSixIndex a b c d e g)
          ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ =>
            hermiteTensorEntry (embed A z) I) y a * G y
          ∂(_root_.gaussianPi m) := by
      simpa [G] using hfirst
    _ = ∫ y : Fin m → ℝ,
        ∑ p : Fin (k + 6), A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
          ∂(_root_.gaussianPi m) := by
      rw [hpoint]
    _ = ∑ p : Fin (k + 6),
        ∫ y : Fin m → ℝ,
          A a (I p) *
            (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
            ∂(_root_.gaussianPi m) := by
      rw [integral_finsetSum]
      intro p hp
      exact houter_int p
    _ = ∑ p : Fin (k + 6), A a (I p) *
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
      have hfive :=
        integral_hermiteTensorEntry_restrict_mul_five_pair_eq_integral_fifth_contraction
          (A := A) (I := Fin.removeNth p I) (a := b) (b := c) (c := d)
          (d := e) (e := g)
      change (∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) *
            hermiteTensorEntry y (targetFiveIndex b c d e g)
            ∂(_root_.gaussianPi m)) = _
      exact hfive

set_option maxHeartbeats 7000000 in
lemma barycenter_six_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (a b c d e g : Fin m) :
    barycenter 6
        (mvEval (restrictPoly A (levelTruncMv (n := n) (k + 6) f)))
        (targetSixIndex a b c d e g) =
      (Nat.factorial (k + 6) : ℝ)⁻¹ *
        ∑ I : Fin (k + 6) → Fin n, barycenter (k + 6) f I *
          (∑ p : Fin (k + 6), A a (I p) *
            (∑ q : Fin (k + 5), A b ((Fin.removeNth p I) q) *
              (∑ r : Fin (k + 4),
                A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                  (∑ t : Fin (k + 3),
                    A d ((Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))) t) *
                      (∑ u : Fin (k + 2),
                        A e ((Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I)))) u) *
                          (∑ v : Fin (k + 1),
                            A g ((Fin.removeNth u
                              (Fin.removeNth t
                                (Fin.removeNth r
                                  (Fin.removeNth q (Fin.removeNth p I))))) v) *
                              (∫ y : Fin m → ℝ,
                                hermiteTensorEntry (embed A y)
                                  (Fin.removeNth v
                                    (Fin.removeNth u
                                      (Fin.removeNth t
                                        (Fin.removeNth r
                                          (Fin.removeNth q
                                            (Fin.removeNth p I))))))
                                ∂(_root_.gaussianPi m)))))))) := by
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
        mvEval (restrictPoly A (levelTruncMv (n := n) (k + 6) f)) y *
          hermiteTensorEntry y (targetSixIndex a b c d e g)) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial (k + 6) : ℝ)⁻¹ *
          ∑ I : Fin (k + 6) → Fin n, barycenter (k + 6) f I *
            (hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (targetSixIndex a b c d e g))) := by
    funext y
    rw [← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
    change mvEval (tensorPolyOfBarycenter (barycenter (k + 6) f))
        (embed A y) * hermiteTensorEntry y (targetSixIndex a b c d e g) = _
    rw [mvEval_tensorPolyOfBarycenter, mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial (k + 6) : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    ring
  rw [barycenter, hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp_rw [integral_hermiteTensorEntry_restrict_mul_six_pair_eq_integral_sixth_contraction]
  · intro I hI
    have hprod :
        Integrable
          (fun y : Fin m → ℝ =>
            hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (targetSixIndex a b c d e g))
          (_root_.gaussianPi m) := by
      have hprod0 :=
        (hpoly_mem (k + 6) I).integrable_mul
          (hermiteMulti_memLp_two_gaussianPi (n := m)
            (multIdx (targetSixIndex a b c d e g)))
      apply hprod0.congr
      filter_upwards [] with y
      simp [Pi.mul_apply, hermiteTensorEntry]
    simpa [hermiteTensorEntry, mul_assoc] using
      hprod.const_mul (barycenter (k + 6) f I)

set_option maxHeartbeats 7000000 in
lemma norm_sq_levelProjL2_six_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 6
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (k + 6) f)))‖ ^ 2 =
      (Nat.factorial 6 : ℝ)⁻¹ *
        ∑ J : Fin 6 → Fin m,
          ((Nat.factorial (k + 6) : ℝ)⁻¹ *
            ∑ I : Fin (k + 6) → Fin n, barycenter (k + 6) f I *
              (∑ p : Fin (k + 6), A (J 0) (I p) *
                (∑ q : Fin (k + 5), A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin (k + 4),
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (∑ t : Fin (k + 3),
                        A (J 3) ((Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I))) t) *
                          (∑ u : Fin (k + 2),
                            A (J 4) ((Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q (Fin.removeNth p I)))) u) *
                              (∑ v : Fin (k + 1),
                                A (J 5) ((Fin.removeNth u
                                  (Fin.removeNth t
                                    (Fin.removeNth r
                                      (Fin.removeNth q (Fin.removeNth p I))))) v) *
                                  (∫ y : Fin m → ℝ,
                                    hermiteTensorEntry (embed A y)
                                      (Fin.removeNth v
                                        (Fin.removeNth u
                                          (Fin.removeNth t
                                            (Fin.removeNth r
                                              (Fin.removeNth q
                                                (Fin.removeNth p I))))))
                                    ∂(_root_.gaussianPi m))))))))) ^ 2 := by
  classical
  let p : MvPolynomial (Fin m) ℝ :=
    restrictPoly A (levelTruncMv (n := n) (k + 6) f)
  have hparse := hsNormSqBarycenter_eq_factorial_mul_levelProj
    (n := m) 6 (mvEval p) (memLp_mvEval p)
  change ‖levelProjL2 (n := m) 6
      ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 = _
  calc
    ‖levelProjL2 (n := m) 6
        ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 =
        (Nat.factorial 6 : ℝ)⁻¹ * hsNormSqBarycenter 6 (mvEval p) := by
      rw [hparse]
      field_simp
    _ = (Nat.factorial 6 : ℝ)⁻¹ *
        ∑ J : Fin 6 → Fin m, (barycenter 6 (mvEval p) J) ^ 2 := by
      rfl
    _ = _ := by
      apply congrArg (fun z : ℝ => (Nat.factorial 6 : ℝ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro J hJ
      have hJidx :
          targetSixIndex (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) = J := by
        funext j
        fin_cases j <;> rfl
      have hcoeff := barycenter_six_restrictPoly_levelTruncMv_of_contraction
        (A := A) (f := f) (k := k)
        (a := J 0) (b := J 1) (c := J 2) (d := J 3) (e := J 4) (g := J 5)
      have hcoeff_sq := congrArg (fun z : ℝ => z ^ 2) hcoeff
      simpa [p, hJidx] using hcoeff_sq

set_option maxHeartbeats 7000000 in
lemma barycenter_six_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (a b c d e g : Fin m) :
    barycenter 6
        (mvEval (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 8) f)))
        (targetSixIndex a b c d e g) =
      (Nat.factorial (2 * s + 8) : ℝ)⁻¹ *
        ∑ I : Fin (2 * s + 8) → Fin n, barycenter (2 * s + 8) f I *
          (∑ p : Fin (2 * s + 8), A a (I p) *
            (∑ q : Fin (2 * s + 7), A b ((Fin.removeNth p I) q) *
              (∑ r : Fin (2 * s + 6),
                A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                  (∑ t : Fin (2 * s + 5),
                    A d ((Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))) t) *
                      (∑ u : Fin (2 * s + 4),
                        A e ((Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I)))) u) *
                          (∑ v : Fin (2 * s + 3),
                            A g ((Fin.removeNth u
                              (Fin.removeNth t
                                (Fin.removeNth r
                                  (Fin.removeNth q (Fin.removeNth p I))))) v) *
                              (normalEvenHermiteCoeff (s + 1) *
                                ∏ j : Fin (2 * s + 2), θ
                                  ((Fin.removeNth v
                                    (Fin.removeNth u
                                      (Fin.removeNth t
                                        (Fin.removeNth r
                                          (Fin.removeNth q
                                            (Fin.removeNth p I))))) j))))))))) := by
  have hnormal (J : Fin (2 * s + 2) → Fin n) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) J
          ∂(_root_.gaussianPi m) =
        normalEvenHermiteCoeff (s + 1) * ∏ j : Fin (2 * s + 2), θ (J j) := by
    simpa only [Nat.mul_succ] using
      (integral_hermiteTensorEntry_even_of_normal
        hmn A hA hθ hAθ (s + 1) J)
  have h := barycenter_six_restrictPoly_levelTruncMv_of_contraction
    (A := A) (f := f) (k := 2 * s + 2)
    (a := a) (b := b) (c := c) (d := d) (e := e) (g := g)
  simp_rw [hnormal] at h
  convert h using 1

set_option maxHeartbeats 7000000 in
/-- The target-level-six square of the restricted degree-`2*s+8` part, for a co-isometry `A`
normal to the unit vector `θ`, with the residual Hermite integral replaced by the normal Hermite
constant times the residual `θ`-product. -/
lemma norm_sq_levelProjL2_six_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 6
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 8) f)))‖ ^ 2 =
      (Nat.factorial 6 : ℝ)⁻¹ *
        ∑ J : Fin 6 → Fin m,
          ((Nat.factorial (2 * s + 8) : ℝ)⁻¹ *
            ∑ I : Fin (2 * s + 8) → Fin n, barycenter (2 * s + 8) f I *
              (∑ p : Fin (2 * s + 8), A (J 0) (I p) *
                (∑ q : Fin (2 * s + 7), A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin (2 * s + 6),
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (∑ t : Fin (2 * s + 5),
                        A (J 3) ((Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I))) t) *
                          (∑ u : Fin (2 * s + 4),
                            A (J 4) ((Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q (Fin.removeNth p I)))) u) *
                              (∑ v : Fin (2 * s + 3),
                                A (J 5) ((Fin.removeNth u
                                  (Fin.removeNth t
                                    (Fin.removeNth r
                                      (Fin.removeNth q (Fin.removeNth p I))))) v) *
                                  (normalEvenHermiteCoeff (s + 1) *
                                    ∏ j : Fin (2 * s + 2), θ
                                      ((Fin.removeNth v
                                        (Fin.removeNth u
                                          (Fin.removeNth t
                                            (Fin.removeNth r
                                              (Fin.removeNth q
                                                (Fin.removeNth p I))))) j)))))))))) ^ 2 := by
  have hnormal (J : Fin (2 * s + 2) → Fin n) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) J
          ∂(_root_.gaussianPi m) =
        normalEvenHermiteCoeff (s + 1) * ∏ j : Fin (2 * s + 2), θ (J j) := by
    simpa only [Nat.mul_succ] using
      (integral_hermiteTensorEntry_even_of_normal
        hmn A hA hθ hAθ (s + 1) J)
  have h := norm_sq_levelProjL2_six_restrictPoly_levelTruncMv_of_contraction
    (A := A) (f := f) (k := 2 * s + 2)
  simp_rw [hnormal] at h
  convert h using 1

end
end UniqueGames.EldanMoshkovitz
