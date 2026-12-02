import UniqueGames.EldanMoshkovitz.EvenSource.SixContraction

/-!
# Target-level-seven contraction, source level `2*s+9`

Part of the lower-leakage calculation of Eldan–Moshkovitz (ECCC TR20-093, §6) for target level
seven. The Hermite recurrence for a seven-entry target tuple and the gradient of its six-entry
tail give, by seven ordered Gaussian integrations by parts, the target-seven coefficient of the
restriction of `f` to a frame `A` as a seven-fold slot sum over the source tuple
(`integral_hermiteTensorEntry_restrict_mul_seven_pair_eq_integral_seventh_contraction`). For a
co-isometry with unit normal `θ` and source level `2 * s + 9`, the residual integral is
`normalEvenHermiteCoeff (s + 1)` times a product of coordinates of `θ`
(`norm_sq_levelProjL2_seven_restrictPoly_levelTruncMv_even_of_normal`).
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The target tuple `(a, b, c, d, e, g, h)` of length seven. -/
def targetSevenIndex {m : ℕ} (a b c d e g h : Fin m) : Fin 7 → Fin m :=
  (Fin.cases a
    (fun j : Fin 6 =>
      (Fin.cases b
        (fun j : Fin 5 =>
          (Fin.cases c
            (fun j : Fin 4 =>
              (Fin.cases d
                (fun j : Fin 3 =>
                  (Fin.cases e
                    (fun j : Fin 2 =>
                      (Fin.cases g (fun _ : Fin 1 => h) j))
                    j))
                j))
            j))
        j)))

set_option maxHeartbeats 6000000 in
lemma hermiteTensorEntry_seven_eq_targetSix_mul_coord_sub
    {m : ℕ} (y : Fin m → ℝ) (a b c d e g h : Fin m) :
    hermiteTensorEntry y (targetSevenIndex a b c d e g h) =
      y a * hermiteTensorEntry y (targetSixIndex b c d e g h) -
        (if a = b then 1 else 0) * hermiteTensorEntry y (targetFiveIndex c d e g h) -
        (if a = c then 1 else 0) * hermiteTensorEntry y (targetFiveIndex b d e g h) -
        (if a = d then 1 else 0) * hermiteTensorEntry y (targetFiveIndex b c e g h) -
        (if a = e then 1 else 0) * hermiteTensorEntry y (targetFiveIndex b c d g h) -
        (if a = g then 1 else 0) * hermiteTensorEntry y (targetFiveIndex b c d e h) -
        (if a = h then 1 else 0) * hermiteTensorEntry y (targetFiveIndex b c d e g) := by
  let z : Fin 7 → Fin m → ℝ :=
    fun j i => if i = targetSevenIndex a b c d e g h j then 1 else 0
  have hz : hermiteTensorForm y z =
      hermiteTensorEntry y (targetSevenIndex a b c d e g h) := by
    exact hermiteTensorForm_basis y (targetSevenIndex a b c d e g h)
  have hrec := hermiteTensorForm_succ_succ (k := 5) y z
  calc
    hermiteTensorEntry y (targetSevenIndex a b c d e g h) = hermiteTensorForm y z := hz.symm
    _ = (y ⬝ᵥ z 0) * hermiteTensorForm y (Fin.tail z)
        - ∑ j : Fin 6, (z 0 ⬝ᵥ z j.succ) *
            hermiteTensorForm y (Fin.removeNth j (Fin.tail z)) := hrec
    _ = _ := by
      have htail : Fin.tail z =
          (fun j : Fin 6 => fun i : Fin m =>
            if i = (Fin.tail (targetSevenIndex a b c d e g h)) j then 1 else 0) := by
        funext j i
        rfl
      have hremove (j : Fin 6) : Fin.removeNth j (Fin.tail z) =
          (fun l : Fin 5 => fun i : Fin m =>
            if i = (Fin.removeNth j (Fin.tail (targetSevenIndex a b c d e g h))) l
            then 1 else 0) := by
        funext l i
        rfl
      have htailI : Fin.tail (targetSevenIndex a b c d e g h) =
          targetSixIndex b c d e g h := by
        funext j
        fin_cases j <;> rfl
      have hremove0 : Fin.removeNth (0 : Fin 6)
          (Fin.tail (targetSevenIndex a b c d e g h)) =
          targetFiveIndex c d e g h := by
        funext j
        fin_cases j <;> rfl
      have hremove1 : Fin.removeNth (1 : Fin 6)
          (Fin.tail (targetSevenIndex a b c d e g h)) =
          targetFiveIndex b d e g h := by
        funext j
        fin_cases j <;> rfl
      have hremove2 : Fin.removeNth (2 : Fin 6)
          (Fin.tail (targetSevenIndex a b c d e g h)) =
          targetFiveIndex b c e g h := by
        funext j
        fin_cases j <;> rfl
      have hremove3 : Fin.removeNth (3 : Fin 6)
          (Fin.tail (targetSevenIndex a b c d e g h)) =
          targetFiveIndex b c d g h := by
        funext j
        fin_cases j <;> rfl
      have hremove4 : Fin.removeNth (4 : Fin 6)
          (Fin.tail (targetSevenIndex a b c d e g h)) =
          targetFiveIndex b c d e h := by
        funext j
        fin_cases j <;> rfl
      have hremove5 : Fin.removeNth (5 : Fin 6)
          (Fin.tail (targetSevenIndex a b c d e g h)) =
          targetFiveIndex b c d e g := by
        funext j
        fin_cases j <;> rfl
      have hI0 : targetSevenIndex a b c d e g h 0 = a := by rfl
      have hI1 : targetSevenIndex a b c d e g h 1 = b := by rfl
      have hI2 : targetSevenIndex a b c d e g h 2 = c := by rfl
      have hI3 : targetSevenIndex a b c d e g h 3 = d := by rfl
      have hI4 : targetSevenIndex a b c d e g h 4 = e := by rfl
      have hI5 : targetSevenIndex a b c d e g h 5 = g := by rfl
      have hI6 : targetSevenIndex a b c d e g h 6 = h := by rfl
      have hs0 : Fin.succ (0 : Fin 6) = (1 : Fin 7) := by rfl
      have hs1 : Fin.succ (1 : Fin 6) = (2 : Fin 7) := by rfl
      have hs2 : Fin.succ (2 : Fin 6) = (3 : Fin 7) := by rfl
      have hs3 : Fin.succ (3 : Fin 6) = (4 : Fin 7) := by rfl
      have hs4 : Fin.succ (4 : Fin 6) = (5 : Fin 7) := by rfl
      have hs5 : Fin.succ (5 : Fin 6) = (6 : Fin 7) := by rfl
      simp_rw [hremove]
      rw [htail, hermiteTensorForm_basis]
      simp_rw [hermiteTensorForm_basis]
      simp only [Fin.sum_univ_six]
      rw [hremove0, hremove1, hremove2, hremove3, hremove4, hremove5, htailI]
      simp only [z]
      rw [hs0, hs1, hs2, hs3, hs4, hs5]
      rw [hI0, hI1, hI2, hI3, hI4, hI5, hI6]
      simp [dotProduct, eq_comm]
      ring_nf

set_option maxHeartbeats 6000000 in
lemma gradient_targetSixIndex
    {m : ℕ} (y : Fin m → ℝ) (a b c d e g h : Fin m) :
    gradient' (fun z : Fin m → ℝ =>
      hermiteTensorEntry z (targetSixIndex b c d e g h)) y a =
      (if a = b then 1 else 0) * hermiteTensorEntry y (targetFiveIndex c d e g h) +
      (if a = c then 1 else 0) * hermiteTensorEntry y (targetFiveIndex b d e g h) +
      (if a = d then 1 else 0) * hermiteTensorEntry y (targetFiveIndex b c e g h) +
      (if a = e then 1 else 0) * hermiteTensorEntry y (targetFiveIndex b c d g h) +
      (if a = g then 1 else 0) * hermiteTensorEntry y (targetFiveIndex b c d e h) +
      (if a = h then 1 else 0) * hermiteTensorEntry y (targetFiveIndex b c d e g) := by
  have hgrad := gradient_hermiteTensorEntry_restrict
    (A := (1 : Matrix (Fin m) (Fin m) ℝ))
    (I := targetSixIndex b c d e g h) a y
  have hIdfun : (fun z : Fin m → ℝ => embed (1 : Matrix (Fin m) (Fin m) ℝ) z) =
      (fun z => z) := by
    funext z
    funext i
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.one_apply]
  have hfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetSixIndex b c d e g h)) =
      (fun z => hermiteTensorEntry z (targetSixIndex b c d e g h)) := by
    funext z
    exact congrArg (fun v => hermiteTensorEntry v (targetSixIndex b c d e g h))
      (congrFun hIdfun z)
  rw [hfun] at hgrad
  have hId : embed (1 : Matrix (Fin m) (Fin m) ℝ) y = y := congrFun hIdfun y
  rw [hId] at hgrad
  rw [Fin.sum_univ_six] at hgrad
  simp [Matrix.one_apply] at hgrad
  have h0 : targetSixIndex b c d e g h 0 = b := by rfl
  have h1 : targetSixIndex b c d e g h 1 = c := by rfl
  have h2 : targetSixIndex b c d e g h 2 = d := by rfl
  have h3 : targetSixIndex b c d e g h 3 = e := by rfl
  have h4 : targetSixIndex b c d e g h 4 = g := by rfl
  have h5 : targetSixIndex b c d e g h 5 = h := by rfl
  have hrtail : Fin.tail (targetSixIndex b c d e g h) =
      targetFiveIndex c d e g h := by
    funext j
    fin_cases j <;> rfl
  have hr0 : Fin.removeNth 0 (targetSixIndex b c d e g h) =
      targetFiveIndex c d e g h := by
    funext j
    fin_cases j <;> rfl
  have hr1 : Fin.removeNth 1 (targetSixIndex b c d e g h) =
      targetFiveIndex b d e g h := by
    funext j
    fin_cases j <;> rfl
  have hr2 : Fin.removeNth 2 (targetSixIndex b c d e g h) =
      targetFiveIndex b c e g h := by
    funext j
    fin_cases j <;> rfl
  have hr3 : Fin.removeNth 3 (targetSixIndex b c d e g h) =
      targetFiveIndex b c d g h := by
    funext j
    fin_cases j <;> rfl
  have hr4 : Fin.removeNth 4 (targetSixIndex b c d e g h) =
      targetFiveIndex b c d e h := by
    funext j
    fin_cases j <;> rfl
  have hr5 : Fin.removeNth 5 (targetSixIndex b c d e g h) =
      targetFiveIndex b c d e g := by
    funext j
    fin_cases j <;> rfl
  rw [h0, h1, h2, h3, h4, h5, hrtail, hr1, hr2, hr3, hr4, hr5] at hgrad
  simpa [targetSixIndex, targetFiveIndex, eq_comm] using hgrad.symm

set_option maxHeartbeats 10000000 in
/-- Gaussian integration by parts against one coordinate:
`E[F · y_a G] = E[∂_a F · G] + E[F · ∂_a G]` for `C²` functions `F, G` that, with their
derivatives, grow at most polynomially. -/
lemma integral_mul_coord_mul_gaussianIBP
    {m : ℕ} {F G : (Fin m → ℝ) → ℝ} (a : Fin m)
    (hF_cont : ContDiff ℝ 2 F) (hG_cont : ContDiff ℝ 2 G)
    (hF_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖F z‖ ≤ C * (1 + ‖z‖ ^ p))
    (hG_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖G z‖ ≤ C * (1 + ‖z‖ ^ p))
    (hF_deriv_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖fderiv ℝ F z‖ ≤ C * (1 + ‖z‖ ^ p))
    (hG_deriv_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖fderiv ℝ G z‖ ≤ C * (1 + ‖z‖ ^ p)) :
    ∫ y : Fin m → ℝ, F y * (y a * G y) ∂(_root_.gaussianPi m) =
      (∫ y : Fin m → ℝ, gradient' F y a * G y ∂(_root_.gaussianPi m)) +
        ∫ y : Fin m → ℝ, F y * gradient' G y a ∂(_root_.gaussianPi m) := by
  classical
  obtain ⟨CF, pF, hCF, hpF, hF_bound⟩ := hF_growth
  obtain ⟨CG, pG, hCG, hpG, hG_bound⟩ := hG_growth
  obtain ⟨CFd, pFd, hCFd, hpFd, hF_deriv_bound⟩ := hF_deriv_growth
  obtain ⟨CGd, pGd, hCGd, hpGd, hG_deriv_bound⟩ := hG_deriv_growth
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
      ‖F z * G z‖ ≤ 4 * CF * CG * (1 + ‖z‖ ^ (pF + pG)) := by
    exact hproduct_bound hCF hpF hCG hpG hF_bound hG_bound
  have hH_cont : ContDiff ℝ 2 (fun z => F z * G z) := by
    simpa using hF_cont.mul hG_cont
  obtain ⟨CHd, pHd, hCHd, hpHd, hH_deriv_bound⟩ :=
    mul_fderiv_polynomial_growth hF_cont hG_cont
      hCF hpF hCG hpG hCFd hpFd hCGd hpGd
      hF_bound hG_bound hF_deriv_bound hG_deriv_bound
  have hgradFprod := Gaussian.mul_gradient'_polynomial_growth hF_cont
    hCG hpG hCFd hpFd hG_bound hF_deriv_bound
  choose Cfg pfg hCfg hpfg hgradFprod using hgradFprod
  have hFgradGprod := Gaussian.mul_gradient'_polynomial_growth hG_cont
    hCF hpF hCGd hpGd hF_bound hG_deriv_bound
  choose Cgf pgf hCgf hpgf hFgradGprod using hFgradGprod
  have hFGrowth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖F z * G z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    refine ⟨4 * CF * CG, pF + pG, by positivity, by positivity, ?_⟩
    exact hFG_bound
  have hIBP := Gaussian.gaussianIBP_poly (g := fun z => F z * G z) (i := a)
    ((hH_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one)
    hFGrowth (by exact ⟨CHd, pHd, hCHd, hpHd, hH_deriv_bound⟩)
  have hIBP' :
      ∫ y : Fin m → ℝ, y a * (F y * G y) ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ, gradient' (fun z => F z * G z) y a
          ∂(_root_.gaussianPi m) := by
    simpa only [_root_.gaussianPi] using hIBP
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
      gradient' (fun w => F w * G w) z a =
        gradient' F z a * G z + F z * gradient' G z a := by
    have hprod : (F * G) = (fun w => F w * G w) := by
      funext w
      rfl
    rw [← hprod]
    exact Gaussian.gradient'_mul F G z
      ((hF_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt)
      ((hG_cont.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt) a
  have hgrad_expand :
      (∫ z : Fin m → ℝ, gradient' (fun w => F w * G w) z a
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
  calc
    ∫ y : Fin m → ℝ, F y * (y a * G y) ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ, y a * (F y * G y) ∂(_root_.gaussianPi m) := by
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = ∫ y : Fin m → ℝ, gradient' (fun z => F z * G z) y a
          ∂(_root_.gaussianPi m) := hIBP'
    _ = _ := hgrad_expand

set_option maxHeartbeats 12000000 in
lemma integral_hermiteTensorEntry_restrict_mul_seven_pair_gaussianIBP
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 7) → Fin n) (a b c d e g h : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetSevenIndex a b c d e g h)
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y a *
            hermiteTensorEntry y (targetSixIndex b c d e g h)
          ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry (embed A z) I
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetSixIndex b c d e g h)
  let H7 : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetSevenIndex a b c d e g h)
  let H5cdegh : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFiveIndex c d e g h)
  let H5bdegh : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFiveIndex b d e g h)
  let H5bcegh : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFiveIndex b c e g h)
  let H5bcdgh : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFiveIndex b c d g h)
  let H5bcdeh : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFiveIndex b c d e h)
  let H5bcdeg : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFiveIndex b c d e g)
  let δab : ℝ := if a = b then 1 else 0
  let δac : ℝ := if a = c then 1 else 0
  let δad : ℝ := if a = d then 1 else 0
  let δae : ℝ := if a = e then 1 else 0
  let δag : ℝ := if a = g then 1 else 0
  let δah : ℝ := if a = h then 1 else 0
  let correction : Fin 6 → (Fin m → ℝ) → ℝ :=
    (Fin.cases (fun z => δab * H5cdegh z)
      (fun j : Fin 5 =>
        (Fin.cases (fun z => δac * H5bdegh z)
          (fun j : Fin 4 =>
            (Fin.cases (fun z => δad * H5bcegh z)
              (fun j : Fin 3 =>
                (Fin.cases (fun z => δae * H5bcdgh z)
                  (fun j : Fin 2 =>
                    (Fin.cases (fun z => δag * H5bcdeh z)
                      (fun _ : Fin 1 => fun z => δah * H5bcdeg z) j))
                  j))
              j))
          j)))
  have hrec_explicit (z : Fin m → ℝ) :
      H7 z = z a * G z - δab * H5cdegh z - δac * H5bdegh z -
        δad * H5bcegh z - δae * H5bcdgh z - δag * H5bcdeh z -
        δah * H5bcdeg z := by
    simpa [H7, G, H5cdegh, H5bdegh, H5bcegh, H5bcdgh, H5bcdeh,
      H5bcdeg, δab, δac, δad, δae, δag, δah] using
      hermiteTensorEntry_seven_eq_targetSix_mul_coord_sub z a b c d e g h
  have hgradG_explicit (z : Fin m → ℝ) :
      gradient' G z a = δab * H5cdegh z + δac * H5bdegh z +
        δad * H5bcegh z + δae * H5bcdgh z + δag * H5bcdeh z +
        δah * H5bcdeg z := by
    simpa [G, H5cdegh, H5bdegh, H5bcegh, H5bcdgh, H5bcdeh,
      H5bcdeg, δab, δac, δad, δae, δag, δah] using
      gradient_targetSixIndex z a b c d e g h
  have hcorrection0 : correction (0 : Fin 6) =
      (fun z => δab * H5cdegh z) := by
    rfl
  have hcorrection1 : correction (1 : Fin 6) =
      (fun z => δac * H5bdegh z) := by
    rfl
  have hcorrection2 : correction (2 : Fin 6) =
      (fun z => δad * H5bcegh z) := by
    rfl
  have hcorrection3 : correction (3 : Fin 6) =
      (fun z => δae * H5bcdgh z) := by
    rfl
  have hcorrection4 : correction (4 : Fin 6) =
      (fun z => δag * H5bcdeh z) := by
    rfl
  have hcorrection5 : correction (5 : Fin 6) =
      (fun z => δah * H5bcdeg z) := by
    rfl
  have hrec (z : Fin m → ℝ) :
      H7 z = z a * G z - ∑ j : Fin 6, correction j z := by
    rw [hrec_explicit]
    simp only [Fin.sum_univ_six]
    rw [hcorrection0, hcorrection1, hcorrection2, hcorrection3, hcorrection4,
      hcorrection5]
    ring
  have hgradG_sum (z : Fin m → ℝ) :
      gradient' G z a = ∑ j : Fin 6, correction j z := by
    rw [hgradG_explicit]
    simp only [Fin.sum_univ_six]
    rw [hcorrection0, hcorrection1, hcorrection2, hcorrection3, hcorrection4,
      hcorrection5]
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
  have htarget7_mem : MemLp H7 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetSevenIndex a b c d e g h)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetSevenIndex a b c d e g h))
  have htarget5cdegh_mem : MemLp H5cdegh 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFiveIndex c d e g h)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFiveIndex c d e g h))
  have htarget5bdegh_mem : MemLp H5bdegh 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFiveIndex b d e g h)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFiveIndex b d e g h))
  have htarget5bcegh_mem : MemLp H5bcegh 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFiveIndex b c e g h)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFiveIndex b c e g h))
  have htarget5bcdgh_mem : MemLp H5bcdgh 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFiveIndex b c d g h)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFiveIndex b c d g h))
  have htarget5bcdeh_mem : MemLp H5bcdeh 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFiveIndex b c d e h)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFiveIndex b c d e h))
  have htarget5bcdeg_mem : MemLp H5bcdeg 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFiveIndex b c d e g)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFiveIndex b c d e g))
  have hF7_int : Integrable (fun z => F z * H7 z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetSevenIndex a b c d e g h))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 7) I).integrable_mul htarget7_mem
  have hF5cdegh_int : Integrable (fun z => F z * H5cdegh z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFiveIndex c d e g h))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 7) I).integrable_mul htarget5cdegh_mem
  have hF5bdegh_int : Integrable (fun z => F z * H5bdegh z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFiveIndex b d e g h))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 7) I).integrable_mul htarget5bdegh_mem
  have hF5bcegh_int : Integrable (fun z => F z * H5bcegh z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFiveIndex b c e g h))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 7) I).integrable_mul htarget5bcegh_mem
  have hF5bcdgh_int : Integrable (fun z => F z * H5bcdgh z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFiveIndex b c d g h))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 7) I).integrable_mul htarget5bcdgh_mem
  have hF5bcdeh_int : Integrable (fun z => F z * H5bcdeh z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFiveIndex b c d e h))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 7) I).integrable_mul htarget5bcdeh_mem
  have hF5bcdeg_int : Integrable (fun z => F z * H5bcdeg z)
      (_root_.gaussianPi m) := by
    change Integrable (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed A z) I *
        hermiteTensorEntry z (targetFiveIndex b c d e g))
      (_root_.gaussianPi m)
    exact (hpoly_mem (k + 7) I).integrable_mul htarget5bcdeg_mem
  have hcorrectionF_int (j : Fin 6) :
      Integrable (fun z => F z * correction j z)
        (_root_.gaussianPi m) := by
    fin_cases j
    · change Integrable (fun z => F z * correction (0 : Fin 6) z)
        (_root_.gaussianPi m)
      rw [hcorrection0]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hF5cdegh_int.const_mul δab
    · change Integrable (fun z => F z * correction (1 : Fin 6) z)
        (_root_.gaussianPi m)
      rw [hcorrection1]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hF5bdegh_int.const_mul δac
    · change Integrable (fun z => F z * correction (2 : Fin 6) z)
        (_root_.gaussianPi m)
      rw [hcorrection2]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hF5bcegh_int.const_mul δad
    · change Integrable (fun z => F z * correction (3 : Fin 6) z)
        (_root_.gaussianPi m)
      rw [hcorrection3]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hF5bcdgh_int.const_mul δae
    · change Integrable (fun z => F z * correction (4 : Fin 6) z)
        (_root_.gaussianPi m)
      rw [hcorrection4]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hF5bcdeh_int.const_mul δag
    · change Integrable (fun z => F z * correction (5 : Fin 6) z)
        (_root_.gaussianPi m)
      rw [hcorrection5]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hF5bcdeg_int.const_mul δah
  have hcorrectionF_sum_int :
      Integrable (fun z => ∑ j : Fin 6, F z * correction j z)
        (_root_.gaussianPi m) :=
    integrable_finsetSum _ (fun j _ => hcorrectionF_int j)
  have hmain_int : Integrable (fun z => F z * (z a * G z))
      (_root_.gaussianPi m) := by
    apply (hF7_int.add hcorrectionF_sum_int).congr
    filter_upwards [] with z
    change F z * H7 z + ∑ j : Fin 6, F z * correction j z =
      F z * (z a * G z)
    rw [hrec z, mul_sub, Finset.mul_sum]
    ring
  have hrec_integral :
      (∫ z : Fin m → ℝ, F z * H7 z ∂(_root_.gaussianPi m)) =
        (∫ z : Fin m → ℝ, F z * (z a * G z) ∂(_root_.gaussianPi m)) -
          ∑ j : Fin 6, ∫ z : Fin m → ℝ, F z * correction j z
            ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ,
          (F z * (z a * G z) - ∑ j : Fin 6, F z * correction j z)
            ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [hrec z, mul_sub, Finset.mul_sum]
      _ = (∫ z : Fin m → ℝ, F z * (z a * G z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, ∑ j : Fin 6, F z * correction j z
            ∂(_root_.gaussianPi m) :=
        integral_sub hmain_int hcorrectionF_sum_int
      _ = _ := by
        congr 1
        rw [integral_finsetSum]
        intro j hj
        exact hcorrectionF_int j
  have hgrad_integral :
      (∫ z : Fin m → ℝ, F z * gradient' G z a
          ∂(_root_.gaussianPi m)) =
        ∑ j : Fin 6, ∫ z : Fin m → ℝ, F z * correction j z
          ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ,
          ∑ j : Fin 6, F z * correction j z ∂(_root_.gaussianPi m) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [hgradG_sum z]
        rw [Finset.mul_sum]
      _ = _ := by
        rw [integral_finsetSum]
        intro j hj
        exact hcorrectionF_int j
  have hF_cont : ContDiff ℝ 2 F := by
    simpa [F] using contDiff_hermiteTensorEntry_restrict A I
  obtain ⟨CF, pF, hCF, hFbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth A I
  obtain ⟨CFd, pFd, hCFd, hFderivbound⟩ :=
    hermiteTensorEntry_restrict_fderiv_polynomial_growth A I
  have hF_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖F z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    refine ⟨CF, (pF : ℝ), hCF, by positivity, ?_⟩
    intro z
    simpa [F, Real.rpow_natCast] using hFbound z
  have hF_deriv_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖fderiv ℝ F z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    refine ⟨CFd, (pFd : ℝ), hCFd, by positivity, ?_⟩
    intro z
    simpa [F, Real.rpow_natCast] using hFderivbound z
  have hIdfun : (fun z : Fin m → ℝ =>
      embed (1 : Matrix (Fin m) (Fin m) ℝ) z) = (fun z => z) := by
    funext z
    funext i
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.one_apply]
  have hGfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetSixIndex b c d e g h)) = G := by
    funext z
    exact congrArg (fun v => hermiteTensorEntry v (targetSixIndex b c d e g h))
      (congrFun hIdfun z)
  have hG_cont : ContDiff ℝ 2 G := by
    have h := contDiff_hermiteTensorEntry_restrict
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetSixIndex b c d e g h)
    rw [hGfun] at h
    exact h
  obtain ⟨CG, pG, hCG, hGbound⟩ :=
    hermiteTensorEntry_restrict_polynomial_growth
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetSixIndex b c d e g h)
  obtain ⟨CGd, pGd, hCGd, hGderivbound⟩ :=
    hermiteTensorEntry_restrict_fderiv_polynomial_growth
      (A := (1 : Matrix (Fin m) (Fin m) ℝ))
      (I := targetSixIndex b c d e g h)
  have hGderivbound' := hGderivbound
  rw [hGfun] at hGderivbound'
  have hG_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖G z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    refine ⟨CG, (pG : ℝ), hCG, by positivity, ?_⟩
    intro z
    have h := hGbound z
    have hpoint := congrFun hGfun z
    rw [hpoint] at h
    simpa [G, Real.rpow_natCast] using h
  have hG_deriv_growth : ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
      ∀ z : Fin m → ℝ, ‖fderiv ℝ G z‖ ≤ C * (1 + ‖z‖ ^ p) := by
    refine ⟨CGd, (pGd : ℝ), hCGd, by positivity, ?_⟩
    intro z
    have h := hGderivbound' z
    simpa [G, Real.rpow_natCast] using h
  have hmain_eq := integral_mul_coord_mul_gaussianIBP (F := F) (G := G) a
    hF_cont hG_cont hF_growth hG_growth hF_deriv_growth hG_deriv_growth
  change (∫ z : Fin m → ℝ, F z * H7 z ∂(_root_.gaussianPi m)) =
    ∫ z : Fin m → ℝ, gradient' F z a * G z ∂(_root_.gaussianPi m)
  calc
    _ = (∫ z : Fin m → ℝ, F z * (z a * G z)
          ∂(_root_.gaussianPi m)) -
        ∑ j : Fin 6, ∫ z : Fin m → ℝ, F z * correction j z
          ∂(_root_.gaussianPi m) := hrec_integral
    _ = (∫ z : Fin m → ℝ, gradient' F z a * G z
          ∂(_root_.gaussianPi m)) +
        ∫ z : Fin m → ℝ, F z * gradient' G z a
          ∂(_root_.gaussianPi m) -
        ∑ j : Fin 6, ∫ z : Fin m → ℝ, F z * correction j z
          ∂(_root_.gaussianPi m) := by rw [hmain_eq]
    _ = _ := by rw [← hgrad_integral]; ring

set_option maxHeartbeats 7000000 in
/-- The seven-fold integration by parts: `∫ H_I(A y) H_{(a,…,h)}(y) dγ(y)` is the ordered sum
over seven removed source slots of the matrix entries `A a (I p) ⋯` times the residual integral
`∫ H_{I'}(A y) dγ(y)` of the remaining tuple `I'`. -/
lemma integral_hermiteTensorEntry_restrict_mul_seven_pair_eq_integral_seventh_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 7) → Fin n) (a b c d e g h : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetSevenIndex a b c d e g h)
          ∂(_root_.gaussianPi m) =
      ∑ p : Fin (k + 7), A a (I p) *
        (∑ q : Fin (k + 6), A b ((Fin.removeNth p I) q) *
          (∑ r : Fin (k + 5),
            A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
              (∑ t : Fin (k + 4),
                A d ((Fin.removeNth r
                  (Fin.removeNth q (Fin.removeNth p I))) t) *
                  (∑ u : Fin (k + 3),
                    A e ((Fin.removeNth t
                      (Fin.removeNth r
                        (Fin.removeNth q (Fin.removeNth p I)))) u) *
                      (∑ v : Fin (k + 2),
                        A g ((Fin.removeNth u
                          (Fin.removeNth t
                            (Fin.removeNth r
                              (Fin.removeNth q (Fin.removeNth p I))))) v) *
                          (∑ w : Fin (k + 1),
                            A h ((Fin.removeNth v
                              (Fin.removeNth u
                                (Fin.removeNth t
                                  (Fin.removeNth r
                                    (Fin.removeNth q
                                      (Fin.removeNth p I)))))) w) *
                              (∫ y : Fin m → ℝ,
                                hermiteTensorEntry (embed A y)
                                  (Fin.removeNth w
                                    (Fin.removeNth v
                                      (Fin.removeNth u
                                        (Fin.removeNth t
                                          (Fin.removeNth r
                                            (Fin.removeNth q
                                              (Fin.removeNth p I)))))))
                                ∂(_root_.gaussianPi m)))))))) := by
  classical
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetSixIndex b c d e g h)
  have htarget6_mem : MemLp G 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetSixIndex b c d e g h)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetSixIndex b c d e g h))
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
  have hinner_int (p : Fin (k + 7)) :
      Integrable
        (fun y : Fin m → ℝ =>
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
        (_root_.gaussianPi m) := by
    exact (hpoly_mem (k + 6) (Fin.removeNth p I)).integrable_mul htarget6_mem
  have houter_int (p : Fin (k + 7)) :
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
        ∑ p : Fin (k + 7), A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)) := by
    funext y
    rw [gradient_hermiteTensorEntry_restrict]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hfirst := integral_hermiteTensorEntry_restrict_mul_seven_pair_gaussianIBP
    (A := A) (I := I) (a := a) (b := b) (c := c) (d := d) (e := e)
      (g := g) (h := h)
  calc
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetSevenIndex a b c d e g h)
          ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ =>
            hermiteTensorEntry (embed A z) I) y a * G y
          ∂(_root_.gaussianPi m) := by
      simpa [G] using hfirst
    _ = ∫ y : Fin m → ℝ,
        ∑ p : Fin (k + 7), A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
          ∂(_root_.gaussianPi m) := by
      rw [hpoint]
    _ = ∑ p : Fin (k + 7),
        ∫ y : Fin m → ℝ,
          A a (I p) *
            (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
            ∂(_root_.gaussianPi m) := by
      rw [integral_finsetSum]
      intro p hp
      exact houter_int p
    _ = ∑ p : Fin (k + 7), A a (I p) *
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
      have hsix :=
        integral_hermiteTensorEntry_restrict_mul_six_pair_eq_integral_sixth_contraction
          (A := A) (I := Fin.removeNth p I) (a := b) (b := c) (c := d)
          (d := e) (e := g) (g := h)
      change (∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) *
            hermiteTensorEntry y (targetSixIndex b c d e g h)
            ∂(_root_.gaussianPi m)) = _
      exact hsix

set_option maxHeartbeats 7000000 in
lemma barycenter_seven_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (a b c d e g h : Fin m) :
    barycenter 7
        (mvEval (restrictPoly A (levelTruncMv (n := n) (k + 7) f)))
        (targetSevenIndex a b c d e g h) =
      (Nat.factorial (k + 7) : ℝ)⁻¹ *
        ∑ I : Fin (k + 7) → Fin n, barycenter (k + 7) f I *
          (∑ p : Fin (k + 7), A a (I p) *
            (∑ q : Fin (k + 6), A b ((Fin.removeNth p I) q) *
              (∑ r : Fin (k + 5),
                A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                  (∑ t : Fin (k + 4),
                    A d ((Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))) t) *
                      (∑ u : Fin (k + 3),
                        A e ((Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I)))) u) *
                          (∑ v : Fin (k + 2),
                            A g ((Fin.removeNth u
                              (Fin.removeNth t
                                (Fin.removeNth r
                                  (Fin.removeNth q (Fin.removeNth p I))))) v) *
                              (∑ w : Fin (k + 1),
                                A h ((Fin.removeNth v
                                  (Fin.removeNth u
                                    (Fin.removeNth t
                                      (Fin.removeNth r
                                        (Fin.removeNth q
                                          (Fin.removeNth p I)))))) w) *
                                  (∫ y : Fin m → ℝ,
                                    hermiteTensorEntry (embed A y)
                                      (Fin.removeNth w
                                        (Fin.removeNth v
                                          (Fin.removeNth u
                                            (Fin.removeNth t
                                              (Fin.removeNth r
                                                (Fin.removeNth q
                                                  (Fin.removeNth p I)))))))
                                    ∂(_root_.gaussianPi m))))))))) := by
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
        mvEval (restrictPoly A (levelTruncMv (n := n) (k + 7) f)) y *
          hermiteTensorEntry y (targetSevenIndex a b c d e g h)) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial (k + 7) : ℝ)⁻¹ *
          ∑ I : Fin (k + 7) → Fin n, barycenter (k + 7) f I *
            (hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (targetSevenIndex a b c d e g h))) := by
    funext y
    rw [← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
    change mvEval (tensorPolyOfBarycenter (barycenter (k + 7) f))
        (embed A y) * hermiteTensorEntry y (targetSevenIndex a b c d e g h) = _
    rw [mvEval_tensorPolyOfBarycenter, mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial (k + 7) : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    ring
  rw [barycenter, hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp_rw [integral_hermiteTensorEntry_restrict_mul_seven_pair_eq_integral_seventh_contraction]
  · intro I hI
    have hprod :
        Integrable
          (fun y : Fin m → ℝ =>
            hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (targetSevenIndex a b c d e g h))
          (_root_.gaussianPi m) := by
      have hprod0 :=
        (hpoly_mem (k + 7) I).integrable_mul
          (hermiteMulti_memLp_two_gaussianPi (n := m)
            (multIdx (targetSevenIndex a b c d e g h)))
      apply hprod0.congr
      filter_upwards [] with y
      simp [Pi.mul_apply, hermiteTensorEntry]
    simpa [hermiteTensorEntry, mul_assoc] using
      hprod.const_mul (barycenter (k + 7) f I)

set_option maxHeartbeats 7000000 in
lemma barycenter_seven_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (a b c d e g h : Fin m) :
    barycenter 7
        (mvEval (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 9) f)))
        (targetSevenIndex a b c d e g h) =
      (Nat.factorial (2 * s + 9) : ℝ)⁻¹ *
        ∑ I : Fin (2 * s + 9) → Fin n, barycenter (2 * s + 9) f I *
          (∑ p : Fin (2 * s + 9), A a (I p) *
            (∑ q : Fin (2 * s + 8), A b ((Fin.removeNth p I) q) *
              (∑ r : Fin (2 * s + 7),
                A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                  (∑ t : Fin (2 * s + 6),
                    A d ((Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))) t) *
                      (∑ u : Fin (2 * s + 5),
                        A e ((Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I)))) u) *
                          (∑ v : Fin (2 * s + 4),
                            A g ((Fin.removeNth u
                              (Fin.removeNth t
                                (Fin.removeNth r
                                  (Fin.removeNth q (Fin.removeNth p I))))) v) *
                              (∑ w : Fin (2 * s + 3),
                                A h ((Fin.removeNth v
                                  (Fin.removeNth u
                                    (Fin.removeNth t
                                      (Fin.removeNth r
                                        (Fin.removeNth q
                                          (Fin.removeNth p I)))))) w) *
                                  (normalEvenHermiteCoeff (s + 1) *
                                    ∏ j : Fin (2 * s + 2), θ
                                      ((Fin.removeNth w
                                        (Fin.removeNth v
                                          (Fin.removeNth u
                                            (Fin.removeNth t
                                              (Fin.removeNth r
                                                (Fin.removeNth q
                                                  (Fin.removeNth p I))))))) j))))))))) := by
  have hnormal (J : Fin (2 * s + 2) → Fin n) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) J
          ∂(_root_.gaussianPi m) =
        normalEvenHermiteCoeff (s + 1) * ∏ j : Fin (2 * s + 2), θ (J j) := by
    simpa only [Nat.mul_succ] using
      (integral_hermiteTensorEntry_even_of_normal
        hmn A hA hθ hAθ (s + 1) J)
  have h := barycenter_seven_restrictPoly_levelTruncMv_of_contraction
    (A := A) (f := f) (k := 2 * s + 2)
    (a := a) (b := b) (c := c) (d := d) (e := e) (g := g) (h := h)
  simp_rw [hnormal] at h
  convert h using 1

set_option maxHeartbeats 7000000 in
lemma norm_sq_levelProjL2_seven_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 7
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (k + 7) f)))‖ ^ 2 =
      (Nat.factorial 7 : ℝ)⁻¹ *
        ∑ J : Fin 7 → Fin m,
          ((Nat.factorial (k + 7) : ℝ)⁻¹ *
            ∑ I : Fin (k + 7) → Fin n, barycenter (k + 7) f I *
              (∑ p : Fin (k + 7), A (J 0) (I p) *
                (∑ q : Fin (k + 6), A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin (k + 5),
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (∑ t : Fin (k + 4),
                        A (J 3) ((Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I))) t) *
                          (∑ u : Fin (k + 3),
                            A (J 4) ((Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q (Fin.removeNth p I)))) u) *
                              (∑ v : Fin (k + 2),
                                A (J 5) ((Fin.removeNth u
                                  (Fin.removeNth t
                                    (Fin.removeNth r
                                      (Fin.removeNth q (Fin.removeNth p I))))) v) *
                                  (∑ w : Fin (k + 1),
                                    A (J 6) ((Fin.removeNth v
                                      (Fin.removeNth u
                                        (Fin.removeNth t
                                          (Fin.removeNth r
                                            (Fin.removeNth q
                                              (Fin.removeNth p I)))))) w) *
                                      (∫ y : Fin m → ℝ,
                                        hermiteTensorEntry (embed A y)
                                          (Fin.removeNth w
                                            (Fin.removeNth v
                                              (Fin.removeNth u
                                                (Fin.removeNth t
                                                  (Fin.removeNth r
                                                    (Fin.removeNth q
                                                      (Fin.removeNth p I)))))))
                                        ∂(_root_.gaussianPi m)))))))))) ^ 2 := by
  classical
  let p : MvPolynomial (Fin m) ℝ :=
    restrictPoly A (levelTruncMv (n := n) (k + 7) f)
  have hparse := hsNormSqBarycenter_eq_factorial_mul_levelProj
    (n := m) 7 (mvEval p) (memLp_mvEval p)
  change ‖levelProjL2 (n := m) 7
      ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 = _
  calc
    ‖levelProjL2 (n := m) 7
        ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 =
        (Nat.factorial 7 : ℝ)⁻¹ * hsNormSqBarycenter 7 (mvEval p) := by
      rw [hparse]
      field_simp
    _ = (Nat.factorial 7 : ℝ)⁻¹ *
        ∑ J : Fin 7 → Fin m, (barycenter 7 (mvEval p) J) ^ 2 := by
      rfl
    _ = _ := by
      apply congrArg (fun z : ℝ => (Nat.factorial 7 : ℝ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro J hJ
      have hJidx :
          targetSevenIndex (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) (J 6) = J := by
        funext j
        fin_cases j <;> rfl
      have hcoeff := barycenter_seven_restrictPoly_levelTruncMv_of_contraction
        (A := A) (f := f) (k := k)
        (a := J 0) (b := J 1) (c := J 2) (d := J 3) (e := J 4)
        (g := J 5) (h := J 6)
      have hcoeff_sq := congrArg (fun z : ℝ => z ^ 2) hcoeff
      simpa [p, hJidx] using hcoeff_sq

set_option maxHeartbeats 7000000 in
/-- For a co-isometry `A` with unit normal `θ`, the squared level-7 norm of the restriction of
the level-`(2 * s + 9)` Hermite part of `f`, written as the explicit seven-fold slot sum with the
residual factor `normalEvenHermiteCoeff (s + 1) · ∏ θ`. -/
lemma norm_sq_levelProjL2_seven_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 7
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 9) f)))‖ ^ 2 =
      (Nat.factorial 7 : ℝ)⁻¹ *
        ∑ J : Fin 7 → Fin m,
          ((Nat.factorial (2 * s + 9) : ℝ)⁻¹ *
            ∑ I : Fin (2 * s + 9) → Fin n, barycenter (2 * s + 9) f I *
              (∑ p : Fin (2 * s + 9), A (J 0) (I p) *
                (∑ q : Fin (2 * s + 8), A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin (2 * s + 7),
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (∑ t : Fin (2 * s + 6),
                        A (J 3) ((Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I))) t) *
                          (∑ u : Fin (2 * s + 5),
                            A (J 4) ((Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q (Fin.removeNth p I)))) u) *
                              (∑ v : Fin (2 * s + 4),
                                A (J 5) ((Fin.removeNth u
                                  (Fin.removeNth t
                                    (Fin.removeNth r
                                      (Fin.removeNth q (Fin.removeNth p I))))) v) *
                                  (∑ w : Fin (2 * s + 3),
                                    A (J 6) ((Fin.removeNth v
                                      (Fin.removeNth u
                                        (Fin.removeNth t
                                          (Fin.removeNth r
                                            (Fin.removeNth q
                                              (Fin.removeNth p I)))))) w) *
                                      (normalEvenHermiteCoeff (s + 1) *
                                        ∏ j : Fin (2 * s + 2), θ
                                          ((Fin.removeNth w
                                            (Fin.removeNth v
                                              (Fin.removeNth u
                                                (Fin.removeNth t
                                                  (Fin.removeNth r
                                                    (Fin.removeNth q
                                                      (Fin.removeNth p I))))))) j)))))))))) ^ 2 := by
  have hnormal (J : Fin (2 * s + 2) → Fin n) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) J
          ∂(_root_.gaussianPi m) =
        normalEvenHermiteCoeff (s + 1) * ∏ j : Fin (2 * s + 2), θ (J j) := by
    simpa only [Nat.mul_succ] using
      (integral_hermiteTensorEntry_even_of_normal
        hmn A hA hθ hAθ (s + 1) J)
  have h := norm_sq_levelProjL2_seven_restrictPoly_levelTruncMv_of_contraction
    (A := A) (f := f) (k := 2 * s + 2)
  simp_rw [hnormal] at h
  convert h using 1

end
end UniqueGames.EldanMoshkovitz
