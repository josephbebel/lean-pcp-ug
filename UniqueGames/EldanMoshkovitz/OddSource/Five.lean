import UniqueGames.EldanMoshkovitz.EvenSource.Four

/-!
# Target-level-five contraction, source level `2*s+7`

Part of the lower-leakage calculation of Eldan–Moshkovitz (ECCC TR20-093, §6) for source level
`2 * s + 7` and target level five. Five ordered Gaussian integrations by parts express the
target-five coefficient of the restriction of `f` to a frame `A` as a five-fold slot sum over the
source tuple, with a residual Hermite integral of level `2 * s + 2`. For a co-isometry with unit
normal `θ` that residual integral is `normalEvenHermiteCoeff (s + 1)` times a product of
coordinates of `θ`.

The second half reindexes the five-fold slot sum: summing over five insertion positions and a
residual tuple `R` instead of over the source tuple and its removed slots
(`oddFivePathAggregate_eq_inserted`), and then moving the inserted entries to the front
(`oddFivePathAggregate_barycenter_eq_canonical`).
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The target tuple `(a, b, c, d, e)` of length five. -/
def targetFiveIndex {m : ℕ} (a b c d e : Fin m) : Fin 5 → Fin m :=
  Fin.cases a (fun j : Fin 4 =>
    Fin.cases b (fun j : Fin 3 =>
      Fin.cases c (fun j : Fin 2 =>
        Fin.cases d (fun _ : Fin 1 => e) j) j) j)

lemma hermiteTensorEntry_five_eq_targetFour_mul_coord_sub
    {m : ℕ} (y : Fin m → ℝ) (a b c d e : Fin m) :
    hermiteTensorEntry y (targetFiveIndex a b c d e) =
      y a * hermiteTensorEntry y (targetFourIndex b c d e) -
        (if a = b then 1 else 0) * hermiteTensorEntry y (targetThreeIndex c d e) -
        (if a = c then 1 else 0) * hermiteTensorEntry y (targetThreeIndex b d e) -
        (if a = d then 1 else 0) * hermiteTensorEntry y (targetThreeIndex b c e) -
        (if a = e then 1 else 0) * hermiteTensorEntry y (targetThreeIndex b c d) := by
  rw [hermiteTensorEntry_five_rec_source]
  have hzero : targetFiveIndex a b c d e 0 = a := by rfl
  have htail : Fin.tail (targetFiveIndex a b c d e) =
      targetFourIndex b c d e := by
    funext j
    fin_cases j <;> rfl
  have hremove0 : Fin.removeNth 0 (Fin.tail (targetFiveIndex a b c d e)) =
      targetThreeIndex c d e := by
    funext j
    fin_cases j <;> rfl
  have hremove1 : Fin.removeNth 1 (Fin.tail (targetFiveIndex a b c d e)) =
      targetThreeIndex b d e := by
    funext j
    fin_cases j <;> rfl
  have hremove2 : Fin.removeNth 2 (Fin.tail (targetFiveIndex a b c d e)) =
      targetThreeIndex b c e := by
    funext j
    fin_cases j <;> rfl
  have hremove3 : Fin.removeNth 3 (Fin.tail (targetFiveIndex a b c d e)) =
      targetThreeIndex b c d := by
    funext j
    fin_cases j <;> rfl
  rw [hzero]
  simp only [Fin.sum_univ_four]
  rw [hremove0, hremove1, hremove2, hremove3, htail]
  have hT1 : targetFourIndex b c d e 1 = c := by rfl
  have hT2 : targetFourIndex b c d e 2 = d := by rfl
  have hT3 : targetFourIndex b c d e 3 = e := by rfl
  rw [hT1, hT2, hT3]
  simp [targetFourIndex, eq_comm]
  ring_nf

lemma gradient_targetFourIndex
    {m : ℕ} (y : Fin m → ℝ) (a b c d e : Fin m) :
    gradient' (fun z : Fin m → ℝ =>
      hermiteTensorEntry z (targetFourIndex b c d e)) y a =
      (if a = b then 1 else 0) * hermiteTensorEntry y (targetThreeIndex c d e) +
      (if a = c then 1 else 0) * hermiteTensorEntry y (targetThreeIndex b d e) +
      (if a = d then 1 else 0) * hermiteTensorEntry y (targetThreeIndex b c e) +
      (if a = e then 1 else 0) * hermiteTensorEntry y (targetThreeIndex b c d) := by
  have h := gradient_hermiteTensorEntry_restrict
    (A := (1 : Matrix (Fin m) (Fin m) ℝ))
    (I := targetFourIndex b c d e) a y
  have hIdfun : (fun z : Fin m → ℝ =>
      embed (1 : Matrix (Fin m) (Fin m) ℝ) z) = (fun z => z) := by
    funext z
    funext i
    simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.one_apply]
  have h0 : targetFourIndex b c d e 0 = b := by rfl
  have h1 : targetFourIndex b c d e 1 = c := by rfl
  have h2 : targetFourIndex b c d e 2 = d := by rfl
  have h3 : targetFourIndex b c d e 3 = e := by rfl
  have hr0 : Fin.removeNth 0 (targetFourIndex b c d e) =
      targetThreeIndex c d e := by
    funext j
    fin_cases j <;> rfl
  have hrtail : Fin.tail (targetFourIndex b c d e) =
      targetThreeIndex c d e := by
    funext j
    fin_cases j <;> rfl
  have hr1 : Fin.removeNth 1 (targetFourIndex b c d e) =
      targetThreeIndex b d e := by
    funext j
    fin_cases j <;> rfl
  have hr2 : Fin.removeNth 2 (targetFourIndex b c d e) =
      targetThreeIndex b c e := by
    funext j
    fin_cases j <;> rfl
  have hr3 : Fin.removeNth 3 (targetFourIndex b c d e) =
      targetThreeIndex b c d := by
    funext j
    fin_cases j <;> rfl
  have hfun : (fun z : Fin m → ℝ =>
      hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z)
        (targetFourIndex b c d e)) =
      (fun z : Fin m → ℝ => hermiteTensorEntry z (targetFourIndex b c d e)) := by
    funext z
    exact congrArg (fun v => hermiteTensorEntry v (targetFourIndex b c d e))
      (congrFun hIdfun z)
  rw [hfun] at h
  have hId : embed (1 : Matrix (Fin m) (Fin m) ℝ) y = y := congrFun hIdfun y
  rw [hId] at h
  rw [Fin.sum_univ_four] at h
  simp [Matrix.one_apply] at h
  rw [h0, h1, h2, h3, hrtail, hr1, hr2, hr3] at h
  simpa [targetFourIndex, targetThreeIndex, eq_comm] using h.symm

set_option maxHeartbeats 10000000 in
lemma integral_hermiteTensorEntry_restrict_mul_five_pair_gaussianIBP
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 5) → Fin n) (a b c d e : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetFiveIndex a b c d e)
          ∂(_root_.gaussianPi m) =
      ∫ y : Fin m → ℝ,
        gradient' (fun z : Fin m → ℝ =>
          hermiteTensorEntry (embed A z) I) y a *
            hermiteTensorEntry y (targetFourIndex b c d e)
          ∂(_root_.gaussianPi m) := by
  classical
  let F : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry (embed A z) I
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFourIndex b c d e)
  let H5 : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFiveIndex a b c d e)
  let H3cde : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetThreeIndex c d e)
  let H3bde : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetThreeIndex b d e)
  let H3bce : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetThreeIndex b c e)
  let H3bcd : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetThreeIndex b c d)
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
  have hentry_fun {q : ℕ} (J : Fin (q + 1) → Fin m) :
      (fun z : Fin m → ℝ =>
        hermiteTensorEntry (embed (1 : Matrix (Fin m) (Fin m) ℝ) z) J) =
        (fun z : Fin m → ℝ => hermiteTensorEntry z J) := by
    funext z
    exact congrArg (fun v => hermiteTensorEntry v J) (congrFun hIdfun z)
  have hentry_cont {q : ℕ} (J : Fin (q + 1) → Fin m) :
      ContDiff ℝ 2 (fun z : Fin m → ℝ => hermiteTensorEntry z J) := by
    have h := contDiff_hermiteTensorEntry_restrict
      (A := (1 : Matrix (Fin m) (Fin m) ℝ)) (I := J)
    rw [hentry_fun J] at h
    exact h
  have hentry_bound {q : ℕ} (J : Fin (q + 1) → Fin m) :
      ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
        ∀ z : Fin m → ℝ,
          ‖hermiteTensorEntry z J‖ ≤ C * (1 + ‖z‖ ^ p) := by
    obtain ⟨C, p, hC, hbound⟩ :=
      hermiteTensorEntry_restrict_polynomial_growth
        (A := (1 : Matrix (Fin m) (Fin m) ℝ)) (I := J)
    refine ⟨C, (p : ℝ), hC, by positivity, ?_⟩
    intro z
    have hpoint := congrFun (hentry_fun J) z
    have h := hbound z
    rw [hpoint] at h
    simpa [Real.rpow_natCast] using h
  have hentry_deriv_bound {q : ℕ} (J : Fin (q + 1) → Fin m) :
      ∃ C p : ℝ, 0 < C ∧ 0 ≤ p ∧
        ∀ z : Fin m → ℝ,
          ‖fderiv ℝ (fun w : Fin m → ℝ => hermiteTensorEntry w J) z‖ ≤
            C * (1 + ‖z‖ ^ p) := by
    obtain ⟨C, p, hC, hbound⟩ :=
      hermiteTensorEntry_restrict_fderiv_polynomial_growth
        (A := (1 : Matrix (Fin m) (Fin m) ℝ)) (I := J)
    refine ⟨C, (p : ℝ), hC, by positivity, ?_⟩
    intro z
    have h := hbound z
    rw [hentry_fun J] at h
    simpa [Real.rpow_natCast] using h
  have hG_cont : ContDiff ℝ 2 G := by
    simpa [G] using hentry_cont (q := 3) (targetFourIndex b c d e)
  obtain ⟨CG, pG, hCG, hpG, hG_bound⟩ :=
    hentry_bound (q := 3) (targetFourIndex b c d e)
  have hG_deriv_bound : ∃ CGd pGd : ℝ, 0 < CGd ∧ 0 ≤ pGd ∧
      ∀ z : Fin m → ℝ,
        ‖fderiv ℝ G z‖ ≤ CGd * (1 + ‖z‖ ^ pGd) := by
    obtain ⟨CGd, pGd, hCGd, hpGd, hbound⟩ :=
      hentry_deriv_bound (q := 3) (targetFourIndex b c d e)
    refine ⟨CGd, pGd, hCGd, hpGd, ?_⟩
    intro z
    simpa [G] using hbound z
  obtain ⟨CGd, pGd, hCGd, hpGd, hG_deriv_bound⟩ := hG_deriv_bound
  have hH5_cont : ContDiff ℝ 2 H5 := by
    simpa [H5] using hentry_cont (q := 4) (targetFiveIndex a b c d e)
  obtain ⟨C5, p5, hC5, hp5, hH5_bound⟩ :=
    hentry_bound (q := 4) (targetFiveIndex a b c d e)
  have hH3cde_cont : ContDiff ℝ 2 H3cde := by
    simpa [H3cde] using hentry_cont (q := 2) (targetThreeIndex c d e)
  obtain ⟨C3cde, p3cde, hC3cde, hp3cde, hH3cde_bound⟩ :=
    hentry_bound (q := 2) (targetThreeIndex c d e)
  have hH3bde_cont : ContDiff ℝ 2 H3bde := by
    simpa [H3bde] using hentry_cont (q := 2) (targetThreeIndex b d e)
  obtain ⟨C3bde, p3bde, hC3bde, hp3bde, hH3bde_bound⟩ :=
    hentry_bound (q := 2) (targetThreeIndex b d e)
  have hH3bce_cont : ContDiff ℝ 2 H3bce := by
    simpa [H3bce] using hentry_cont (q := 2) (targetThreeIndex b c e)
  obtain ⟨C3bce, p3bce, hC3bce, hp3bce, hH3bce_bound⟩ :=
    hentry_bound (q := 2) (targetThreeIndex b c e)
  have hH3bcd_cont : ContDiff ℝ 2 H3bcd := by
    simpa [H3bcd] using hentry_cont (q := 2) (targetThreeIndex b c d)
  obtain ⟨C3bcd, p3bcd, hC3bcd, hp3bcd, hH3bcd_bound⟩ :=
    hentry_bound (q := 2) (targetThreeIndex b c d)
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
  let δae : ℝ := if a = e then 1 else 0
  have hrec (z : Fin m → ℝ) :
      H5 z = z a * G z - δab * H3cde z - δac * H3bde z -
        δad * H3bce z - δae * H3bcd z := by
    simpa [H5, G, H3cde, H3bde, H3bce, H3bcd, δab, δac, δad, δae] using
      hermiteTensorEntry_five_eq_targetFour_mul_coord_sub z a b c d e
  have hgradG (z : Fin m → ℝ) :
      gradient' G z a = δab * H3cde z + δac * H3bde z +
        δad * H3bce z + δae * H3bcd z := by
    simpa [G, H3cde, H3bde, H3bce, H3bcd, δab, δac, δad, δae] using
      gradient_targetFourIndex z a b c d e
  have hF5_bound : ∀ z : Fin m → ℝ,
      ‖F z * H5 z‖ ≤ 4 * CF * C5 *
        (1 + ‖z‖ ^ ((pF : ℝ) + p5)) := by
    exact hproduct_bound hCF (by positivity) hC5 (by positivity)
      hF_bound (by simpa [H5] using hH5_bound)
  have hF3cde_bound : ∀ z : Fin m → ℝ,
      ‖F z * H3cde z‖ ≤ 4 * CF * C3cde *
        (1 + ‖z‖ ^ ((pF : ℝ) + p3cde)) := by
    exact hproduct_bound hCF (by positivity) hC3cde (by positivity)
      hF_bound (by simpa [H3cde] using hH3cde_bound)
  have hF3bde_bound : ∀ z : Fin m → ℝ,
      ‖F z * H3bde z‖ ≤ 4 * CF * C3bde *
        (1 + ‖z‖ ^ ((pF : ℝ) + p3bde)) := by
    exact hproduct_bound hCF (by positivity) hC3bde (by positivity)
      hF_bound (by simpa [H3bde] using hH3bde_bound)
  have hF3bce_bound : ∀ z : Fin m → ℝ,
      ‖F z * H3bce z‖ ≤ 4 * CF * C3bce *
        (1 + ‖z‖ ^ ((pF : ℝ) + p3bce)) := by
    exact hproduct_bound hCF (by positivity) hC3bce (by positivity)
      hF_bound (by simpa [H3bce] using hH3bce_bound)
  have hF3bcd_bound : ∀ z : Fin m → ℝ,
      ‖F z * H3bcd z‖ ≤ 4 * CF * C3bcd *
        (1 + ‖z‖ ^ ((pF : ℝ) + p3bcd)) := by
    exact hproduct_bound hCF (by positivity) hC3bcd (by positivity)
      hF_bound (by simpa [H3bcd] using hH3bcd_bound)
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
  have hF5_int : Integrable (fun z => F z * H5 z)
      (_root_.gaussianPi m) :=
    integrable_of_bound (hF_cont.continuous.mul hH5_cont.continuous)
      (by positivity) (by positivity) hF5_bound
  have hF3cde_int : Integrable (fun z => F z * H3cde z)
      (_root_.gaussianPi m) :=
    integrable_of_bound (hF_cont.continuous.mul hH3cde_cont.continuous)
      (by positivity) (by positivity) hF3cde_bound
  have hF3bde_int : Integrable (fun z => F z * H3bde z)
      (_root_.gaussianPi m) :=
    integrable_of_bound (hF_cont.continuous.mul hH3bde_cont.continuous)
      (by positivity) (by positivity) hF3bde_bound
  have hF3bce_int : Integrable (fun z => F z * H3bce z)
      (_root_.gaussianPi m) :=
    integrable_of_bound (hF_cont.continuous.mul hH3bce_cont.continuous)
      (by positivity) (by positivity) hF3bce_bound
  have hF3bcd_int : Integrable (fun z => F z * H3bcd z)
      (_root_.gaussianPi m) :=
    integrable_of_bound (hF_cont.continuous.mul hH3bcd_cont.continuous)
      (by positivity) (by positivity) hF3bcd_bound
  have hmain_int : Integrable (fun z => F z * (z a * G z))
      (_root_.gaussianPi m) :=
    integrable_of_bound
      (hF_cont.continuous.mul ((continuous_apply a).mul hG_cont.continuous))
      (by positivity) (by positivity) hmain_bound
  have hgradF_G_int : Integrable (fun z => gradient' F z a * G z)
      (_root_.gaussianPi m) :=
    integrable_of_bound ((continuous_gradient' F hF_cont a).mul hG_cont.continuous)
      (hCfg a) (hpfg a) hgradF_G_bound
  have hF_gradG_int : Integrable (fun z => F z * gradient' G z a)
      (_root_.gaussianPi m) :=
    integrable_of_bound
      (hF_cont.continuous.mul (continuous_gradient' G hG_cont a))
      (hCgf a) (hpgf a) hF_gradG_bound
  have hδab_int : Integrable (fun z => δab * (F z * H3cde z))
      (_root_.gaussianPi m) := hF3cde_int.const_mul δab
  have hδac_int : Integrable (fun z => δac * (F z * H3bde z))
      (_root_.gaussianPi m) := hF3bde_int.const_mul δac
  have hδad_int : Integrable (fun z => δad * (F z * H3bce z))
      (_root_.gaussianPi m) := hF3bce_int.const_mul δad
  have hδae_int : Integrable (fun z => δae * (F z * H3bcd z))
      (_root_.gaussianPi m) := hF3bcd_int.const_mul δae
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
      _ = _ := by rw [integral_add hgradF_G_int hF_gradG_int]
  have hgradG_expand :
      (∫ z : Fin m → ℝ, F z * gradient' G z a
          ∂(_root_.gaussianPi m)) =
        (∫ z : Fin m → ℝ, δab * (F z * H3cde z)
            ∂(_root_.gaussianPi m)) +
          (∫ z : Fin m → ℝ, δac * (F z * H3bde z)
            ∂(_root_.gaussianPi m)) +
          (∫ z : Fin m → ℝ, δad * (F z * H3bce z)
            ∂(_root_.gaussianPi m)) +
          ∫ z : Fin m → ℝ, δae * (F z * H3bcd z)
            ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ,
          ((δab * (F z * H3cde z) + δac * (F z * H3bde z)) +
            δad * (F z * H3bce z)) + δae * (F z * H3bcd z)
            ∂(_root_.gaussianPi m) := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [hgradG]
              ring
      _ = _ := by
        have h₁ :
            (∫ z : Fin m → ℝ,
                δab * (F z * H3cde z) + δac * (F z * H3bde z)
                ∂(_root_.gaussianPi m)) =
              (∫ z : Fin m → ℝ, δab * (F z * H3cde z)
                  ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δac * (F z * H3bde z)
                  ∂(_root_.gaussianPi m) := by
          simpa only [Pi.add_apply] using integral_add hδab_int hδac_int
        have h₂ :
            (∫ z : Fin m → ℝ,
                (δab * (F z * H3cde z) + δac * (F z * H3bde z)) +
                  δad * (F z * H3bce z)
                ∂(_root_.gaussianPi m)) =
              ((∫ z : Fin m → ℝ, δab * (F z * H3cde z)
                  ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δac * (F z * H3bde z)
                  ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δad * (F z * H3bce z)
                  ∂(_root_.gaussianPi m) := by
          calc
            _ = (∫ z : Fin m → ℝ,
                δab * (F z * H3cde z) + δac * (F z * H3bde z)
                ∂(_root_.gaussianPi m)) +
                ∫ z : Fin m → ℝ, δad * (F z * H3bce z)
                  ∂(_root_.gaussianPi m) := by
              simpa only [Pi.add_apply] using
                integral_add (hδab_int.add hδac_int) hδad_int
            _ = _ := by rw [h₁]
        calc
          _ = (∫ z : Fin m → ℝ,
                (δab * (F z * H3cde z) + δac * (F z * H3bde z)) +
                  δad * (F z * H3bce z)
                ∂(_root_.gaussianPi m)) +
              ∫ z : Fin m → ℝ, δae * (F z * H3bcd z)
                ∂(_root_.gaussianPi m) := by
            simpa only [Pi.add_apply] using
              integral_add ((hδab_int.add hδac_int).add hδad_int) hδae_int
          _ = _ := by rw [h₂]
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
  have hfive_expand :
      (∫ z : Fin m → ℝ, F z * H5 z
          ∂(_root_.gaussianPi m)) =
        (((∫ z : Fin m → ℝ, F z * (z a * G z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δab * (F z * H3cde z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δac * (F z * H3bde z)
            ∂(_root_.gaussianPi m)) -
          ∫ z : Fin m → ℝ, δad * (F z * H3bce z)
            ∂(_root_.gaussianPi m) -
          ∫ z : Fin m → ℝ, δae * (F z * H3bcd z)
            ∂(_root_.gaussianPi m) := by
    calc
      _ = ∫ z : Fin m → ℝ,
          (((F z * (z a * G z) - δab * (F z * H3cde z)) -
            δac * (F z * H3bde z)) - δad * (F z * H3bce z)) -
              δae * (F z * H3bcd z)
            ∂(_root_.gaussianPi m) := by
              apply integral_congr_ae
              filter_upwards [] with z
              rw [hrec]
              ring
      _ = _ := by
        have h₁ :
            (∫ z : Fin m → ℝ,
                F z * (z a * G z) - δab * (F z * H3cde z)
                ∂(_root_.gaussianPi m)) =
              (∫ z : Fin m → ℝ, F z * (z a * G z)
                  ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δab * (F z * H3cde z)
                  ∂(_root_.gaussianPi m) := by
          simpa only [Pi.sub_apply] using integral_sub hmain_int hδab_int
        have h₂ :
            (∫ z : Fin m → ℝ,
                (F z * (z a * G z) - δab * (F z * H3cde z)) -
                  δac * (F z * H3bde z)
                ∂(_root_.gaussianPi m)) =
              ((∫ z : Fin m → ℝ, F z * (z a * G z)
                  ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δab * (F z * H3cde z)
                  ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δac * (F z * H3bde z)
                  ∂(_root_.gaussianPi m) := by
          calc
            _ = (∫ z : Fin m → ℝ,
                F z * (z a * G z) - δab * (F z * H3cde z)
                ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δac * (F z * H3bde z)
                  ∂(_root_.gaussianPi m) := by
              simpa only [Pi.sub_apply] using
                integral_sub (hmain_int.sub hδab_int) hδac_int
            _ = _ := by rw [h₁]
        have h₃ :
            (∫ z : Fin m → ℝ,
                ((F z * (z a * G z) - δab * (F z * H3cde z)) -
                  δac * (F z * H3bde z)) - δad * (F z * H3bce z)
                ∂(_root_.gaussianPi m)) =
              (((∫ z : Fin m → ℝ, F z * (z a * G z)
                  ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δab * (F z * H3cde z)
                  ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δac * (F z * H3bde z)
                  ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δad * (F z * H3bce z)
                  ∂(_root_.gaussianPi m) := by
          calc
            _ = (∫ z : Fin m → ℝ,
                (F z * (z a * G z) - δab * (F z * H3cde z)) -
                  δac * (F z * H3bde z)
                ∂(_root_.gaussianPi m)) -
                ∫ z : Fin m → ℝ, δad * (F z * H3bce z)
                  ∂(_root_.gaussianPi m) := by
              simpa only [Pi.sub_apply] using
                integral_sub ((hmain_int.sub hδab_int).sub hδac_int)
                  hδad_int
            _ = _ := by rw [h₂]
        calc
          _ = (∫ z : Fin m → ℝ,
                ((F z * (z a * G z) - δab * (F z * H3cde z)) -
                  δac * (F z * H3bde z)) - δad * (F z * H3bce z)
                ∂(_root_.gaussianPi m)) -
              ∫ z : Fin m → ℝ, δae * (F z * H3bcd z)
                ∂(_root_.gaussianPi m) := by
            simpa only [Pi.sub_apply] using
              integral_sub (((hmain_int.sub hδab_int).sub hδac_int).sub hδad_int)
                hδae_int
          _ = _ := by rw [h₃]
  change (∫ z : Fin m → ℝ, F z * H5 z
      ∂(_root_.gaussianPi m)) =
    ∫ z : Fin m → ℝ, gradient' F z a * G z
      ∂(_root_.gaussianPi m)
  rw [hfive_expand, hmain_eq, hgradG_expand]
  ring

set_option maxHeartbeats 7000000 in
/-- The five-fold integration by parts: `∫ H_I(A y) H_{(a,b,c,d,e)}(y) dγ(y)` is the ordered
sum over five removed source slots of the matrix entries `A a (I p) ⋯` times the residual
integral `∫ H_{I'}(A y) dγ(y)` of the remaining tuple `I'`. -/
lemma integral_hermiteTensorEntry_restrict_mul_five_pair_eq_integral_fifth_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin (k + 5) → Fin n) (a b c d e : Fin m) :
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetFiveIndex a b c d e)
          ∂(_root_.gaussianPi m) =
      ∑ p : Fin (k + 5), A a (I p) *
        (∑ q : Fin (k + 4), A b ((Fin.removeNth p I) q) *
          (∑ r : Fin (k + 3),
            A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
              (∑ t : Fin (k + 2),
                A d ((Fin.removeNth r
                  (Fin.removeNth q (Fin.removeNth p I))) t) *
                  (∑ u : Fin (k + 1),
                    A e ((Fin.removeNth t
                      (Fin.removeNth r
                        (Fin.removeNth q (Fin.removeNth p I)))) u) *
                      (∫ y : Fin m → ℝ,
                        hermiteTensorEntry (embed A y)
                          (Fin.removeNth u
                            (Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q (Fin.removeNth p I)))))
                        ∂(_root_.gaussianPi m)))))) := by
  classical
  let G : (Fin m → ℝ) → ℝ :=
    fun z => hermiteTensorEntry z (targetFourIndex b c d e)
  have htarget4_mem : MemLp G 2 (_root_.gaussianPi m) := by
    change MemLp (fun z : Fin m → ℝ =>
      hermiteMulti (multIdx (targetFourIndex b c d e)) z) 2
      (_root_.gaussianPi m)
    exact hermiteMulti_memLp_two_gaussianPi
      (n := m) (multIdx (targetFourIndex b c d e))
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
  have hinner_int (p : Fin (k + 5)) :
      Integrable
        (fun y : Fin m → ℝ =>
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
        (_root_.gaussianPi m) := by
    exact (hpoly_mem (k + 4) (Fin.removeNth p I)).integrable_mul htarget4_mem
  have houter_int (p : Fin (k + 5)) :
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
        ∑ p : Fin (k + 5), A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)) := by
    funext y
    rw [gradient_hermiteTensorEntry_restrict]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hfirst := integral_hermiteTensorEntry_restrict_mul_five_pair_gaussianIBP
    (A := A) (I := I) (a := a) (b := b) (c := c) (d := d) (e := e)
  calc
    ∫ y : Fin m → ℝ,
        hermiteTensorEntry (embed A y) I *
          hermiteTensorEntry y (targetFiveIndex a b c d e)
          ∂(_root_.gaussianPi m) =
        ∫ y : Fin m → ℝ,
          gradient' (fun z : Fin m → ℝ =>
            hermiteTensorEntry (embed A z) I) y a * G y
          ∂(_root_.gaussianPi m) := by
      simpa [G] using hfirst
    _ = ∫ y : Fin m → ℝ,
        ∑ p : Fin (k + 5), A a (I p) *
          (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
          ∂(_root_.gaussianPi m) := by
      rw [hpoint]
    _ = ∑ p : Fin (k + 5),
        ∫ y : Fin m → ℝ,
          A a (I p) *
            (hermiteTensorEntry (embed A y) (Fin.removeNth p I) * G y)
            ∂(_root_.gaussianPi m) := by
      rw [integral_finsetSum]
      intro p hp
      exact houter_int p
    _ = ∑ p : Fin (k + 5), A a (I p) *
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
      have hfour :=
        integral_hermiteTensorEntry_restrict_mul_four_pair_eq_integral_fourth_contraction
          (A := A) (I := Fin.removeNth p I) (a := b) (b := c) (c := d) (d := e)
      change (∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) (Fin.removeNth p I) *
            hermiteTensorEntry y (targetFourIndex b c d e)
            ∂(_root_.gaussianPi m)) = _
      exact hfour

set_option maxHeartbeats 7000000 in
lemma barycenter_five_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (a b c d e : Fin m) :
    barycenter 5
        (mvEval (restrictPoly A (levelTruncMv (n := n) (k + 5) f)))
        (targetFiveIndex a b c d e) =
      (Nat.factorial (k + 5) : ℝ)⁻¹ *
        ∑ I : Fin (k + 5) → Fin n, barycenter (k + 5) f I *
          (∑ p : Fin (k + 5), A a (I p) *
            (∑ q : Fin (k + 4), A b ((Fin.removeNth p I) q) *
              (∑ r : Fin (k + 3),
                A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                  (∑ t : Fin (k + 2),
                    A d ((Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))) t) *
                      (∑ u : Fin (k + 1),
                        A e ((Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I)))) u) *
                          (∫ y : Fin m → ℝ,
                            hermiteTensorEntry (embed A y)
                              (Fin.removeNth u
                                (Fin.removeNth t
                                  (Fin.removeNth r
                                    (Fin.removeNth q (Fin.removeNth p I)))))
                            ∂(_root_.gaussianPi m))))))) := by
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
        mvEval (restrictPoly A (levelTruncMv (n := n) (k + 5) f)) y *
          hermiteTensorEntry y (targetFiveIndex a b c d e)) =
      (fun y : Fin m → ℝ =>
        (Nat.factorial (k + 5) : ℝ)⁻¹ *
          ∑ I : Fin (k + 5) → Fin n, barycenter (k + 5) f I *
            (hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (targetFiveIndex a b c d e))) := by
    funext y
    rw [← tensorPolyOfBarycenter_eq_levelTruncMv f, mvEval_restrictPoly]
    change mvEval (tensorPolyOfBarycenter (barycenter (k + 5) f))
        (embed A y) * hermiteTensorEntry y (targetFiveIndex a b c d e) = _
    rw [mvEval_tensorPolyOfBarycenter, mul_assoc, Finset.sum_mul]
    apply congrArg (fun z : ℝ => (Nat.factorial (k + 5) : ℝ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro I hI
    ring
  rw [barycenter, hpoint, integral_const_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    simp_rw [integral_hermiteTensorEntry_restrict_mul_five_pair_eq_integral_fifth_contraction]
  · intro I hI
    have hprod :
        Integrable
          (fun y : Fin m → ℝ =>
            hermiteTensorEntry (embed A y) I *
              hermiteTensorEntry y (targetFiveIndex a b c d e))
          (_root_.gaussianPi m) := by
      have hprod0 :=
        (hpoly_mem (k + 5) I).integrable_mul
          (hermiteMulti_memLp_two_gaussianPi (n := m)
            (multIdx (targetFiveIndex a b c d e)))
      apply hprod0.congr
      filter_upwards [] with y
      simp [Pi.mul_apply, hermiteTensorEntry]
    simpa [hermiteTensorEntry, mul_assoc] using
      hprod.const_mul (barycenter (k + 5) f I)

set_option maxHeartbeats 7000000 in
lemma norm_sq_levelProjL2_five_restrictPoly_levelTruncMv_of_contraction
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 5
        (mvL2 (restrictPoly A (levelTruncMv (n := n) (k + 5) f)))‖ ^ 2 =
      (Nat.factorial 5 : ℝ)⁻¹ *
        ∑ J : Fin 5 → Fin m,
          ((Nat.factorial (k + 5) : ℝ)⁻¹ *
            ∑ I : Fin (k + 5) → Fin n, barycenter (k + 5) f I *
              (∑ p : Fin (k + 5), A (J 0) (I p) *
                (∑ q : Fin (k + 4), A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin (k + 3),
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (∑ t : Fin (k + 2),
                        A (J 3) ((Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I))) t) *
                          (∑ u : Fin (k + 1),
                            A (J 4) ((Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q (Fin.removeNth p I)))) u) *
                              (∫ y : Fin m → ℝ,
                                hermiteTensorEntry (embed A y)
                                  (Fin.removeNth u
                                    (Fin.removeNth t
                                      (Fin.removeNth r
                                        (Fin.removeNth q
                                          (Fin.removeNth p I)))))
                                ∂(_root_.gaussianPi m)))))))) ^ 2 := by
  classical
  let p : MvPolynomial (Fin m) ℝ :=
    restrictPoly A (levelTruncMv (n := n) (k + 5) f)
  have hparse := hsNormSqBarycenter_eq_factorial_mul_levelProj
    (n := m) 5 (mvEval p) (memLp_mvEval p)
  change ‖levelProjL2 (n := m) 5
      ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 = _
  calc
    ‖levelProjL2 (n := m) 5
        ((memLp_mvEval p).toLp (mvEval p))‖ ^ 2 =
        (Nat.factorial 5 : ℝ)⁻¹ * hsNormSqBarycenter 5 (mvEval p) := by
      rw [hparse]
      field_simp
    _ = (Nat.factorial 5 : ℝ)⁻¹ *
        ∑ J : Fin 5 → Fin m, (barycenter 5 (mvEval p) J) ^ 2 := by
      rfl
    _ = _ := by
      apply congrArg (fun z : ℝ => (Nat.factorial 5 : ℝ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro J hJ
      have hJidx :
          targetFiveIndex (J 0) (J 1) (J 2) (J 3) (J 4) = J := by
        funext j
        fin_cases j <;> rfl
      have hcoeff := barycenter_five_restrictPoly_levelTruncMv_of_contraction
        (A := A) (f := f) (k := k)
        (a := J 0) (b := J 1) (c := J 2) (d := J 3) (e := J 4)
      have hcoeff_sq := congrArg (fun z : ℝ => z ^ 2) hcoeff
      simpa [p, hJidx] using hcoeff_sq

set_option maxHeartbeats 7000000 in
lemma barycenter_five_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (a b c d e : Fin m) :
    barycenter 5
        (mvEval (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 7) f)))
        (targetFiveIndex a b c d e) =
      (Nat.factorial (2 * s + 7) : ℝ)⁻¹ *
        ∑ I : Fin (2 * s + 7) → Fin n, barycenter (2 * s + 7) f I *
          (∑ p : Fin (2 * s + 7), A a (I p) *
            (∑ q : Fin (2 * s + 6), A b ((Fin.removeNth p I) q) *
              (∑ r : Fin (2 * s + 5),
                A c ((Fin.removeNth q (Fin.removeNth p I)) r) *
                  (∑ t : Fin (2 * s + 4),
                    A d ((Fin.removeNth r
                      (Fin.removeNth q (Fin.removeNth p I))) t) *
                      (∑ u : Fin (2 * s + 3),
                        A e ((Fin.removeNth t
                          (Fin.removeNth r
                            (Fin.removeNth q (Fin.removeNth p I)))) u) *
                          (normalEvenHermiteCoeff (s + 1) *
                            ∏ j : Fin (2 * s + 2), θ
                              ((Fin.removeNth u
                                (Fin.removeNth t
                                  (Fin.removeNth r
                                    (Fin.removeNth q
                                      (Fin.removeNth p I))))) j))))))) := by
  have hnormal (J : Fin (2 * s + 2) → Fin n) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) J
          ∂(_root_.gaussianPi m) =
        normalEvenHermiteCoeff (s + 1) * ∏ j : Fin (2 * s + 2), θ (J j) := by
    simpa only [Nat.mul_succ] using
      (integral_hermiteTensorEntry_even_of_normal
        hmn A hA hθ hAθ (s + 1) J)
  have h := barycenter_five_restrictPoly_levelTruncMv_of_contraction
    (A := A) (f := f) (k := 2 * s + 2)
    (a := a) (b := b) (c := c) (d := d) (e := e)
  simp_rw [hnormal] at h
  convert h using 1

set_option maxHeartbeats 7000000 in
/-- For a co-isometry `A` with unit normal `θ`, the squared level-5 norm of the restriction of
the level-`(2 * s + 7)` Hermite part of `f`, written as the explicit five-fold slot sum with the
residual factor `normalEvenHermiteCoeff (s + 1) · ∏ θ`. -/
lemma norm_sq_levelProjL2_five_restrictPoly_levelTruncMv_even_of_normal
    {m n s : ℕ} (hmn : m + 1 = n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : IsCoIsometry A)
    {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) :
    ‖levelProjL2 (n := m) 5
        (mvL2 (restrictPoly A
          (levelTruncMv (n := n) (2 * s + 7) f)))‖ ^ 2 =
      (Nat.factorial 5 : ℝ)⁻¹ *
        ∑ J : Fin 5 → Fin m,
          ((Nat.factorial (2 * s + 7) : ℝ)⁻¹ *
            ∑ I : Fin (2 * s + 7) → Fin n, barycenter (2 * s + 7) f I *
              (∑ p : Fin (2 * s + 7), A (J 0) (I p) *
                (∑ q : Fin (2 * s + 6), A (J 1) ((Fin.removeNth p I) q) *
                  (∑ r : Fin (2 * s + 5),
                    A (J 2) ((Fin.removeNth q (Fin.removeNth p I)) r) *
                      (∑ t : Fin (2 * s + 4),
                        A (J 3) ((Fin.removeNth r
                          (Fin.removeNth q (Fin.removeNth p I))) t) *
                          (∑ u : Fin (2 * s + 3),
                            A (J 4) ((Fin.removeNth t
                              (Fin.removeNth r
                                (Fin.removeNth q (Fin.removeNth p I)))) u) *
                              (normalEvenHermiteCoeff (s + 1) *
                                ∏ j : Fin (2 * s + 2), θ
                                  ((Fin.removeNth u
                                    (Fin.removeNth t
                                      (Fin.removeNth r
                                        (Fin.removeNth q
                                          (Fin.removeNth p I))))) j)))))))) ^ 2 := by
  have hnormal (J : Fin (2 * s + 2) → Fin n) :
      ∫ y : Fin m → ℝ,
          hermiteTensorEntry (embed A y) J
          ∂(_root_.gaussianPi m) =
        normalEvenHermiteCoeff (s + 1) * ∏ j : Fin (2 * s + 2), θ (J j) := by
    simpa only [Nat.mul_succ] using
      (integral_hermiteTensorEntry_even_of_normal
        hmn A hA hθ hAθ (s + 1) J)
  have h := norm_sq_levelProjL2_five_restrictPoly_levelTruncMv_of_contraction
    (A := A) (f := f) (k := 2 * s + 2)
  simp_rw [hnormal] at h
  convert h using 1

/-! ## The five-slot reindex

The slot sum over a source tuple `I` and removed slots `p, q, r, t, u`, restricted to those terms
whose removed entries form the target tuple `K`, is rewritten as a sum over the five insertion
positions and the residual tuple `R`. -/

/-- The five entries of `I` removed at slots `p, q, r, t, u` (each slot indexing the tuple left
after the previous removals), as a tuple of length five. -/
def oddFivePathIndex {n s : ℕ}
    (I : Fin (2 * s + 7) → Fin n) (p : Fin (2 * s + 7))
    (q : Fin (2 * s + 6)) (r : Fin (2 * s + 5))
    (t : Fin (2 * s + 4)) (u : Fin (2 * s + 3)) :
    Fin 5 → Fin n :=
  Fin.cases (I p) (fun j : Fin 4 =>
    Fin.cases ((Fin.removeNth p I) q) (fun j : Fin 3 =>
      Fin.cases ((Fin.removeNth q (Fin.removeNth p I)) r) (fun j : Fin 2 =>
        Fin.cases ((Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t)
          (fun _ : Fin 1 =>
            (Fin.removeNth t
              (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u) j) j) j)

/-- The residual tuple of length `2 * s + 2` left after removing slots `p, q, r, t, u` from `I`. -/
def oddFiveResidualIndex {n s : ℕ}
    (I : Fin (2 * s + 7) → Fin n) (p : Fin (2 * s + 7))
    (q : Fin (2 * s + 6)) (r : Fin (2 * s + 5))
    (t : Fin (2 * s + 4)) (u : Fin (2 * s + 3)) :
    Fin (2 * s + 2) → Fin n :=
  Fin.removeNth u
    (Fin.removeNth t
      (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))))

/-- The five-slot aggregate at a target tuple `K`: the sum over source tuples `I` and slots
`p, q, r, t, u` with removed entries `K` of `b I`, the normal coefficient
`normalEvenHermiteCoeff (s + 1)`, and `evenPairProductOfProjTwo pm` at the residual tuple. -/
def oddFivePathAggregate {n s : ℕ}
    (b : (Fin (2 * s + 7) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 5 → Fin n) : ℝ :=
  ∑ I : Fin (2 * s + 7) → Fin n, ∑ p : Fin (2 * s + 7),
    ∑ q : Fin (2 * s + 6), ∑ r : Fin (2 * s + 5),
      ∑ t : Fin (2 * s + 4), ∑ u : Fin (2 * s + 3),
        b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) pm
            (oddFiveResidualIndex I p q r t u) *
            (if oddFivePathIndex I p q r t u = K then 1 else 0)

/-- The source tuple obtained by inserting `K 4, K 3, …, K 0` into the residual tuple `R` at
positions `u, t, r, q, p`; it inverts `oddFivePathIndex` and `oddFiveResidualIndex`. -/
def oddFiveInsertedPath {n s : ℕ}
    (p : Fin (2 * s + 7)) (q : Fin (2 * s + 6))
    (r : Fin (2 * s + 5)) (t : Fin (2 * s + 4))
    (u : Fin (2 * s + 3)) (K : Fin 5 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) : Fin (2 * s + 7) → Fin n :=
  p.insertNth (K 0)
    (q.insertNth (K 1)
      (r.insertNth (K 2)
        (t.insertNth (K 3)
          (u.insertNth (K 4) R))))

lemma oddFiveInsertedPath_path {n s : ℕ}
    (p : Fin (2 * s + 7)) (q : Fin (2 * s + 6))
    (r : Fin (2 * s + 5)) (t : Fin (2 * s + 4))
    (u : Fin (2 * s + 3)) (K : Fin 5 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) :
    oddFivePathIndex (oddFiveInsertedPath p q r t u K R) p q r t u = K := by
  funext j
  fin_cases j <;>
    simp [oddFivePathIndex, oddFiveInsertedPath] <;> rfl

lemma oddFiveInsertedPath_residual {n s : ℕ}
    (p : Fin (2 * s + 7)) (q : Fin (2 * s + 6))
    (r : Fin (2 * s + 5)) (t : Fin (2 * s + 4))
    (u : Fin (2 * s + 3)) (K : Fin 5 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) :
    oddFiveResidualIndex (oddFiveInsertedPath p q r t u K R) p q r t u = R := by
  simp [oddFiveResidualIndex, oddFiveInsertedPath]

set_option maxHeartbeats 9000000 in
lemma oddFivePathAggregate_eq_inserted
    {n s : ℕ} (b : (Fin (2 * s + 7) → Fin n) → ℝ)
    (pm : Matrix (Fin n) (Fin n) ℝ) (K : Fin 5 → Fin n) :
    oddFivePathAggregate b pm K =
      ∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
        ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
          ∑ u : Fin (2 * s + 3), ∑ R : Fin (2 * s + 2) → Fin n,
            b (oddFiveInsertedPath p q r t u K R) *
              (normalEvenHermiteCoeff (s + 1) *
                evenPairProductOfProjTwo (s := s + 1) pm R) := by
  classical
  unfold oddFivePathAggregate
  have hsum (p : Fin (2 * s + 7)) (q : Fin (2 * s + 6))
      (r : Fin (2 * s + 5)) (t : Fin (2 * s + 4))
      (u : Fin (2 * s + 3))
      (F : (Fin (2 * s + 7) → Fin n) → ℝ) :
      (∑ I : Fin (2 * s + 7) → Fin n,
        F I * (if oddFivePathIndex I p q r t u = K then 1 else 0)) =
        ∑ R : Fin (2 * s + 2) → Fin n,
          F (oddFiveInsertedPath p q r t u K R) := by
    let tset : Finset (Fin (2 * s + 7) → Fin n) :=
      (Finset.univ : Finset (Fin (2 * s + 7) → Fin n)).filter
        (fun I => oddFivePathIndex I p q r t u = K)
    have hfilter :
        (∑ I ∈ tset, F I) =
          ∑ I : Fin (2 * s + 7) → Fin n,
            F I * (if oddFivePathIndex I p q r t u = K then 1 else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I hI
      by_cases h : oddFivePathIndex I p q r t u = K <;> simp [h]
    have hbij :
        (∑ R : Fin (2 * s + 2) → Fin n,
          F (oddFiveInsertedPath p q r t u K R)) = ∑ I ∈ tset, F I := by
      refine Finset.sum_bij
        (fun R _ => oddFiveInsertedPath p q r t u K R) ?_ ?_ ?_ ?_
      · intro R hR
        simp [tset, oddFiveInsertedPath_path]
      · intro R₁ hR₁ R₂ hR₂ h
        have hres := congrArg
          (fun I => oddFiveResidualIndex I p q r t u) h
        simpa [oddFiveInsertedPath_residual] using hres
      · intro I hI
        refine ⟨oddFiveResidualIndex I p q r t u, Finset.mem_univ _, ?_⟩
        have hpath := (Finset.mem_filter.1 hI).2
        apply (Fin.insertNth_eq_iff).2
        constructor
        · have h0 := congrFun hpath (0 : Fin 5)
          simpa [oddFivePathIndex, oddFiveInsertedPath] using h0.symm
        · apply (Fin.insertNth_eq_iff).2
          constructor
          · have h1 := congrFun hpath (1 : Fin 5)
            have hpath1 : oddFivePathIndex I p q r t u 1 =
                (Fin.removeNth p I) q := by
              simp only [oddFivePathIndex]
              rw [show (1 : Fin 5) = Fin.succ (0 : Fin 4) by rfl,
                Fin.cases_succ]
              rfl
            rw [hpath1] at h1
            exact h1.symm
          · apply (Fin.insertNth_eq_iff).2
            constructor
            · have h2 := congrFun hpath (2 : Fin 5)
              have hpath2 : oddFivePathIndex I p q r t u 2 =
                  (Fin.removeNth q (Fin.removeNth p I)) r := by
                simp only [oddFivePathIndex]
                rw [show (2 : Fin 5) = Fin.succ (1 : Fin 4) by rfl,
                  Fin.cases_succ]
                rw [show (1 : Fin 4) = Fin.succ (0 : Fin 3) by rfl,
                  Fin.cases_succ]
                rfl
              rw [hpath2] at h2
              exact h2.symm
            · apply (Fin.insertNth_eq_iff).2
              constructor
              · have h3 := congrFun hpath (3 : Fin 5)
                have hpath3 : oddFivePathIndex I p q r t u 3 =
                    (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I))) t := by
                  simp only [oddFivePathIndex]
                  rw [show (3 : Fin 5) = Fin.succ (2 : Fin 4) by rfl,
                    Fin.cases_succ]
                  rw [show (2 : Fin 4) = Fin.succ (1 : Fin 3) by rfl,
                    Fin.cases_succ]
                  rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) by rfl,
                    Fin.cases_succ]
                  rfl
                rw [hpath3] at h3
                exact h3.symm
              · apply (Fin.insertNth_eq_iff).2
                constructor
                · have h4 := congrFun hpath (4 : Fin 5)
                  have hpath4 : oddFivePathIndex I p q r t u 4 =
                      (Fin.removeNth t
                        (Fin.removeNth r (Fin.removeNth q (Fin.removeNth p I)))) u := by
                    simp only [oddFivePathIndex]
                    rw [show (4 : Fin 5) = Fin.succ (3 : Fin 4) by rfl,
                      Fin.cases_succ]
                    rw [show (3 : Fin 4) = Fin.succ (2 : Fin 3) by rfl,
                      Fin.cases_succ]
                    rw [show (2 : Fin 3) = Fin.succ (1 : Fin 2) by rfl,
                      Fin.cases_succ]
                    rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) by rfl,
                      Fin.cases_succ]
                  rw [hpath4] at h4
                  exact h4.symm
                · simp [oddFiveResidualIndex]
      · intro R hR
        rfl
    rw [← hfilter, hbij]
  calc
    (∑ I : Fin (2 * s + 7) → Fin n, ∑ p : Fin (2 * s + 7),
        ∑ q : Fin (2 * s + 6), ∑ r : Fin (2 * s + 5),
          ∑ t : Fin (2 * s + 4), ∑ u : Fin (2 * s + 3),
            b I * normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm
                (oddFiveResidualIndex I p q r t u) *
                (if oddFivePathIndex I p q r t u = K then 1 else 0)) =
      ∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
        ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
          ∑ u : Fin (2 * s + 3), ∑ I : Fin (2 * s + 7) → Fin n,
            b I * normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm
                (oddFiveResidualIndex I p q r t u) *
                (if oddFivePathIndex I p q r t u = K then 1 else 0) := by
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
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
        ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
          ∑ u : Fin (2 * s + 3), ∑ R : Fin (2 * s + 2) → Fin n,
            b (oddFiveInsertedPath p q r t u K R) *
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
      apply Finset.sum_congr rfl
      intro u hu
      rw [hsum p q r t u (fun I =>
        b I * normalEvenHermiteCoeff (s + 1) *
          evenPairProductOfProjTwo (s := s + 1) pm
            (oddFiveResidualIndex I p q r t u))]
      apply Finset.sum_congr rfl
      intro R hR
      rw [oddFiveInsertedPath_residual]
      ring

/-- The positions `5, …, 2 * s + 6` of the residual entries in the canonical source tuple. -/
def oddFiveTailSlotGeneral {s : ℕ} : Fin (2 * s + 2) → Fin (2 * s + 7) :=
  fun j => Fin.cast (by omega) (Fin.natAdd 5 j)

/-- The bijection `σ` of source positions with
`oddFiveInsertedPath p q r t u K R = oddFiveCanonicalPath K R ∘ σ`
(`oddFiveInsertedPath_eq_canonical_comp`). -/
def oddFiveTransportSlotGeneral {s : ℕ}
    (p : Fin (2 * s + 7)) (q : Fin (2 * s + 6))
    (r : Fin (2 * s + 5)) (t : Fin (2 * s + 4))
    (u : Fin (2 * s + 3)) : Fin (2 * s + 7) → Fin (2 * s + 7) :=
  @Fin.insertNth (2 * s + 6)
      (fun _ : Fin (2 * s + 7) => Fin (2 * s + 7)) p
      (0 : Fin (2 * s + 7))
    (@Fin.insertNth (2 * s + 5)
      (fun _ : Fin (2 * s + 6) => Fin (2 * s + 7)) q
      (1 : Fin (2 * s + 7))
      (@Fin.insertNth (2 * s + 4)
        (fun _ : Fin (2 * s + 5) => Fin (2 * s + 7)) r
        (2 : Fin (2 * s + 7))
        (@Fin.insertNth (2 * s + 3)
          (fun _ : Fin (2 * s + 4) => Fin (2 * s + 7)) t
          (3 : Fin (2 * s + 7))
          (@Fin.insertNth (2 * s + 2)
            (fun _ : Fin (2 * s + 3) => Fin (2 * s + 7)) u
            (4 : Fin (2 * s + 7))
            (oddFiveTailSlotGeneral (s := s))))))

/-- The canonical source tuple `(K 0, …, K 4, R)`: the target entries first, then the residual. -/
def oddFiveCanonicalPath {n s : ℕ} (K : Fin 5 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) : Fin (2 * s + 7) → Fin n :=
  (0 : Fin (2 * s + 7)).insertNth (K 0)
    ((0 : Fin (2 * s + 6)).insertNth (K 1)
      ((0 : Fin (2 * s + 5)).insertNth (K 2)
        ((0 : Fin (2 * s + 4)).insertNth (K 3)
          ((0 : Fin (2 * s + 3)).insertNth (K 4) R))))

lemma oddFiveTransportSlotGeneral_injective {s : ℕ}
    (p : Fin (2 * s + 7)) (q : Fin (2 * s + 6))
    (r : Fin (2 * s + 5)) (t : Fin (2 * s + 4))
    (u : Fin (2 * s + 3)) :
    Function.Injective (oddFiveTransportSlotGeneral p q r t u) := by
  have htail : Function.Injective (oddFiveTailSlotGeneral (s := s)) := by
    intro a b h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa [oddFiveTailSlotGeneral] using hv
  have htail_gt (j : Fin (2 * s + 2)) :
      4 < (oddFiveTailSlotGeneral (s := s) j).val := by
    simp [oddFiveTailSlotGeneral, Fin.natAdd]
    omega
  have hval4 : ((4 : Fin (2 * s + 7)).val) = 4 := by
    change 4 % (2 * s + 7) = 4
    exact Nat.mod_eq_of_lt (by omega)
  have hval3 : ((3 : Fin (2 * s + 7)).val) = 3 := by
    change 3 % (2 * s + 7) = 3
    exact Nat.mod_eq_of_lt (by omega)
  have hval2 : ((2 : Fin (2 * s + 7)).val) = 2 := by
    change 2 % (2 * s + 7) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have hval1 : ((1 : Fin (2 * s + 7)).val) = 1 := by
    change 1 % (2 * s + 7) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hval0 : ((0 : Fin (2 * s + 7)).val) = 0 := by
    change 0 % (2 * s + 7) = 0
    simp
  have htail_ne_four (j : Fin (2 * s + 2)) :
      oddFiveTailSlotGeneral (s := s) j ≠ (4 : Fin (2 * s + 7)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt j
    rw [hval4] at hv
    omega
  have htail_ne_three (j : Fin (2 * s + 2)) :
      oddFiveTailSlotGeneral (s := s) j ≠ (3 : Fin (2 * s + 7)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt j
    rw [hval3] at hv
    omega
  have htail_ne_two (j : Fin (2 * s + 2)) :
      oddFiveTailSlotGeneral (s := s) j ≠ (2 : Fin (2 * s + 7)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt j
    rw [hval2] at hv
    omega
  have htail_ne_one (j : Fin (2 * s + 2)) :
      oddFiveTailSlotGeneral (s := s) j ≠ (1 : Fin (2 * s + 7)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt j
    rw [hval1] at hv
    omega
  have htail_ne_zero (j : Fin (2 * s + 2)) :
      oddFiveTailSlotGeneral (s := s) j ≠ (0 : Fin (2 * s + 7)) := by
    intro h
    have hv := congrArg Fin.val h
    have hj := htail_gt j
    rw [hval0] at hv
    omega
  have insert_ne {n : ℕ} (p0 : Fin (n + 1))
      (x y : Fin (2 * s + 7)) (g : Fin n → Fin (2 * s + 7))
      (hxy : x ≠ y) (hg : ∀ i, g i ≠ y) (j : Fin (n + 1)) :
      @Fin.insertNth n (fun _ : Fin (n + 1) => Fin (2 * s + 7)) p0 x g j ≠ y := by
    exact insertNth_ne_of_ne_of_ne p0 x y g hxy hg j
  have fin_ne_of_val_ne {a b : Fin (2 * s + 7)}
      (hval : a.val ≠ b.val) : a ≠ b := by
    intro h
    exact hval (congrArg Fin.val h)
  have h43 := fin_ne_of_val_ne (a := (4 : Fin (2 * s + 7)))
    (b := (3 : Fin (2 * s + 7))) (by rw [hval4, hval3]; omega)
  have h42 := fin_ne_of_val_ne (a := (4 : Fin (2 * s + 7)))
    (b := (2 : Fin (2 * s + 7))) (by rw [hval4, hval2]; omega)
  have h41 := fin_ne_of_val_ne (a := (4 : Fin (2 * s + 7)))
    (b := (1 : Fin (2 * s + 7))) (by rw [hval4, hval1]; omega)
  have h40 := fin_ne_of_val_ne (a := (4 : Fin (2 * s + 7)))
    (b := (0 : Fin (2 * s + 7))) (by rw [hval4, hval0]; omega)
  have h32 := fin_ne_of_val_ne (a := (3 : Fin (2 * s + 7)))
    (b := (2 : Fin (2 * s + 7))) (by rw [hval3, hval2]; omega)
  have h31 := fin_ne_of_val_ne (a := (3 : Fin (2 * s + 7)))
    (b := (1 : Fin (2 * s + 7))) (by rw [hval3, hval1]; omega)
  have h30 := fin_ne_of_val_ne (a := (3 : Fin (2 * s + 7)))
    (b := (0 : Fin (2 * s + 7))) (by rw [hval3, hval0]; omega)
  have h21 := fin_ne_of_val_ne (a := (2 : Fin (2 * s + 7)))
    (b := (1 : Fin (2 * s + 7))) (by rw [hval2, hval1]; omega)
  have h20 := fin_ne_of_val_ne (a := (2 : Fin (2 * s + 7)))
    (b := (0 : Fin (2 * s + 7))) (by rw [hval2, hval0]; omega)
  have h10 := fin_ne_of_val_ne (a := (1 : Fin (2 * s + 7)))
    (b := (0 : Fin (2 * s + 7))) (by rw [hval1, hval0]; omega)
  let S4 : Fin (2 * s + 3) → Fin (2 * s + 7) :=
    @Fin.insertNth (2 * s + 2)
      (fun _ : Fin (2 * s + 3) => Fin (2 * s + 7)) u
      (4 : Fin (2 * s + 7)) (oddFiveTailSlotGeneral (s := s))
  have hS4 : Function.Injective S4 := by
    dsimp [S4]
    exact insertNth_injective_of_injective u 4
      (oddFiveTailSlotGeneral (s := s)) htail htail_ne_four
  have hS4_ne_three : ∀ j, S4 j ≠ (3 : Fin (2 * s + 7)) := by
    intro j
    simpa [S4] using
      insert_ne u 4 3 (oddFiveTailSlotGeneral (s := s)) h43 htail_ne_three j
  have hS4_ne_two : ∀ j, S4 j ≠ (2 : Fin (2 * s + 7)) := by
    intro j
    simpa [S4] using
      insert_ne u 4 2 (oddFiveTailSlotGeneral (s := s)) h42 htail_ne_two j
  have hS4_ne_one : ∀ j, S4 j ≠ (1 : Fin (2 * s + 7)) := by
    intro j
    simpa [S4] using
      insert_ne u 4 1 (oddFiveTailSlotGeneral (s := s)) h41 htail_ne_one j
  have hS4_ne_zero : ∀ j, S4 j ≠ (0 : Fin (2 * s + 7)) := by
    intro j
    simpa [S4] using
      insert_ne u 4 0 (oddFiveTailSlotGeneral (s := s)) h40 htail_ne_zero j
  let S3 : Fin (2 * s + 4) → Fin (2 * s + 7) :=
    @Fin.insertNth (2 * s + 3)
      (fun _ : Fin (2 * s + 4) => Fin (2 * s + 7)) t
      (3 : Fin (2 * s + 7)) S4
  have hS3 : Function.Injective S3 := by
    dsimp [S3]
    exact insertNth_injective_of_injective t 3 S4 hS4 hS4_ne_three
  have hS3_ne_two : ∀ j, S3 j ≠ (2 : Fin (2 * s + 7)) := by
    intro j
    simpa [S3] using insert_ne t 3 2 S4 h32 hS4_ne_two j
  have hS3_ne_one : ∀ j, S3 j ≠ (1 : Fin (2 * s + 7)) := by
    intro j
    simpa [S3] using insert_ne t 3 1 S4 h31 hS4_ne_one j
  have hS3_ne_zero : ∀ j, S3 j ≠ (0 : Fin (2 * s + 7)) := by
    intro j
    simpa [S3] using insert_ne t 3 0 S4 h30 hS4_ne_zero j
  let S2 : Fin (2 * s + 5) → Fin (2 * s + 7) :=
    @Fin.insertNth (2 * s + 4)
      (fun _ : Fin (2 * s + 5) => Fin (2 * s + 7)) r
      (2 : Fin (2 * s + 7)) S3
  have hS2 : Function.Injective S2 := by
    dsimp [S2]
    exact insertNth_injective_of_injective r 2 S3 hS3 hS3_ne_two
  have hS2_ne_one : ∀ j, S2 j ≠ (1 : Fin (2 * s + 7)) := by
    intro j
    simpa [S2] using insert_ne r 2 1 S3 h21 hS3_ne_one j
  have hS2_ne_zero : ∀ j, S2 j ≠ (0 : Fin (2 * s + 7)) := by
    intro j
    simpa [S2] using insert_ne r 2 0 S3 h20 hS3_ne_zero j
  let S1 : Fin (2 * s + 6) → Fin (2 * s + 7) :=
    @Fin.insertNth (2 * s + 5)
      (fun _ : Fin (2 * s + 6) => Fin (2 * s + 7)) q
      (1 : Fin (2 * s + 7)) S2
  have hS1 : Function.Injective S1 := by
    dsimp [S1]
    exact insertNth_injective_of_injective q 1 S2 hS2 hS2_ne_one
  have hS1_ne_zero : ∀ j, S1 j ≠ (0 : Fin (2 * s + 7)) := by
    intro j
    simpa [S1] using insert_ne q 1 0 S2 h10 hS2_ne_zero j
  have hfinal : Function.Injective
      (@Fin.insertNth (2 * s + 6)
        (fun _ : Fin (2 * s + 7) => Fin (2 * s + 7)) p
        (0 : Fin (2 * s + 7)) S1) :=
    insertNth_injective_of_injective p 0 S1 hS1 hS1_ne_zero
  simpa [oddFiveTransportSlotGeneral, S1, S2, S3, S4] using hfinal

lemma oddFiveInsertedPath_eq_canonical_comp {n s : ℕ}
    (p : Fin (2 * s + 7)) (q : Fin (2 * s + 6))
    (r : Fin (2 * s + 5)) (t : Fin (2 * s + 4))
    (u : Fin (2 * s + 3)) (K : Fin 5 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) :
    oddFiveInsertedPath p q r t u K R =
      oddFiveCanonicalPath K R ∘ oddFiveTransportSlotGeneral p q r t u := by
  let S : Fin (2 * s + 7) → Fin n := oddFiveCanonicalPath K R
  have h0 : S 0 = K 0 := by simp [S, oddFiveCanonicalPath]
  have h1 : S 1 = K 1 := by simp [S, oddFiveCanonicalPath]
  have h2 : S 2 = K 2 := by
    simp [S, oddFiveCanonicalPath]
    rfl
  have h3 : S 3 = K 3 := by
    simp [S, oddFiveCanonicalPath]
    rfl
  have h4 : S 4 = K 4 := by
    simp [S, oddFiveCanonicalPath]
    rfl
  have htail_index (j : Fin (2 * s + 2)) :
      oddFiveTailSlotGeneral (s := s) j =
        Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ j)))) := by
    apply Fin.ext
    simp [oddFiveTailSlotGeneral, Fin.natAdd]
    omega
  have htail : S ∘ oddFiveTailSlotGeneral (s := s) = R := by
    funext j
    simp only [Function.comp_apply]
    rw [htail_index]
    simp [S, oddFiveCanonicalPath]
  have hcomp1 := evenTwo_comp_insertNth S p 0
    (q.insertNth 1 (r.insertNth 2
      (t.insertNth 3 (u.insertNth 4 (oddFiveTailSlotGeneral (s := s))))))
  have hcomp2 := evenTwo_comp_insertNth S q 1
    (r.insertNth 2 (t.insertNth 3 (u.insertNth 4
      (oddFiveTailSlotGeneral (s := s)))))
  have hcomp3 := evenTwo_comp_insertNth S r 2
    (t.insertNth 3 (u.insertNth 4 (oddFiveTailSlotGeneral (s := s))))
  have hcomp4 := evenTwo_comp_insertNth S t 3
    (u.insertNth 4 (oddFiveTailSlotGeneral (s := s)))
  have hcomp5 := evenTwo_comp_insertNth S u 4
    (oddFiveTailSlotGeneral (s := s))
  calc
    oddFiveInsertedPath p q r t u K R =
        p.insertNth (S 0)
          (q.insertNth (S 1)
            (r.insertNth (S 2)
              (t.insertNth (S 3)
                (u.insertNth (S 4)
                  (S ∘ oddFiveTailSlotGeneral (s := s)))))) := by
      simp [oddFiveInsertedPath, h0, h1, h2, h3, h4, htail]
    _ = S ∘ p.insertNth 0
        (q.insertNth 1 (r.insertNth 2
          (t.insertNth 3 (u.insertNth 4
            (oddFiveTailSlotGeneral (s := s)))))) := by
      rw [hcomp1, hcomp2, hcomp3, hcomp4, hcomp5]
    _ = oddFiveCanonicalPath K R ∘
        oddFiveTransportSlotGeneral p q r t u := by rfl

lemma barycenter_oddFiveInsertedPath_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ)
    (p : Fin (2 * s + 7)) (q : Fin (2 * s + 6))
    (r : Fin (2 * s + 5)) (t : Fin (2 * s + 4))
    (u : Fin (2 * s + 3)) (K : Fin 5 → Fin n)
    (R : Fin (2 * s + 2) → Fin n) :
    barycenter (2 * s + 7) f (oddFiveInsertedPath p q r t u K R) =
      barycenter (2 * s + 7) f (oddFiveCanonicalPath K R) := by
  rw [oddFiveInsertedPath_eq_canonical_comp]
  simpa [oddFiveTransportSlotGeneral,
    oddFiveTransportSlotGeneral_injective] using
    (barycenter_comp_perm
      (Equiv.ofBijective (oddFiveTransportSlotGeneral p q r t u)
        (Finite.injective_iff_bijective.1
          (oddFiveTransportSlotGeneral_injective p q r t u)))
      f (oddFiveCanonicalPath K R))

/-- For a barycenter source tensor, the five-slot aggregate at `K` is the falling factorial
`(2s+7)(2s+6)(2s+5)(2s+4)(2s+3)` times the sum over residual tuples `R` of the barycenter at
`(K, R)`, the normal coefficient and `evenPairProductOfProjTwo pm R`. -/
lemma oddFivePathAggregate_barycenter_eq_canonical {n s : ℕ}
    (f : (Fin n → ℝ) → ℝ) (pm : Matrix (Fin n) (Fin n) ℝ)
    (K : Fin 5 → Fin n) :
    oddFivePathAggregate (barycenter (2 * s + 7) f) pm K =
      ((2 * s + 7) * (2 * s + 6) * (2 * s + 5) * (2 * s + 4) *
          (2 * s + 3) : ℝ) *
        ∑ R : Fin (2 * s + 2) → Fin n,
          barycenter (2 * s + 7) f (oddFiveCanonicalPath K R) *
            (normalEvenHermiteCoeff (s + 1) *
              evenPairProductOfProjTwo (s := s + 1) pm R) := by
  rw [oddFivePathAggregate_eq_inserted]
  simp_rw [barycenter_oddFiveInsertedPath_eq_canonical]
  let F : (Fin (2 * s + 2) → Fin n) → ℝ := fun R =>
    barycenter (2 * s + 7) f (oddFiveCanonicalPath K R) *
      (normalEvenHermiteCoeff (s + 1) *
        evenPairProductOfProjTwo (s := s + 1) pm R)
  change (∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
      ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
        ∑ u : Fin (2 * s + 3),
          ∑ R : Fin (2 * s + 2) → Fin n, F R) =
    ((2 * s + 7) * (2 * s + 6) * (2 * s + 5) * (2 * s + 4) *
        (2 * s + 3) : ℝ) * ∑ R, F R
  calc
    (∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
        ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
          ∑ u : Fin (2 * s + 3),
            ∑ R : Fin (2 * s + 2) → Fin n, F R) =
      ∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
        ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
          ∑ R : Fin (2 * s + 2) → Fin n,
            ∑ u : Fin (2 * s + 3), F R := by
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro q hq
              apply Finset.sum_congr rfl
              intro r hr
              apply Finset.sum_congr rfl
              intro t ht
              rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
        ∑ r : Fin (2 * s + 5), ∑ R : Fin (2 * s + 2) → Fin n,
          ∑ t : Fin (2 * s + 4), ∑ u : Fin (2 * s + 3), F R := by
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro q hq
              apply Finset.sum_congr rfl
              intro r hr
              rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
        ∑ R : Fin (2 * s + 2) → Fin n,
          ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
            ∑ u : Fin (2 * s + 3), F R := by
              apply Finset.sum_congr rfl
              intro p hp
              apply Finset.sum_congr rfl
              intro q hq
              rw [Finset.sum_comm]
    _ = ∑ p : Fin (2 * s + 7),
        ∑ R : Fin (2 * s + 2) → Fin n,
          ∑ q : Fin (2 * s + 6), ∑ r : Fin (2 * s + 5),
            ∑ t : Fin (2 * s + 4), ∑ u : Fin (2 * s + 3), F R := by
              apply Finset.sum_congr rfl
              intro p hp
              rw [Finset.sum_comm]
    _ = ∑ R : Fin (2 * s + 2) → Fin n,
        ∑ p : Fin (2 * s + 7), ∑ q : Fin (2 * s + 6),
          ∑ r : Fin (2 * s + 5), ∑ t : Fin (2 * s + 4),
            ∑ u : Fin (2 * s + 3), F R := by
              rw [Finset.sum_comm]
    _ = ((2 * s + 7) * (2 * s + 6) * (2 * s + 5) * (2 * s + 4) *
        (2 * s + 3) : ℝ) * ∑ R, F R := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp only [nsmul_eq_mul]
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.mul_sum, ← Finset.mul_sum]
              push_cast
              ring

end
end UniqueGames.EldanMoshkovitz
