import UniqueGames.EldanMoshkovitz.EvenSource.Zero
import UniqueGames.EldanMoshkovitz.EvenSource.TwoSphere
import UniqueGames.EldanMoshkovitz.EvenSource.FourSphere
import UniqueGames.EldanMoshkovitz.EvenSource.SixSphere
import UniqueGames.EldanMoshkovitz.EvenSource.EightSphere
import UniqueGames.EldanMoshkovitz.LowerLeakage.Parity

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-!
# Lower-level leakage of the degree-ten restriction defect

A fixed-degree case of the second-moment bound of Theorem 6.1 of Eldan–Moshkovitz (ECCC
TR20-093).  For source degree `10`, parity kills the odd target levels of the restriction
defect `levelDefect 10 f A`, leaving the even levels `0`, `2`, `4`, `6` and `8`.  Each of these
is rewritten almost surely as a function of `Aᵀ A` and bounded by the corresponding
even-source-degree estimate (`lintegral_levelProjL2_zero_even_frame_le`, ...,
`lintegral_levelProjL2_eight_even_frame_le`).  The main result,
`lintegral_lower_level_ten_frame_le`, adds the five bounds.
-/

/-! ## The exact parity decomposition -/

/-- Every odd target level below the degree-ten defect vanishes. -/
lemma levelProjL2_levelDefect_ten_eq_zero_of_odd {m n : ℕ} {r : ℕ}
    (hr : Odd r) (hr10 : r < 10) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    levelProjL2 (n := m) r (levelDefect 10 f A hres) = 0 := by
  rw [levelProjL2_levelDefect_of_lt hr10 f A hres, neg_eq_zero]
  exact levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity A f
    (Or.inl ⟨⟨5, rfl⟩, hr⟩)

/-- The squared mass of the degree-ten defect on the levels below `10` is the sum of the
squared even-level components of the restriction `(f^{=10})|_V`. -/
lemma sum_norm_sq_levelProjL2_levelDefect_ten {m n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∑ r ∈ Finset.range 10,
        ‖levelProjL2 (n := m) r (levelDefect 10 f A hres)‖ ^ 2 =
      ‖levelProjL2 (n := m) 0 (levelDefect 10 f A hres)‖ ^ 2 +
        (‖levelProjL2 (n := m) 2
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2 +
        (‖levelProjL2 (n := m) 4
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2 +
        (‖levelProjL2 (n := m) 6
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2 +
        ‖levelProjL2 (n := m) 8
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2))) := by
  have h1 := levelProjL2_levelDefect_ten_eq_zero_of_odd (m := m) (r := 1)
    ⟨0, by norm_num⟩ (by norm_num) f A hres
  have h3 := levelProjL2_levelDefect_ten_eq_zero_of_odd (m := m) (r := 3)
    ⟨1, by norm_num⟩ (by norm_num) f A hres
  have h5 := levelProjL2_levelDefect_ten_eq_zero_of_odd (m := m) (r := 5)
    ⟨2, by norm_num⟩ (by norm_num) f A hres
  have h7 := levelProjL2_levelDefect_ten_eq_zero_of_odd (m := m) (r := 7)
    ⟨3, by norm_num⟩ (by norm_num) f A hres
  have h9 := levelProjL2_levelDefect_ten_eq_zero_of_odd (m := m) (r := 9)
    ⟨4, by norm_num⟩ (by norm_num) f A hres
  have h0 : levelProjL2 (n := m) 0 (levelDefect 10 f A hres) =
      -levelProjL2 (n := m) 0
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h2 : levelProjL2 (n := m) 2 (levelDefect 10 f A hres) =
      -levelProjL2 (n := m) 2
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h4 : levelProjL2 (n := m) 4 (levelDefect 10 f A hres) =
      -levelProjL2 (n := m) 4
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h6 : levelProjL2 (n := m) 6 (levelDefect 10 f A hres) =
      -levelProjL2 (n := m) 6
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h8 : levelProjL2 (n := m) 8 (levelDefect 10 f A hres) =
      -levelProjL2 (n := m) 8
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  rw [h1, h3, h5, h7, h9, h0, h2, h4, h6, h8,
    norm_neg, norm_neg, norm_neg, norm_neg, norm_neg]
  simp [add_assoc]

/-! ## The five level components as functions of `Aᵀ A` -/

lemma ae_ofReal_norm_sq_levelProjL2_zero_ten_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 0
          (levelDefect 10 f A (hres A))‖ ^ 2) =
      ENNReal.ofReal
        (evenZeroProjectionForm (s := 3) (barycenter 10 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [levelProjL2_levelDefect_of_lt (r := 0) (k := 10) (by norm_num) f A (hres A),
    norm_neg]
  rw [norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_even_of_normal
    (s := 3) hmn A hA hθ hAθ f]
  rw [← evenZeroProjectionForm_projPerpMatrix (s := 3)
    (barycenter (2 * 3 + 4) f) θ]
  rw [transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ]

lemma ae_ofReal_norm_sq_levelProjL2_two_ten_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 2
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2) =
      ENNReal.ofReal
        (evenTwoProjectionForm (s := 3) (barycenter 10 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 3) hmn A hA hθ hAθ f]

lemma ae_ofReal_norm_sq_levelProjL2_four_ten_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 4
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2) =
      ENNReal.ofReal
        (evenFourProjectionForm (s := 2) (barycenter 10 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 2) hmn A hA hθ hAθ f]

lemma ae_ofReal_norm_sq_levelProjL2_six_ten_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 6
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2) =
      ENNReal.ofReal
        (evenSixProjectionForm (s := 1) (barycenter 10 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_six_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 1) hmn A hA hθ hAθ f]

lemma ae_ofReal_norm_sq_levelProjL2_eight_ten_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 8
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2) =
      ENNReal.ofReal
        (targetEightProjectionForm (s := 0) (barycenter 10 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_eight_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 0) hmn A hA hθ hAθ f]

lemma ae_ofReal_sum_norm_sq_levelDefect_ten_eq_forms {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (∑ r ∈ Finset.range 10,
          ‖levelProjL2 (n := m) r (levelDefect 10 f A (hres A))‖ ^ 2) =
      ENNReal.ofReal
          (evenZeroProjectionForm (s := 3) (barycenter 10 f) (A.transpose * A)) +
        (ENNReal.ofReal
          (evenTwoProjectionForm (s := 3) (barycenter 10 f) (A.transpose * A)) +
          (ENNReal.ofReal
            (evenFourProjectionForm (s := 2) (barycenter 10 f) (A.transpose * A)) +
            (ENNReal.ofReal
              (evenSixProjectionForm (s := 1) (barycenter 10 f) (A.transpose * A)) +
              ENNReal.ofReal
                (targetEightProjectionForm (s := 0) (barycenter 10 f) (A.transpose * A))))) := by
  filter_upwards [ae_ofReal_norm_sq_levelProjL2_zero_ten_eq_form hmn ν hν f hres,
    ae_ofReal_norm_sq_levelProjL2_two_ten_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_four_ten_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_six_ten_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_eight_ten_eq_form hmn ν hν f] with A h0 h2 h4 h6 h8
  have h0non : 0 ≤ ‖levelProjL2 (n := m) 0
      (levelDefect 10 f A (hres A))‖ ^ 2 := sq_nonneg _
  have h2non : 0 ≤ ‖levelProjL2 (n := m) 2
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2 := sq_nonneg _
  have h4non : 0 ≤ ‖levelProjL2 (n := m) 4
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2 := sq_nonneg _
  have h6non : 0 ≤ ‖levelProjL2 (n := m) 6
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2 := sq_nonneg _
  have h8non : 0 ≤ ‖levelProjL2 (n := m) 8
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2 := sq_nonneg _
  rw [sum_norm_sq_levelProjL2_levelDefect_ten f A (hres A),
    ENNReal.ofReal_add h0non
      (add_nonneg h2non (add_nonneg h4non (add_nonneg h6non h8non))),
    ENNReal.ofReal_add h2non
      (add_nonneg h4non (add_nonneg h6non h8non)),
    ENNReal.ofReal_add h4non (add_nonneg h6non h8non),
    ENNReal.ofReal_add h6non h8non, h0, h2, h4, h6, h8]

/-! ## The degree-ten bound -/

/-- The constant of the degree-ten lower-level bound: the sum of the level-`0`, `2`, `4`, `6`
and `8` constants at source degree `10`. -/
def evenTenLowerConst : ℝ :=
  evenZeroLowerConst 3 +
    (evenTwoLowerConst 3 +
      (evenFourLowerConst 2 +
        (evenEightTargetSixLowerConst 1 + targetEightSphereLowerConst 0)))

set_option maxHeartbeats 20000000 in
/-- The lower-level part of Theorem 6.1 of TR20-093 at source degree ten: for a uniform
hyperplane frame law `ν` and `0`-homogeneous `f ∈ L²(γ_n)`, the expected squared mass of
`levelDefect 10 f A` on the levels `r < 10` is at most
`evenTenLowerConst / (n (n + 2)) · ‖f‖²`. -/
theorem lintegral_lower_level_ten_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 10,
          ‖levelProjL2 (n := m) r (levelDefect 10 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (evenTenLowerConst / ((n : ℝ) * ((n : ℝ) + 2)) *
          ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have hmeas0 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenZeroProjectionForm (s := 3) (barycenter 10 f) (A.transpose * A))) :=
    (measurable_evenZeroProjectionForm (s := 3) (barycenter 10 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas2 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenTwoProjectionForm (s := 3) (barycenter 10 f) (A.transpose * A))) :=
    (measurable_evenTwoProjectionForm (s := 3) (barycenter 10 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas4 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenFourProjectionForm (s := 2) (barycenter 10 f) (A.transpose * A))) :=
    (measurable_evenFourProjectionForm (s := 2) (barycenter 10 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas6 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenSixProjectionForm (s := 1) (barycenter 10 f) (A.transpose * A))) :=
    (measurable_evenSixProjectionForm (s := 1) (barycenter 10 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas8 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (targetEightProjectionForm (s := 0) (barycenter 10 f) (A.transpose * A))) :=
    (measurable_targetEightProjectionForm (s := 0) (barycenter 10 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hae_forms := ae_ofReal_sum_norm_sq_levelDefect_ten_eq_forms hmn ν hν f hres
  have hae0 := ae_ofReal_norm_sq_levelProjL2_zero_ten_eq_form hmn ν hν f hres
  have hae2 := ae_ofReal_norm_sq_levelProjL2_two_ten_eq_form hmn ν hν f
  have hae4 := ae_ofReal_norm_sq_levelProjL2_four_ten_eq_form hmn ν hν f
  have hae6 := ae_ofReal_norm_sq_levelProjL2_six_ten_eq_form hmn ν hν f
  have hae8 := ae_ofReal_norm_sq_levelProjL2_eight_ten_eq_form hmn ν hν f
  have h0 := lintegral_levelProjL2_zero_even_frame_le
    hmn ν hν f hf hhom hres 3
  have h2 := lintegral_levelProjL2_two_even_frame_le hmn ν hν f hf hhom 3
  have h4 := lintegral_levelProjL2_four_even_frame_le hmn ν hν f hf hhom 2
  have h6 := lintegral_levelProjL2_six_even_frame_le hmn ν hν f hf hhom 1
  have h8 := lintegral_levelProjL2_eight_even_frame_le hmn ν hν f hf hhom 0
  have hconst0 : 0 ≤ evenZeroLowerConst 3 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenZeroLowerConst
    positivity
  have hconst2 : 0 ≤ evenTwoLowerConst 3 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenTwoLowerConst
    positivity
  have hconst4 : 0 ≤ evenFourLowerConst 2 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenFourLowerConst
    positivity
  have hconst6 : 0 ≤ evenEightTargetSixLowerConst 1 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenEightTargetSixLowerConst
    positivity
  have hconst8 : 0 ≤ targetEightSphereLowerConst 0 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold targetEightSphereLowerConst
    positivity
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 10,
          ‖levelProjL2 (n := m) r (levelDefect 10 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, (ENNReal.ofReal
            (evenZeroProjectionForm (s := 3) (barycenter 10 f) (A.transpose * A)) +
          (ENNReal.ofReal
            (evenTwoProjectionForm (s := 3) (barycenter 10 f) (A.transpose * A)) +
            (ENNReal.ofReal
              (evenFourProjectionForm (s := 2) (barycenter 10 f) (A.transpose * A)) +
              (ENNReal.ofReal
                (evenSixProjectionForm (s := 1) (barycenter 10 f) (A.transpose * A)) +
                ENNReal.ofReal
                  (targetEightProjectionForm (s := 0) (barycenter 10 f) (A.transpose * A)))))) ∂ν :=
      lintegral_congr_ae hae_forms
    _ = (∫⁻ A, ENNReal.ofReal
            (evenZeroProjectionForm (s := 3) (barycenter 10 f) (A.transpose * A)) ∂ν) +
        ((∫⁻ A, ENNReal.ofReal
            (evenTwoProjectionForm (s := 3) (barycenter 10 f) (A.transpose * A)) ∂ν) +
          ((∫⁻ A, ENNReal.ofReal
            (evenFourProjectionForm (s := 2) (barycenter 10 f) (A.transpose * A)) ∂ν) +
            ((∫⁻ A, ENNReal.ofReal
              (evenSixProjectionForm (s := 1) (barycenter 10 f) (A.transpose * A)) ∂ν) +
              ∫⁻ A, ENNReal.ofReal
                (targetEightProjectionForm (s := 0) (barycenter 10 f) (A.transpose * A)) ∂ν))) := by
      rw [MeasureTheory.lintegral_add_left hmeas0,
        MeasureTheory.lintegral_add_left hmeas2,
        MeasureTheory.lintegral_add_left hmeas4,
        MeasureTheory.lintegral_add_left hmeas6]
    _ = (∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 0
              (levelDefect 10 f A (hres A))‖ ^ 2) ∂ν) +
        ((∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 2
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2) ∂ν) +
          ((∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 4
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2) ∂ν) +
            ((∫⁻ A, ENNReal.ofReal
              (‖levelProjL2 (n := m) 6
                (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2) ∂ν) +
              ∫⁻ A, ENNReal.ofReal
                (‖levelProjL2 (n := m) 8
                  (mvL2 (restrictPoly A (levelTruncMv (n := n) 10 f)))‖ ^ 2) ∂ν))) := by
      rw [lintegral_congr_ae hae0, lintegral_congr_ae hae2,
        lintegral_congr_ae hae4, lintegral_congr_ae hae6,
        lintegral_congr_ae hae8]
    _ ≤ ENNReal.ofReal
          (evenZeroLowerConst 3 / ((n : ℝ) * ((n : ℝ) + 2)) *
            ‖hf.toLp f‖ ^ 2) +
        (ENNReal.ofReal
          (evenTwoLowerConst 3 / ((n : ℝ) * ((n : ℝ) + 2)) *
            ‖hf.toLp f‖ ^ 2) +
          (ENNReal.ofReal
            (evenFourLowerConst 2 / ((n : ℝ) * ((n : ℝ) + 2)) *
              ‖hf.toLp f‖ ^ 2) +
            (ENNReal.ofReal
              (evenEightTargetSixLowerConst 1 /
                ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) +
              ENNReal.ofReal
                (targetEightSphereLowerConst 0 /
                  ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)))) :=
      add_le_add h0 (add_le_add h2 (add_le_add h4 (add_le_add h6 h8)))
    _ = ENNReal.ofReal
        (evenTenLowerConst / ((n : ℝ) * ((n : ℝ) + 2)) *
          ‖hf.toLp f‖ ^ 2) := by
      rw [← ENNReal.ofReal_add hconst6 hconst8,
        ← ENNReal.ofReal_add hconst4 (add_nonneg hconst6 hconst8),
        ← ENNReal.ofReal_add hconst2
          (add_nonneg hconst4 (add_nonneg hconst6 hconst8)),
        ← ENNReal.ofReal_add hconst0
          (add_nonneg hconst2 (add_nonneg hconst4
            (add_nonneg hconst6 hconst8)))]
      congr 1
      dsimp [evenTenLowerConst]
      ring

end
end UniqueGames.EldanMoshkovitz
