import UniqueGames.EldanMoshkovitz.OddSource.One
import UniqueGames.EldanMoshkovitz.LowerLeakage.GeneralSphere
import UniqueGames.EldanMoshkovitz.OddSource.FiveSphere

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-!
# Lower-level leakage of the degree-seven restriction defect

A fixed-degree case of the second-moment bound of Theorem 6.1 of Eldan–Moshkovitz (ECCC
TR20-093).  Let `A` be a uniformly random orthonormal frame spanning a hyperplane of `ℝⁿ`
(`m + 1 = n`).  The level-`7` restriction defect `levelDefect 7 f A` has components at the
target levels `r < 7` only through the restriction `(f^{=7})|_V` of the degree-seven part of
`f`.  The even target levels vanish by parity, and the odd levels `1`, `3`, `5` are bounded by
the odd-source-degree estimates `lintegral_levelProjL2_one_odd_frame_le`,
`lintegral_levelProjL2_three_odd_frame_le_general` and `lintegral_levelProjL2_five_odd_frame_le`.

The main result, `lintegral_lower_level_seven_frame_le`, bounds the expected squared mass of
the defect on the levels below `7` by `oddSevenLowerConst / (n (n + 2)) · ‖f‖²` for
`0`-homogeneous `f`.  Only source degree `7` is treated here.
-/

/-! ## The exact parity decomposition -/

/-- Every even target level below the degree-seven defect vanishes. -/
lemma levelProjL2_levelDefect_seven_eq_zero_of_even {m n : ℕ} {r : ℕ}
    (hr : Even r) (hr7 : r < 7) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    levelProjL2 (n := m) r (levelDefect 7 f A hres) = 0 := by
  rw [levelProjL2_levelDefect_of_lt hr7 f A hres, neg_eq_zero]
  exact levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity A f
    (Or.inr ⟨Nat.odd_iff.mpr rfl, hr⟩)

/-- The squared mass of the degree-seven defect on the levels below `7` is the sum of the
squared level-`1`, level-`3` and level-`5` components of the restriction `(f^{=7})|_V`. -/
lemma sum_norm_sq_levelProjL2_levelDefect_seven {m n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∑ r ∈ Finset.range 7,
        ‖levelProjL2 (n := m) r (levelDefect 7 f A hres)‖ ^ 2 =
      ‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2 +
        (‖levelProjL2 (n := m) 3
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2 +
        ‖levelProjL2 (n := m) 5
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2) := by
  have h0 := levelProjL2_levelDefect_seven_eq_zero_of_even (m := m) (r := 0)
    ⟨0, by norm_num⟩ (by norm_num) f A hres
  have h2 := levelProjL2_levelDefect_seven_eq_zero_of_even (m := m) (r := 2)
    ⟨1, by norm_num⟩ (by norm_num) f A hres
  have h4 := levelProjL2_levelDefect_seven_eq_zero_of_even (m := m) (r := 4)
    ⟨2, by norm_num⟩ (by norm_num) f A hres
  have h6 := levelProjL2_levelDefect_seven_eq_zero_of_even (m := m) (r := 6)
    ⟨3, by norm_num⟩ (by norm_num) f A hres
  have h1 : levelProjL2 (n := m) 1 (levelDefect 7 f A hres) =
      -levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h3 : levelProjL2 (n := m) 3 (levelDefect 7 f A hres) =
      -levelProjL2 (n := m) 3
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h5 : levelProjL2 (n := m) 5 (levelDefect 7 f A hres) =
      -levelProjL2 (n := m) 5
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  rw [h0, h2, h4, h6, h1, h3, h5, norm_neg, norm_neg, norm_neg]
  simp [add_assoc]

/-! ## The three level components as functions of `Aᵀ A` -/

lemma ae_ofReal_norm_sq_levelProjL2_one_seven_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2) =
      ENNReal.ofReal
        (oddOneProjectionForm (s := 3) (barycenter 7 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_oddOne_eq_projectionForm hmn A hA hθ hAθ 3 f]

lemma ae_ofReal_norm_sq_levelProjL2_three_seven_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 3
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2) =
      ENNReal.ofReal
        (oddThreeProjectionForm (s := 2) (barycenter 7 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_odd_of_normal_eq_projectionForm
    hmn A hA hθ hAθ 2 f]

lemma ae_ofReal_norm_sq_levelProjL2_five_seven_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 5
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2) =
      ENNReal.ofReal
        (oddFiveProjectionForm (s := 0) (barycenter 7 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_five_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 0) hmn A hA hθ hAθ f]

lemma ae_ofReal_sum_norm_sq_levelDefect_seven_eq_forms {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (∑ r ∈ Finset.range 7,
          ‖levelProjL2 (n := m) r (levelDefect 7 f A (hres A))‖ ^ 2) =
      ENNReal.ofReal
          (oddOneProjectionForm (s := 3) (barycenter 7 f) (A.transpose * A)) +
        (ENNReal.ofReal
          (oddThreeProjectionForm (s := 2) (barycenter 7 f) (A.transpose * A)) +
          ENNReal.ofReal
            (oddFiveProjectionForm (s := 0) (barycenter 7 f) (A.transpose * A))) := by
  filter_upwards [ae_ofReal_norm_sq_levelProjL2_one_seven_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_three_seven_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_five_seven_eq_form hmn ν hν f] with A h1 h3 h5
  have h1non : 0 ≤ ‖levelProjL2 (n := m) 1
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2 := sq_nonneg _
  have h3non : 0 ≤ ‖levelProjL2 (n := m) 3
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2 := sq_nonneg _
  have h5non : 0 ≤ ‖levelProjL2 (n := m) 5
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2 := sq_nonneg _
  rw [sum_norm_sq_levelProjL2_levelDefect_seven f A (hres A),
    ENNReal.ofReal_add h1non (add_nonneg h3non h5non),
    ENNReal.ofReal_add h3non h5non, h1, h3, h5]

/-! ## The degree-seven bound -/

/-- The constant of the degree-seven lower-level bound: the sum of the level-one, level-three
and level-five constants at source degree `7`. -/
def oddSevenLowerConst : ℝ :=
  oddOneLowerConst 2 + (oddThreeLowerConst 1 + oddFiveLowerConst 0)

set_option maxHeartbeats 2000000 in
/-- The lower-level part of Theorem 6.1 of TR20-093 at source degree seven: for a uniform
hyperplane frame law `ν` and `0`-homogeneous `f ∈ L²(γ_n)`, the expected squared mass of
`levelDefect 7 f A` on the levels `r < 7` is at most
`oddSevenLowerConst / (n (n + 2)) · ‖f‖²`. -/
theorem lintegral_lower_level_seven_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 7,
          ‖levelProjL2 (n := m) r (levelDefect 7 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (oddSevenLowerConst / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have hmeas1 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (oddOneProjectionForm (s := 3) (barycenter 7 f) (A.transpose * A))) :=
    (measurable_oddOneProjectionForm (s := 3) (barycenter 7 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas3 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (oddThreeProjectionForm (s := 2) (barycenter 7 f) (A.transpose * A))) :=
    (measurable_oddThreeProjectionForm (s := 2) (barycenter 7 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas5 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (oddFiveProjectionForm (s := 0) (barycenter 7 f) (A.transpose * A))) :=
    (measurable_oddFiveProjectionForm (s := 0) (barycenter 7 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hae_forms := ae_ofReal_sum_norm_sq_levelDefect_seven_eq_forms hmn ν hν f hres
  have hae1 := ae_ofReal_norm_sq_levelProjL2_one_seven_eq_form hmn ν hν f
  have hae3 := ae_ofReal_norm_sq_levelProjL2_three_seven_eq_form hmn ν hν f
  have hae5 := ae_ofReal_norm_sq_levelProjL2_five_seven_eq_form hmn ν hν f
  have h1 := lintegral_levelProjL2_one_odd_frame_le hmn ν hν f hf hhom 2
  have h3 := lintegral_levelProjL2_three_odd_frame_le_general hmn ν hν f hf hhom 1
  have h5 := lintegral_levelProjL2_five_odd_frame_le hmn ν hν f hf hhom 0
  have hconst1 : 0 ≤ oddOneLowerConst 2 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold oddOneLowerConst
    positivity
  have hconst3 : 0 ≤ oddThreeLowerConst 1 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold oddThreeLowerConst
    positivity
  have hconst5 : 0 ≤ oddFiveLowerConst 0 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold oddFiveLowerConst
    positivity
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 7,
          ‖levelProjL2 (n := m) r (levelDefect 7 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, (ENNReal.ofReal
            (oddOneProjectionForm (s := 3) (barycenter 7 f) (A.transpose * A)) +
          (ENNReal.ofReal
            (oddThreeProjectionForm (s := 2) (barycenter 7 f) (A.transpose * A)) +
            ENNReal.ofReal
              (oddFiveProjectionForm (s := 0) (barycenter 7 f) (A.transpose * A)))) ∂ν :=
      lintegral_congr_ae hae_forms
    _ = (∫⁻ A, ENNReal.ofReal
            (oddOneProjectionForm (s := 3) (barycenter 7 f) (A.transpose * A)) ∂ν) +
        ((∫⁻ A, ENNReal.ofReal
            (oddThreeProjectionForm (s := 2) (barycenter 7 f) (A.transpose * A)) ∂ν) +
          ∫⁻ A, ENNReal.ofReal
            (oddFiveProjectionForm (s := 0) (barycenter 7 f) (A.transpose * A)) ∂ν) := by
      rw [MeasureTheory.lintegral_add_left hmeas1,
        MeasureTheory.lintegral_add_left hmeas3]
    _ = (∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 1
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2) ∂ν) +
        ((∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 3
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2) ∂ν) +
          ∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 5
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 7 f)))‖ ^ 2) ∂ν) := by
      rw [lintegral_congr_ae hae1, lintegral_congr_ae hae3,
        lintegral_congr_ae hae5]
    _ ≤ ENNReal.ofReal
          (oddOneLowerConst 2 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) +
        (ENNReal.ofReal
          (oddThreeLowerConst 1 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) +
          ENNReal.ofReal
            (oddFiveLowerConst 0 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)) :=
      add_le_add h1 (add_le_add h3 h5)
    _ = ENNReal.ofReal
        (oddSevenLowerConst / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
      rw [← ENNReal.ofReal_add hconst3 hconst5,
        ← ENNReal.ofReal_add hconst1 (add_nonneg hconst3 hconst5)]
      congr 1
      dsimp [oddSevenLowerConst]
      ring

end
end UniqueGames.EldanMoshkovitz
