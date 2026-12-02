import UniqueGames.EldanMoshkovitz.OddSource.One
import UniqueGames.EldanMoshkovitz.LowerLeakage.GeneralSphere
import UniqueGames.EldanMoshkovitz.OddSource.FiveSphere
import UniqueGames.EldanMoshkovitz.OddSource.SevenSphere

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-!
# Source degree nine: the lower intrinsic-level aggregate

Part of §6 of Eldan–Moshkovitz (ECCC TR20-093).  For source degree `9`, parity leaves exactly
the odd target levels `1`, `3`, `5` and `7` of `levelDefect 9 f A`.  The four sphere/frame bounds
for these levels are combined after the signed defect decomposition, the normal-frame
identification of each level as a measurable function of `Aᵀ A`, and the required measurability
facts.  The result is `lintegral_lower_level_nine_frame_le`.

This is a fixed-degree statement; it is not the arbitrary-degree lower aggregate used in
Theorem 6.1.
-/

/-! ## The exact parity decomposition -/

/-- Every even target level below the degree-nine defect vanishes. -/
lemma levelProjL2_levelDefect_nine_eq_zero_of_even {m n : ℕ} {r : ℕ}
    (hr : Even r) (hr9 : r < 9) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    levelProjL2 (n := m) r (levelDefect 9 f A hres) = 0 := by
  rw [levelProjL2_levelDefect_of_lt hr9 f A hres, neg_eq_zero]
  exact levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity A f
    (Or.inr ⟨Nat.odd_iff.mpr rfl, hr⟩)

/-- The degree-nine lower aggregate is exactly the sum of the squares of the odd target levels
`1`, `3`, `5`, `7`. -/
lemma sum_norm_sq_levelProjL2_levelDefect_nine {m n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∑ r ∈ Finset.range 9,
        ‖levelProjL2 (n := m) r (levelDefect 9 f A hres)‖ ^ 2 =
      ‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2 +
        (‖levelProjL2 (n := m) 3
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2 +
        (‖levelProjL2 (n := m) 5
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2 +
        ‖levelProjL2 (n := m) 7
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2)) := by
  have h0 := levelProjL2_levelDefect_nine_eq_zero_of_even (m := m) (r := 0)
    ⟨0, by norm_num⟩ (by norm_num) f A hres
  have h2 := levelProjL2_levelDefect_nine_eq_zero_of_even (m := m) (r := 2)
    ⟨1, by norm_num⟩ (by norm_num) f A hres
  have h4 := levelProjL2_levelDefect_nine_eq_zero_of_even (m := m) (r := 4)
    ⟨2, by norm_num⟩ (by norm_num) f A hres
  have h6 := levelProjL2_levelDefect_nine_eq_zero_of_even (m := m) (r := 6)
    ⟨3, by norm_num⟩ (by norm_num) f A hres
  have h8 := levelProjL2_levelDefect_nine_eq_zero_of_even (m := m) (r := 8)
    ⟨4, by norm_num⟩ (by norm_num) f A hres
  have h1 : levelProjL2 (n := m) 1 (levelDefect 9 f A hres) =
      -levelProjL2 (n := m) 1
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h3 : levelProjL2 (n := m) 3 (levelDefect 9 f A hres) =
      -levelProjL2 (n := m) 3
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h5 : levelProjL2 (n := m) 5 (levelDefect 9 f A hres) =
      -levelProjL2 (n := m) 5
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h7 : levelProjL2 (n := m) 7 (levelDefect 9 f A hres) =
      -levelProjL2 (n := m) 7
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  rw [h0, h2, h4, h6, h8, h1, h3, h5, h7,
    norm_neg, norm_neg, norm_neg, norm_neg]
  simp [add_assoc]

/-! ## The four measurable projection forms -/

lemma ae_ofReal_norm_sq_levelProjL2_one_nine_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2) =
      ENNReal.ofReal
        (oddOneProjectionForm (s := 4) (barycenter 9 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_oddOne_eq_projectionForm hmn A hA hθ hAθ 4 f]

lemma ae_ofReal_norm_sq_levelProjL2_three_nine_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 3
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2) =
      ENNReal.ofReal
        (oddThreeProjectionForm (s := 3) (barycenter 9 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_odd_of_normal_eq_projectionForm
    (s := 3) hmn A hA hθ hAθ f]

lemma ae_ofReal_norm_sq_levelProjL2_five_nine_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 5
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2) =
      ENNReal.ofReal
        (oddFiveProjectionForm (s := 1) (barycenter 9 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_five_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 1) hmn A hA hθ hAθ f]

lemma ae_ofReal_norm_sq_levelProjL2_seven_nine_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 7
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2) =
      ENNReal.ofReal
        (oddSevenProjectionForm (s := 0) (barycenter 9 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_seven_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 0) hmn A hA hθ hAθ f]

lemma ae_ofReal_sum_norm_sq_levelDefect_nine_eq_forms {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (∑ r ∈ Finset.range 9,
          ‖levelProjL2 (n := m) r (levelDefect 9 f A (hres A))‖ ^ 2) =
      ENNReal.ofReal
          (oddOneProjectionForm (s := 4) (barycenter 9 f) (A.transpose * A)) +
        (ENNReal.ofReal
          (oddThreeProjectionForm (s := 3) (barycenter 9 f) (A.transpose * A)) +
          (ENNReal.ofReal
            (oddFiveProjectionForm (s := 1) (barycenter 9 f) (A.transpose * A)) +
            ENNReal.ofReal
              (oddSevenProjectionForm (s := 0) (barycenter 9 f) (A.transpose * A)))) := by
  filter_upwards [ae_ofReal_norm_sq_levelProjL2_one_nine_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_three_nine_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_five_nine_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_seven_nine_eq_form hmn ν hν f] with A h1 h3 h5 h7
  have h1non : 0 ≤ ‖levelProjL2 (n := m) 1
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2 := sq_nonneg _
  have h3non : 0 ≤ ‖levelProjL2 (n := m) 3
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2 := sq_nonneg _
  have h5non : 0 ≤ ‖levelProjL2 (n := m) 5
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2 := sq_nonneg _
  have h7non : 0 ≤ ‖levelProjL2 (n := m) 7
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2 := sq_nonneg _
  rw [sum_norm_sq_levelProjL2_levelDefect_nine f A (hres A),
    ENNReal.ofReal_add h1non
      (add_nonneg h3non (add_nonneg h5non h7non)),
    ENNReal.ofReal_add h3non (add_nonneg h5non h7non),
    ENNReal.ofReal_add h5non h7non, h1, h3, h5, h7]

/-! ## The degree-nine bound -/

/-- The constant of the degree-nine lower aggregate: the sum of the constants of the odd target
levels `1`, `3`, `5`, `7` at source degree nine. -/
def oddNineLowerConst : ℝ :=
  oddOneLowerConst 3 +
    (oddThreeLowerConst 2 +
      (oddFiveLowerConst 1 + oddSevenSphereLowerConst 0))

set_option maxHeartbeats 20000000 in
/-- Source degree nine (§6 of TR20-093): for a uniform frame law and a `0`-homogeneous
`f ∈ L²(γⁿ)`, the frame average of the lower aggregate `∑_{r<9} ‖(levelDefect 9 f A)^{=r}‖²` is at
most `oddNineLowerConst / (n (n+2)) · ‖f‖₂²`. -/
theorem lintegral_lower_level_nine_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 9,
          ‖levelProjL2 (n := m) r (levelDefect 9 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (oddNineLowerConst / ((n : ℝ) * ((n : ℝ) + 2)) *
          ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have hmeas1 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (oddOneProjectionForm (s := 4) (barycenter 9 f) (A.transpose * A))) :=
    (measurable_oddOneProjectionForm (s := 4) (barycenter 9 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas3 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (oddThreeProjectionForm (s := 3) (barycenter 9 f) (A.transpose * A))) :=
    (measurable_oddThreeProjectionForm (s := 3) (barycenter 9 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas5 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (oddFiveProjectionForm (s := 1) (barycenter 9 f) (A.transpose * A))) :=
    (measurable_oddFiveProjectionForm (s := 1) (barycenter 9 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas7 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (oddSevenProjectionForm (s := 0) (barycenter 9 f) (A.transpose * A))) :=
    (measurable_oddSevenProjectionForm (s := 0) (barycenter 9 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hae_forms := ae_ofReal_sum_norm_sq_levelDefect_nine_eq_forms hmn ν hν f hres
  have hae1 := ae_ofReal_norm_sq_levelProjL2_one_nine_eq_form hmn ν hν f
  have hae3 := ae_ofReal_norm_sq_levelProjL2_three_nine_eq_form hmn ν hν f
  have hae5 := ae_ofReal_norm_sq_levelProjL2_five_nine_eq_form hmn ν hν f
  have hae7 := ae_ofReal_norm_sq_levelProjL2_seven_nine_eq_form hmn ν hν f
  have h1 := lintegral_levelProjL2_one_odd_frame_le hmn ν hν f hf hhom 3
  have h3 := lintegral_levelProjL2_three_odd_frame_le_general hmn ν hν f hf hhom 2
  have h5 := lintegral_levelProjL2_five_odd_frame_le hmn ν hν f hf hhom 1
  have h7 := lintegral_levelProjL2_seven_odd_frame_le hmn ν hν f hf hhom 0
  have hconst1 : 0 ≤ oddOneLowerConst 3 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold oddOneLowerConst
    positivity
  have hconst3 : 0 ≤ oddThreeLowerConst 2 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold oddThreeLowerConst
    positivity
  have hconst5 : 0 ≤ oddFiveLowerConst 1 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold oddFiveLowerConst
    positivity
  have hconst7 : 0 ≤ oddSevenSphereLowerConst 0 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold oddSevenSphereLowerConst
    positivity
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 9,
          ‖levelProjL2 (n := m) r (levelDefect 9 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, (ENNReal.ofReal
            (oddOneProjectionForm (s := 4) (barycenter 9 f) (A.transpose * A)) +
          (ENNReal.ofReal
            (oddThreeProjectionForm (s := 3) (barycenter 9 f) (A.transpose * A)) +
            (ENNReal.ofReal
              (oddFiveProjectionForm (s := 1) (barycenter 9 f) (A.transpose * A)) +
              ENNReal.ofReal
                (oddSevenProjectionForm (s := 0) (barycenter 9 f) (A.transpose * A))))) ∂ν :=
      lintegral_congr_ae hae_forms
    _ = (∫⁻ A, ENNReal.ofReal
            (oddOneProjectionForm (s := 4) (barycenter 9 f) (A.transpose * A)) ∂ν) +
        ((∫⁻ A, ENNReal.ofReal
            (oddThreeProjectionForm (s := 3) (barycenter 9 f) (A.transpose * A)) ∂ν) +
          ((∫⁻ A, ENNReal.ofReal
            (oddFiveProjectionForm (s := 1) (barycenter 9 f) (A.transpose * A)) ∂ν) +
            ∫⁻ A, ENNReal.ofReal
              (oddSevenProjectionForm (s := 0) (barycenter 9 f) (A.transpose * A)) ∂ν)) := by
      rw [MeasureTheory.lintegral_add_left hmeas1,
        MeasureTheory.lintegral_add_left hmeas3,
        MeasureTheory.lintegral_add_left hmeas5]
    _ = (∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 1
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2) ∂ν) +
        ((∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 3
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2) ∂ν) +
          ((∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 5
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2) ∂ν) +
            ∫⁻ A, ENNReal.ofReal
              (‖levelProjL2 (n := m) 7
                (mvL2 (restrictPoly A (levelTruncMv (n := n) 9 f)))‖ ^ 2) ∂ν)) := by
      rw [lintegral_congr_ae hae1, lintegral_congr_ae hae3,
        lintegral_congr_ae hae5, lintegral_congr_ae hae7]
    _ ≤ ENNReal.ofReal
          (oddOneLowerConst 3 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) +
        (ENNReal.ofReal
          (oddThreeLowerConst 2 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) +
          (ENNReal.ofReal
            (oddFiveLowerConst 1 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) +
            ENNReal.ofReal
              (oddSevenSphereLowerConst 0 /
                ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2))) :=
      add_le_add h1 (add_le_add h3 (add_le_add h5 h7))
    _ = ENNReal.ofReal
        (oddNineLowerConst / ((n : ℝ) * ((n : ℝ) + 2)) *
          ‖hf.toLp f‖ ^ 2) := by
      rw [← ENNReal.ofReal_add hconst5 hconst7,
        ← ENNReal.ofReal_add hconst3 (add_nonneg hconst5 hconst7),
        ← ENNReal.ofReal_add hconst1
          (add_nonneg hconst3 (add_nonneg hconst5 hconst7))]
      congr 1
      dsimp [oddNineLowerConst]
      ring

end
end UniqueGames.EldanMoshkovitz
