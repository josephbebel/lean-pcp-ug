import UniqueGames.EldanMoshkovitz.EvenSource.Zero
import UniqueGames.EldanMoshkovitz.EvenSource.TwoSphere
import UniqueGames.EldanMoshkovitz.EvenSource.FourSphere
import UniqueGames.EldanMoshkovitz.EvenSource.SixSphere
import UniqueGames.EldanMoshkovitz.LowerLeakage.Parity

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

set_option maxHeartbeats 1000000

/-!
# The lower part of the level-eight defect

Eldan–Moshkovitz (ECCC TR20-093), §6, at source degree eight. This file bounds the frame average
of the lower part of the level-eight defect,

```
∑ r < 8, ‖levelProjL2 r (levelDefect 8 f A)‖²,
```

by `evenEightLowerConst / (n (n + 2)) · ‖f‖₂²` (`lintegral_lower_level_eight_frame_le`).

The steps, in the paper's order: the odd target levels vanish by parity; the four even levels
are identified with restricted source-level squares; the squares are rewritten through the
co-isometric normal-frame projection forms; the lower Lebesgue integral is split once
measurability is available; and the target-zero, target-two, target-four and target-six bounds
are added at the common source degree.
-/

/-! ## The parity decomposition -/

/-- Every odd target level below the degree-eight defect vanishes. -/
lemma levelProjL2_levelDefect_eight_eq_zero_of_odd {m n : ℕ} {r : ℕ}
    (hr : Odd r) (hr8 : r < 8) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    levelProjL2 (n := m) r (levelDefect 8 f A hres) = 0 := by
  rw [levelProjL2_levelDefect_of_lt hr8 f A hres, neg_eq_zero]
  exact levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity A f
    (Or.inl ⟨⟨4, rfl⟩, hr⟩)

/-- The degree-eight lower aggregate is exactly the sum of the even target levels. -/
lemma sum_norm_sq_levelProjL2_levelDefect_eight {m n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∑ r ∈ Finset.range 8,
        ‖levelProjL2 (n := m) r (levelDefect 8 f A hres)‖ ^ 2 =
      ‖levelProjL2 (n := m) 0
          (levelDefect 8 f A hres)‖ ^ 2 +
        (‖levelProjL2 (n := m) 2
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2 +
        (‖levelProjL2 (n := m) 4
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2 +
        ‖levelProjL2 (n := m) 6
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2)) := by
  have h1 := levelProjL2_levelDefect_eight_eq_zero_of_odd (m := m) (r := 1)
    ⟨0, by norm_num⟩ (by norm_num) f A hres
  have h3 := levelProjL2_levelDefect_eight_eq_zero_of_odd (m := m) (r := 3)
    ⟨1, by norm_num⟩ (by norm_num) f A hres
  have h5 := levelProjL2_levelDefect_eight_eq_zero_of_odd (m := m) (r := 5)
    ⟨2, by norm_num⟩ (by norm_num) f A hres
  have h7 := levelProjL2_levelDefect_eight_eq_zero_of_odd (m := m) (r := 7)
    ⟨3, by norm_num⟩ (by norm_num) f A hres
  have h0 : levelProjL2 (n := m) 0 (levelDefect 8 f A hres) =
      -levelProjL2 (n := m) 0
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h2 : levelProjL2 (n := m) 2 (levelDefect 8 f A hres) =
      -levelProjL2 (n := m) 2
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h4 : levelProjL2 (n := m) 4 (levelDefect 8 f A hres) =
      -levelProjL2 (n := m) 4
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h6 : levelProjL2 (n := m) 6 (levelDefect 8 f A hres) =
      -levelProjL2 (n := m) 6
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ]
  rw [h1, h3, h5, h7, h0, h2, h4, h6,
    norm_neg, norm_neg, norm_neg, norm_neg]
  simp [add_assoc]

/-! ## The four measurable projection forms -/

lemma ae_ofReal_norm_sq_levelProjL2_zero_eight_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 0
          (levelDefect 8 f A (hres A))‖ ^ 2) =
      ENNReal.ofReal
        (evenZeroProjectionForm (s := 2) (barycenter 8 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [levelProjL2_levelDefect_of_lt (r := 0) (k := 8) (by norm_num) f A (hres A),
    norm_neg]
  rw [norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_even_of_normal
    (s := 2) hmn A hA hθ hAθ f]
  rw [← evenZeroProjectionForm_projPerpMatrix (s := 2)
    (barycenter (2 * 2 + 4) f) θ]
  rw [transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ]

lemma ae_ofReal_norm_sq_levelProjL2_two_eight_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 2
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2) =
      ENNReal.ofReal
        (evenTwoProjectionForm (s := 2) (barycenter 8 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 2) hmn A hA hθ hAθ f]

lemma ae_ofReal_norm_sq_levelProjL2_four_eight_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 4
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2) =
      ENNReal.ofReal
        (evenFourProjectionForm (s := 1) (barycenter 8 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 1) hmn A hA hθ hAθ f]

lemma ae_ofReal_norm_sq_levelProjL2_six_eight_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 6
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2) =
      ENNReal.ofReal
        (evenSixProjectionForm (s := 0) (barycenter 8 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_six_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 0) hmn A hA hθ hAθ f]

lemma ae_ofReal_sum_norm_sq_levelDefect_eight_eq_forms {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (∑ r ∈ Finset.range 8,
          ‖levelProjL2 (n := m) r (levelDefect 8 f A (hres A))‖ ^ 2) =
      ENNReal.ofReal
          (evenZeroProjectionForm (s := 2) (barycenter 8 f) (A.transpose * A)) +
        (ENNReal.ofReal
          (evenTwoProjectionForm (s := 2) (barycenter 8 f) (A.transpose * A)) +
          (ENNReal.ofReal
            (evenFourProjectionForm (s := 1) (barycenter 8 f) (A.transpose * A)) +
            ENNReal.ofReal
              (evenSixProjectionForm (s := 0) (barycenter 8 f) (A.transpose * A)))) := by
  filter_upwards [ae_ofReal_norm_sq_levelProjL2_zero_eight_eq_form hmn ν hν f hres,
    ae_ofReal_norm_sq_levelProjL2_two_eight_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_four_eight_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_six_eight_eq_form hmn ν hν f] with A h0 h2 h4 h6
  have h0non : 0 ≤ ‖levelProjL2 (n := m) 0
      (levelDefect 8 f A (hres A))‖ ^ 2 := sq_nonneg _
  have h2non : 0 ≤ ‖levelProjL2 (n := m) 2
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2 := sq_nonneg _
  have h4non : 0 ≤ ‖levelProjL2 (n := m) 4
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2 := sq_nonneg _
  have h6non : 0 ≤ ‖levelProjL2 (n := m) 6
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2 := sq_nonneg _
  rw [sum_norm_sq_levelProjL2_levelDefect_eight f A (hres A),
    ENNReal.ofReal_add h0non
      (add_nonneg h2non (add_nonneg h4non h6non)),
    ENNReal.ofReal_add h2non (add_nonneg h4non h6non),
    ENNReal.ofReal_add h4non h6non, h0, h2, h4, h6]

/-- The constant in the bound on the lower part of the level-eight defect: the sum of the
target-zero, target-two, target-four and target-six constants at source degree eight. -/

def evenEightLowerConst : ℝ :=
  evenZeroLowerConst 2 +
    (evenTwoLowerConst 2 +
      (evenFourLowerConst 1 + evenEightTargetSixLowerConst 0))

set_option maxHeartbeats 20000000 in
/-- Eldan–Moshkovitz §6, source degree eight: for a uniform frame law `ν` and a `0`-homogeneous
`f ∈ L²(γⁿ)`, the frame average of `∑_{r<8} ‖levelProjL2 r (levelDefect 8 f A)‖²` is at most
`evenEightLowerConst / (n (n + 2)) · ‖f‖₂²`. -/
theorem lintegral_lower_level_eight_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 8,
          ‖levelProjL2 (n := m) r (levelDefect 8 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (evenEightLowerConst / ((n : ℝ) * ((n : ℝ) + 2)) *
          ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have hmeas0 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenZeroProjectionForm (s := 2) (barycenter 8 f) (A.transpose * A))) :=
    (measurable_evenZeroProjectionForm (s := 2) (barycenter 8 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas2 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenTwoProjectionForm (s := 2) (barycenter 8 f) (A.transpose * A))) :=
    (measurable_evenTwoProjectionForm (s := 2) (barycenter 8 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas4 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenFourProjectionForm (s := 1) (barycenter 8 f) (A.transpose * A))) :=
    (measurable_evenFourProjectionForm (s := 1) (barycenter 8 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas6 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenSixProjectionForm (s := 0) (barycenter 8 f) (A.transpose * A))) :=
    (measurable_evenSixProjectionForm (s := 0) (barycenter 8 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hae_forms := ae_ofReal_sum_norm_sq_levelDefect_eight_eq_forms hmn ν hν f hres
  have hae0 := ae_ofReal_norm_sq_levelProjL2_zero_eight_eq_form hmn ν hν f hres
  have hae2 := ae_ofReal_norm_sq_levelProjL2_two_eight_eq_form hmn ν hν f
  have hae4 := ae_ofReal_norm_sq_levelProjL2_four_eight_eq_form hmn ν hν f
  have hae6 := ae_ofReal_norm_sq_levelProjL2_six_eight_eq_form hmn ν hν f
  have h0 := lintegral_levelProjL2_zero_even_frame_le
    hmn ν hν f hf hhom hres 2
  have h2 := lintegral_levelProjL2_two_even_frame_le hmn ν hν f hf hhom 2
  have h4 := lintegral_levelProjL2_four_even_frame_le hmn ν hν f hf hhom 1
  have h6 := lintegral_levelProjL2_six_even_frame_le hmn ν hν f hf hhom 0
  have hconst0 : 0 ≤ evenZeroLowerConst 2 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenZeroLowerConst
    positivity
  have hconst2 : 0 ≤ evenTwoLowerConst 2 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenTwoLowerConst
    positivity
  have hconst4 : 0 ≤ evenFourLowerConst 1 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenFourLowerConst
    positivity
  have hconst6 : 0 ≤ evenEightTargetSixLowerConst 0 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenEightTargetSixLowerConst
    positivity
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 8,
          ‖levelProjL2 (n := m) r (levelDefect 8 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, (ENNReal.ofReal
            (evenZeroProjectionForm (s := 2) (barycenter 8 f) (A.transpose * A)) +
          (ENNReal.ofReal
            (evenTwoProjectionForm (s := 2) (barycenter 8 f) (A.transpose * A)) +
            (ENNReal.ofReal
              (evenFourProjectionForm (s := 1) (barycenter 8 f) (A.transpose * A)) +
              ENNReal.ofReal
                (evenSixProjectionForm (s := 0) (barycenter 8 f) (A.transpose * A))))) ∂ν :=
      lintegral_congr_ae hae_forms
    _ = (∫⁻ A, ENNReal.ofReal
            (evenZeroProjectionForm (s := 2) (barycenter 8 f) (A.transpose * A)) ∂ν) +
        ((∫⁻ A, ENNReal.ofReal
            (evenTwoProjectionForm (s := 2) (barycenter 8 f) (A.transpose * A)) ∂ν) +
          ((∫⁻ A, ENNReal.ofReal
            (evenFourProjectionForm (s := 1) (barycenter 8 f) (A.transpose * A)) ∂ν) +
            ∫⁻ A, ENNReal.ofReal
              (evenSixProjectionForm (s := 0) (barycenter 8 f) (A.transpose * A)) ∂ν)) := by
      rw [MeasureTheory.lintegral_add_left hmeas0,
        MeasureTheory.lintegral_add_left hmeas2,
        MeasureTheory.lintegral_add_left hmeas4]
    _ = (∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 0
              (levelDefect 8 f A (hres A))‖ ^ 2) ∂ν) +
        ((∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 2
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2) ∂ν) +
          ((∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 4
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2) ∂ν) +
            ∫⁻ A, ENNReal.ofReal
              (‖levelProjL2 (n := m) 6
                (mvL2 (restrictPoly A (levelTruncMv (n := n) 8 f)))‖ ^ 2) ∂ν)) := by
      rw [lintegral_congr_ae hae0, lintegral_congr_ae hae2,
        lintegral_congr_ae hae4, lintegral_congr_ae hae6]
    _ ≤ ENNReal.ofReal
          (evenZeroLowerConst 2 / ((n : ℝ) * ((n : ℝ) + 2)) *
            ‖hf.toLp f‖ ^ 2) +
        (ENNReal.ofReal
          (evenTwoLowerConst 2 / ((n : ℝ) * ((n : ℝ) + 2)) *
            ‖hf.toLp f‖ ^ 2) +
          (ENNReal.ofReal
            (evenFourLowerConst 1 / ((n : ℝ) * ((n : ℝ) + 2)) *
              ‖hf.toLp f‖ ^ 2) +
            ENNReal.ofReal
              (evenEightTargetSixLowerConst 0 /
                ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2))) :=
      add_le_add h0 (add_le_add h2 (add_le_add h4 h6))
    _ = ENNReal.ofReal
        (evenEightLowerConst / ((n : ℝ) * ((n : ℝ) + 2)) *
          ‖hf.toLp f‖ ^ 2) := by
      rw [← ENNReal.ofReal_add hconst4 hconst6,
        ← ENNReal.ofReal_add hconst2 (add_nonneg hconst4 hconst6),
        ← ENNReal.ofReal_add hconst0
          (add_nonneg hconst2 (add_nonneg hconst4 hconst6))]
      congr 1
      dsimp [evenEightLowerConst]
      ring

end
end UniqueGames.EldanMoshkovitz
