import UniqueGames.EldanMoshkovitz.EvenSource.Zero
import UniqueGames.EldanMoshkovitz.EvenSource.TwoSphere
import UniqueGames.EldanMoshkovitz.EvenSource.FourSphere
import UniqueGames.EldanMoshkovitz.LowerLeakage.Parity

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

set_option maxHeartbeats 1000000

/-!
# Source degree six: the lower intrinsic-level aggregate

Part of §6 of Eldan–Moshkovitz (ECCC TR20-093).  The quantity bounded is the lower aggregate

```
∑ r < 6, ‖levelProjL2 r (levelDefect 6 f A)‖²
```

averaged over a uniform frame law.  In the order of the paper: the odd target levels vanish by
parity; each surviving level `0, 2, 4` is identified with the square of the corresponding level of
the restricted degree-six part; the three squares are rewritten through the normal-frame
evaluation as measurable functions of `Aᵀ A`; the integral is split; and the target-zero,
target-two and target-four bounds are applied.  The result is
`lintegral_lower_level_six_frame_le`.  Source tuple sums and coefficient squares are never
expanded into individual frequencies.
-/

/-! ## The source-level decomposition -/

/-- The degree-six lower aggregate has exactly the even target levels `0`, `2`, and `4`. -/
lemma sum_norm_sq_levelProjL2_levelDefect_six {m n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∑ r ∈ Finset.range 6,
        ‖levelProjL2 (n := m) r (levelDefect 6 f A hres)‖ ^ 2 =
      ‖levelProjL2 (n := m) 0
          (levelDefect 6 f A hres)‖ ^ 2 +
        ‖levelProjL2 (n := m) 2
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 6 f)))‖ ^ 2 +
        ‖levelProjL2 (n := m) 4
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 6 f)))‖ ^ 2 := by
  have h1 : levelProjL2 (n := m) 1 (levelDefect 6 f A hres) = 0 := by
    rw [levelProjL2_levelDefect_of_lt (r := 1) (k := 6) (by norm_num) f A hres,
      neg_eq_zero]
    exact levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity A f
      (Or.inl ⟨⟨3, rfl⟩, ⟨0, by norm_num⟩⟩)
  have h3 : levelProjL2 (n := m) 3 (levelDefect 6 f A hres) = 0 := by
    rw [levelProjL2_levelDefect_of_lt (r := 3) (k := 6) (by norm_num) f A hres,
      neg_eq_zero]
    exact levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity A f
      (Or.inl ⟨⟨3, rfl⟩, ⟨1, by norm_num⟩⟩)
  have h5 : levelProjL2 (n := m) 5 (levelDefect 6 f A hres) = 0 := by
    rw [levelProjL2_levelDefect_of_lt (r := 5) (k := 6) (by norm_num) f A hres,
      neg_eq_zero]
    exact levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity A f
      (Or.inl ⟨⟨3, rfl⟩, ⟨2, by norm_num⟩⟩)
  have h2 : levelProjL2 (n := m) 2 (levelDefect 6 f A hres) =
      -levelProjL2 (n := m) 2
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 6 f))) :=
    levelProjL2_levelDefect_of_lt (r := 2) (k := 6) (by norm_num) f A hres
  have h4 : levelProjL2 (n := m) 4 (levelDefect 6 f A hres) =
      -levelProjL2 (n := m) 4
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 6 f))) :=
    levelProjL2_levelDefect_of_lt (r := 4) (k := 6) (by norm_num) f A hres
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  rw [h1, h3, h5, h2, h4, norm_neg, norm_neg]
  simp [add_assoc]

/-! ## The frame-law aggregate -/

/-- The constant of the degree-six lower aggregate: the sum of the target-level-zero, -two and
-four constants at source degree six. -/
def evenSixLowerConst : ℝ :=
  evenZeroLowerConst 1 + evenTwoLowerConst 1 + evenFourLowerConst 0

set_option maxHeartbeats 1000000 in
lemma ae_ofReal_levelProjL2_zero_levelDefect_six_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 0
          (levelDefect 6 f A (hres A))‖ ^ 2) =
      ENNReal.ofReal
        (evenZeroProjectionForm (s := 1) (barycenter 6 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [levelProjL2_levelDefect_of_lt (r := 0) (k := 6) (by norm_num) f A (hres A),
    norm_neg]
  rw [norm_sq_levelProjL2_zero_restrictPoly_levelTruncMv_even_of_normal
    (s := 1) hmn A hA hθ hAθ f]
  rw [← evenZeroProjectionForm_projPerpMatrix (s := 1)
    (barycenter (2 * 1 + 4) f) θ]
  rw [transpose_mul_self_eq_projPerpMatrix hA hmn hθ hAθ]

set_option maxHeartbeats 1000000 in
lemma ae_ofReal_levelProjL2_two_levelTrunc_six_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 2
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 6 f)))‖ ^ 2) =
      ENNReal.ofReal
        (evenTwoProjectionForm (s := 1) (barycenter 6 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_two_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 1) hmn A hA hθ hAθ f]

set_option maxHeartbeats 1000000 in
lemma ae_ofReal_levelProjL2_four_levelTrunc_six_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 4
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 6 f)))‖ ^ 2) =
      ENNReal.ofReal
        (evenFourProjectionForm (s := 0) (barycenter 6 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_levelProjL2_four_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
    (s := 0) hmn A hA hθ hAθ f]

set_option maxHeartbeats 1200000 in
lemma ae_ofReal_sum_norm_sq_levelDefect_six_eq_forms {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (∑ r ∈ Finset.range 6,
          ‖levelProjL2 (n := m) r (levelDefect 6 f A (hres A))‖ ^ 2) =
      ENNReal.ofReal
          (evenZeroProjectionForm (s := 1) (barycenter 6 f) (A.transpose * A)) +
        (ENNReal.ofReal
          (evenTwoProjectionForm (s := 1) (barycenter 6 f) (A.transpose * A)) +
          ENNReal.ofReal
            (evenFourProjectionForm (s := 0) (barycenter 6 f) (A.transpose * A))) := by
  filter_upwards [
    ae_ofReal_levelProjL2_zero_levelDefect_six_eq_form hmn ν hν f hres,
    ae_ofReal_levelProjL2_two_levelTrunc_six_eq_form hmn ν hν f,
    ae_ofReal_levelProjL2_four_levelTrunc_six_eq_form hmn ν hν f] with A h0 h2 h4
  have h0non : 0 ≤ ‖levelProjL2 (n := m) 0
      (levelDefect 6 f A (hres A))‖ ^ 2 := sq_nonneg _
  have h2non : 0 ≤ ‖levelProjL2 (n := m) 2
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 6 f)))‖ ^ 2 := sq_nonneg _
  have h4non : 0 ≤ ‖levelProjL2 (n := m) 4
      (mvL2 (restrictPoly A (levelTruncMv (n := n) 6 f)))‖ ^ 2 := sq_nonneg _
  rw [sum_norm_sq_levelProjL2_levelDefect_six f A (hres A),
    ENNReal.ofReal_add (add_nonneg h0non h2non) h4non,
    ENNReal.ofReal_add h0non h2non, h0, h2, h4]
  simp [add_assoc]

set_option maxHeartbeats 2000000 in
/-- Source degree six (§6 of TR20-093): for a uniform frame law and a `0`-homogeneous
`f ∈ L²(γⁿ)`, the frame average of the lower aggregate `∑_{r<6} ‖(levelDefect 6 f A)^{=r}‖²` is at
most `evenSixLowerConst / (n (n+2)) · ‖f‖₂²`. -/
theorem lintegral_lower_level_six_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 6,
          ‖levelProjL2 (n := m) r (levelDefect 6 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (evenSixLowerConst / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have hmeas0 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenZeroProjectionForm (s := 1) (barycenter 6 f) (A.transpose * A))) :=
    (measurable_evenZeroProjectionForm (s := 1) (barycenter 6 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas2 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenTwoProjectionForm (s := 1) (barycenter 6 f) (A.transpose * A))) :=
    (measurable_evenTwoProjectionForm (s := 1) (barycenter 6 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hmeas4 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (evenFourProjectionForm (s := 0) (barycenter 6 f) (A.transpose * A))) :=
    (measurable_evenFourProjectionForm (s := 0) (barycenter 6 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have hae_forms := ae_ofReal_sum_norm_sq_levelDefect_six_eq_forms hmn ν hν f hres
  have h0 := lintegral_levelProjL2_zero_even_frame_le
    hmn ν hν f hf hhom hres 1
  have h2 := lintegral_levelProjL2_two_even_frame_le hmn ν hν f hf hhom 1
  have h4 := lintegral_levelProjL2_four_even_frame_le hmn ν hν f hf hhom 0
  have hconst0 : 0 ≤ evenZeroLowerConst 1 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenZeroLowerConst
    positivity
  have hconst2 : 0 ≤ evenTwoLowerConst 1 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenTwoLowerConst
    positivity
  have hconst4 : 0 ≤ evenFourLowerConst 0 /
      ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 := by
    unfold evenFourLowerConst
    positivity
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 6,
          ‖levelProjL2 (n := m) r (levelDefect 6 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, (ENNReal.ofReal
            (evenZeroProjectionForm (s := 1) (barycenter 6 f) (A.transpose * A)) +
          (ENNReal.ofReal
            (evenTwoProjectionForm (s := 1) (barycenter 6 f) (A.transpose * A)) +
            ENNReal.ofReal
              (evenFourProjectionForm (s := 0) (barycenter 6 f) (A.transpose * A)))) ∂ν :=
      lintegral_congr_ae hae_forms
    _ = (∫⁻ A, ENNReal.ofReal
            (evenZeroProjectionForm (s := 1) (barycenter 6 f) (A.transpose * A)) ∂ν) +
        ((∫⁻ A, ENNReal.ofReal
            (evenTwoProjectionForm (s := 1) (barycenter 6 f) (A.transpose * A)) ∂ν) +
          ∫⁻ A, ENNReal.ofReal
            (evenFourProjectionForm (s := 0) (barycenter 6 f) (A.transpose * A)) ∂ν) := by
      rw [MeasureTheory.lintegral_add_left hmeas0,
        MeasureTheory.lintegral_add_left hmeas2]
    _ = (∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 0
              (levelDefect 6 f A (hres A))‖ ^ 2) ∂ν) +
        ((∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 2
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 6 f)))‖ ^ 2) ∂ν) +
          ∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 4
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 6 f)))‖ ^ 2) ∂ν) := by
      rw [lintegral_congr_ae
          (ae_ofReal_levelProjL2_zero_levelDefect_six_eq_form hmn ν hν f hres),
        lintegral_congr_ae
          (ae_ofReal_levelProjL2_two_levelTrunc_six_eq_form hmn ν hν f),
        lintegral_congr_ae
          (ae_ofReal_levelProjL2_four_levelTrunc_six_eq_form hmn ν hν f)]
    _ ≤ ENNReal.ofReal
          (evenZeroLowerConst 1 / ((n : ℝ) * ((n : ℝ) + 2)) *
            ‖hf.toLp f‖ ^ 2) +
        (ENNReal.ofReal
          (evenTwoLowerConst 1 / ((n : ℝ) * ((n : ℝ) + 2)) *
            ‖hf.toLp f‖ ^ 2) +
          ENNReal.ofReal
            (evenFourLowerConst 0 / ((n : ℝ) * ((n : ℝ) + 2)) *
              ‖hf.toLp f‖ ^ 2)) :=
      add_le_add h0 (add_le_add h2 h4)
    _ = ENNReal.ofReal
        (evenSixLowerConst / ((n : ℝ) * ((n : ℝ) + 2)) *
          ‖hf.toLp f‖ ^ 2) := by
      rw [← ENNReal.ofReal_add hconst2 hconst4,
        ← ENNReal.ofReal_add hconst0 (add_nonneg hconst2 hconst4)]
      congr 1
      dsimp [evenSixLowerConst]
      ring

end
end UniqueGames.EldanMoshkovitz
