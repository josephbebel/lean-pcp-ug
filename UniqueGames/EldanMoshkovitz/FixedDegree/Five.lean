import UniqueGames.EldanMoshkovitz.LowerLeakage.FiveOne
import UniqueGames.EldanMoshkovitz.LowerLeakage.Parity

/-!
# The lower levels of the degree-five defect

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), §6.
For source degree `k = 5`, the level defect `levelDefect 5 f A` is a function on `ℝᵐ`, and its
Hermite levels `r = 0, 1, 2, 3, 4` lie below the top level `5`. Since `5` is odd, the even levels
`r = 0, 2, 4` vanish identically (`levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity`),
so the sum of the squared norms of the lower levels is the sum of two terms, bounded by

* `lintegral_levelProjL2_one_five_frame_le` (`r = 1`, constant `7350 / 1600 = 147/32`), and
* `lintegral_levelProjL2_three_odd_frame_le` (`r = 3`, constant `1058400 / (6 · 120²) = 49/4`),

over the common denominator `n (n + 2)`; the sum of the constants is `147/32 + 392/32 = 539/32`.

Main result: `UniqueGames.EldanMoshkovitz.lintegral_lower_level_five_frame_le`.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-! ## The even target levels of an odd source level vanish -/

/-- Every even level below the top of the degree-five defect vanishes: the restricted degree-five
part is odd under `x ↦ -x`, so it has no even Hermite component. -/
lemma levelProjL2_levelDefect_five_eq_zero_of_even {m n : ℕ} {r : ℕ}
    (hr : Even r) (hr5 : r < 5) (f : (Fin n → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    levelProjL2 (n := m) r (levelDefect 5 f A hres) = 0 := by
  rw [levelProjL2_levelDefect_of_lt hr5 f A hres, neg_eq_zero]
  exact levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity A f
    (Or.inr ⟨Nat.odd_iff.mpr rfl, hr⟩)

/-- Pointwise, the sum of the squared norms of the levels `r < 5` of the degree-five defect is the
sum of the `r = 1` and `r = 3` terms. -/
lemma sum_norm_sq_levelProjL2_levelDefect_five {m n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hres : MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∑ r ∈ Finset.range 5, ‖levelProjL2 (n := m) r (levelDefect 5 f A hres)‖ ^ 2 =
      ‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2 +
        ‖levelProjL2 (n := m) 3
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2 := by
  have h0 := levelProjL2_levelDefect_five_eq_zero_of_even (m := m) (r := 0)
    ⟨0, by norm_num⟩ (by norm_num) f A hres
  have h2 := levelProjL2_levelDefect_five_eq_zero_of_even (m := m) (r := 2)
    ⟨1, by norm_num⟩ (by norm_num) f A hres
  have h4 := levelProjL2_levelDefect_five_eq_zero_of_even (m := m) (r := 4)
    ⟨2, by norm_num⟩ (by norm_num) f A hres
  have h1 : levelProjL2 (n := m) 1 (levelDefect 5 f A hres) =
      -levelProjL2 (n := m) 1 (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  have h3 : levelProjL2 (n := m) 3 (levelDefect 5 f A hres) =
      -levelProjL2 (n := m) 3 (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f))) :=
    levelProjL2_levelDefect_of_lt (by norm_num) f A hres
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ]
  rw [h0, h2, h4, h1, h3, norm_neg, norm_neg]
  simp

/-! ## The two remaining levels as measurable functions of `Aᵀ A` -/

/-- The `r = 1` restricted square is a.e. the fixed projection form of `Aᵀ A`. -/
lemma ae_ofReal_norm_sq_levelProjL2_one_five_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 1
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2) =
      ENNReal.ofReal
        (fiveOneProjectionForm (barycenter 5 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  rw [norm_sq_fiveOne_eq_projectionForm hmn A hA hθ hAθ f]

/-- The `r = 3` restricted square is a.e. the fixed odd projection form of `Aᵀ A`. -/
lemma ae_ofReal_norm_sq_levelProjL2_three_five_eq_form {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (‖levelProjL2 (n := m) 3
          (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2) =
      ENNReal.ofReal
        (oddThreeProjectionForm (s := 1) (barycenter 5 f) (A.transpose * A)) := by
  filter_upwards [hν.coisometry] with A hA
  obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
  have h : ‖levelProjL2 (n := m) 3
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2 =
      oddThreeProjectionForm (s := 1) (barycenter 5 f) (A.transpose * A) :=
    norm_sq_levelProjL2_three_restrictPoly_levelTruncMv_odd_of_normal_eq_projectionForm
      hmn A hA hθ hAθ 1 f
  rw [h]

/-- Almost everywhere, the sum of the lower levels of the degree-five defect is a sum of two
measurable functions of `Aᵀ A`. This makes `∫⁻` additive on it. -/
lemma ae_ofReal_sum_norm_sq_levelDefect_five_eq_forms {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∀ᵐ A ∂ν, ENNReal.ofReal
        (∑ r ∈ Finset.range 5,
          ‖levelProjL2 (n := m) r (levelDefect 5 f A (hres A))‖ ^ 2) =
      ENNReal.ofReal
          (fiveOneProjectionForm (barycenter 5 f) (A.transpose * A)) +
        ENNReal.ofReal
          (oddThreeProjectionForm (s := 1) (barycenter 5 f) (A.transpose * A)) := by
  filter_upwards [ae_ofReal_norm_sq_levelProjL2_one_five_eq_form hmn ν hν f,
    ae_ofReal_norm_sq_levelProjL2_three_five_eq_form hmn ν hν f] with A h1 h3
  rw [sum_norm_sq_levelProjL2_levelDefect_five f A (hres A),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), h1, h3]

/-! ## The constant -/

/-- `147/32 + 49/4 = 539/32`: the two constants over the common denominator `n (n + 2)`. -/
lemma five_lower_constant_add {n : ℕ} (hn : 0 < n) (X : ℝ) :
    (1600 * (n : ℝ) * ((n : ℝ) + 2))⁻¹ * (7350 * X) +
        (Nat.factorial 3 : ℝ)⁻¹ * ((Nat.factorial 5 : ℝ)⁻¹) ^ 2 *
          (1058400 / ((n : ℝ) * ((n : ℝ) + 2)) * X) =
      ((539 : ℝ) / 32) / ((n : ℝ) * ((n : ℝ) + 2)) * X := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have h5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [h3, h5]
  field_simp
  ring

/-! ## The bound on the lower levels -/

/-- **TR20-093 §6, source degree five: the lower levels of the degree-five defect.** For a uniform
frame law `ν` with `m + 1 = n` and a `0`-homogeneous `f ∈ L²(γⁿ)`,

`∫⁻ ∑_{r < 5} ‖(levelDefect 5 f A)^{=r}‖² dν ≤ (539/32) ‖f‖₂² / (n (n + 2))`.

The even levels vanish by parity, so this is the sum of the `r = 1` and `r = 3` bounds, with
constant `147/32 + 49/4 = 539/32`. The top level `r = 5` of `levelDefect 5` is not included; it is
bounded separately, by the `Q₅` term of the paper (`Qk 5 f`). -/
theorem lintegral_lower_level_five_frame_le {m n : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 5,
          ‖levelProjL2 (n := m) r (levelDefect 5 f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal
        (((539 : ℝ) / 32) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hn : 0 < n := by omega
  have hmeas1 : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (fiveOneProjectionForm (barycenter 5 f) (A.transpose * A))) :=
    (measurable_fiveOneProjectionForm (barycenter 5 f)).ennreal_ofReal.comp
      (measurable_transpose_mul_self (m := m) (n := n))
  have h1 := lintegral_levelProjL2_one_five_frame_le hmn ν hν f hf hhom
  have h3 := lintegral_levelProjL2_three_odd_frame_le hmn ν hν f hf hhom
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 5,
          ‖levelProjL2 (n := m) r (levelDefect 5 f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, (ENNReal.ofReal
            (fiveOneProjectionForm (barycenter 5 f) (A.transpose * A)) +
          ENNReal.ofReal
            (oddThreeProjectionForm (s := 1) (barycenter 5 f)
              (A.transpose * A))) ∂ν :=
      lintegral_congr_ae
        (ae_ofReal_sum_norm_sq_levelDefect_five_eq_forms hmn ν hν f hres)
    _ = (∫⁻ A, ENNReal.ofReal
            (fiveOneProjectionForm (barycenter 5 f) (A.transpose * A)) ∂ν) +
        ∫⁻ A, ENNReal.ofReal
            (oddThreeProjectionForm (s := 1) (barycenter 5 f)
              (A.transpose * A)) ∂ν := by
      rw [MeasureTheory.lintegral_add_left hmeas1]
    _ = (∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 1
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2) ∂ν) +
        ∫⁻ A, ENNReal.ofReal
            (‖levelProjL2 (n := m) 3
              (mvL2 (restrictPoly A (levelTruncMv (n := n) 5 f)))‖ ^ 2) ∂ν := by
      rw [lintegral_congr_ae
          (ae_ofReal_norm_sq_levelProjL2_one_five_eq_form hmn ν hν f),
        lintegral_congr_ae
          (ae_ofReal_norm_sq_levelProjL2_three_five_eq_form hmn ν hν f)]
    _ ≤ ENNReal.ofReal
          ((1600 * (n : ℝ) * ((n : ℝ) + 2))⁻¹ * (7350 * ‖hf.toLp f‖ ^ 2)) +
        ENNReal.ofReal
          ((Nat.factorial 3 : ℝ)⁻¹ * ((Nat.factorial 5 : ℝ)⁻¹) ^ 2 *
            (1058400 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2)) :=
      add_le_add h1 h3
    _ = ENNReal.ofReal
        (((539 : ℝ) / 32) / ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact congrArg ENNReal.ofReal (five_lower_constant_add hn _)

end
end UniqueGames.EldanMoshkovitz
