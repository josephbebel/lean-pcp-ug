import Gaussian.RobustBorell.Base.ScaleSplitFacts
import Gaussian.RobustBorell.DefectNonneg

/-!
# Combining the positive-defect and zero-defect cases of Theorem 1.5

Elementary facts used to state the one-function theorem (Theorem 1.5 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*) with exponent `1/4 - ε`, for `f` of mean `1/2`:

* `borellTexExponent ε = 1/4 - ε`, positive for `ε < 1/4`;
* `map_borellTex_constants` transports the constants `ρ0 < 1`, `C > 0` along an implication
  between statements;
* `borellTex_corrected_exists_of_pos_zero` and `borellTex_slack_exists_of_pos_zero` combine a
  statement for positive Borell defect `δ(f) > 0` (closeness to `Φ(⟨a,x⟩)` within
  `C (δ(f)/√(1-ρ))^{1/4-ε}`) with a statement for zero defect (closeness within every `τ > 0`).

In the zero-defect case the slack `τ` cannot be dropped:
`exists_zeroDefect_function_with_no_exact_cdfAffine_model` gives a zero-defect function at positive
`L¹` distance from every `Φ(⟨a,x⟩)`. The *corrected* form keeps the two cases separate; the
*slack* form adds `τ` to the power bound for every `f`.
-/

namespace Gaussian.RobustBorell

namespace OneFunc

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

/-- The exponent `1/4 - ε` in the power law of Theorem 1.5 of Mossel–Neeman. -/
def borellTexExponent (ε : ℝ) : ℝ :=
  1 / 4 - ε

lemma borellTexExponent_pos {ε : ℝ} (hε_lt : ε < (1 / 4 : ℝ)) :
    0 < borellTexExponent ε := by
  dsimp [borellTexExponent]
  linarith

lemma borellTexExponent_nonneg {ε : ℝ} (hε_lt : ε < (1 / 4 : ℝ)) :
    0 ≤ borellTexExponent ε := by
  exact le_of_lt (borellTexExponent_pos hε_lt)

/-- If some `ρ0 < 1`, `C > 0` satisfy `Tail₁ ρ0 C` and `Tail₁` implies `Tail₂` pointwise, then
some `ρ0 < 1`, `C > 0` satisfy `Tail₂ ρ0 C`. -/
lemma map_borellTex_constants
    {Tail₁ Tail₂ : ℝ → ℝ → Prop}
    (hexists : ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧ Tail₁ ρ0 C)
    (hmap : ∀ {ρ0 C : ℝ}, Tail₁ ρ0 C → Tail₂ ρ0 C) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧ Tail₂ ρ0 C := by
  rcases hexists with ⟨ρ0, C, hρ0_lt, hC_pos, htail⟩
  exact ⟨ρ0, C, hρ0_lt, hC_pos, hmap htail⟩

lemma borellDefect1Func_nonneg_of_borellTexData
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ}
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hρ : 0 < ρ ∧ ρ < 1)
    (h_mean : gaussianMean n f = (1 / 2 : ℝ)) :
    0 ≤ borellDefect1Func n ρ f :=
  borellDefect1Func_nonneg_of_measurable_range01_mean_half (n := n)
    (f := f) hf_meas hf_range ρ hρ h_mean

lemma borellDefect1Func_pos_of_nonneg_of_ne
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ}
    (hdef_nonneg : 0 ≤ borellDefect1Func n ρ f)
    (hdef_ne : borellDefect1Func n ρ f ≠ 0) :
    0 < borellDefect1Func n ρ f :=
  lt_of_le_of_ne hdef_nonneg (Ne.symm hdef_ne)

/-- If the Borell defect `δ(f)` is `0` and `ε < 1/4`, then `C (δ(f)/√(1-ρ))^{1/4-ε} = 0`. -/
lemma borellTexPowerTerm_eq_zero
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ C ε : ℝ}
    (hε_lt : ε < (1 / 4 : ℝ))
    (hdef0 : borellDefect1Func n ρ f = 0) :
    C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ borellTexExponent ε = 0 := by
  have hpow_pos : 0 < borellTexExponent ε := borellTexExponent_pos hε_lt
  rw [hdef0]
  rw [zero_div, Real.zero_rpow hpow_pos.ne']
  ring

/-- From a positive-defect statement (valid for `ρ > ρ0pos`) and a zero-defect statement (valid for
`ρ > ρ0zero`), the conjunction of both holds for `ρ > max ρ0pos ρ0zero`. -/
lemma borellTex_corrected_branches_of_pos_zero
    {ρ0pos ρ0zero C ε : ℝ}
    (hpos :
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0pos < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 < borellDefect1Func n ρ f →
                    ∃ a : Fin n → ℝ,
                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                        C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ borellTexExponent ε)
    (hzero :
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0zero < ρ →
                (0 < ρ ∧ ρ < 1) →
                  borellDefect1Func n ρ f = 0 →
                    ∀ {τ : ℝ}, 0 < τ →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ τ) :
    ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
      Measurable f →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
          gaussianMean n f = (1 / 2 : ℝ) →
            max ρ0pos ρ0zero < ρ →
              (0 < ρ ∧ ρ < 1) →
                ((0 < borellDefect1Func n ρ f →
                    ∃ a : Fin n → ℝ,
                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                        C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ borellTexExponent ε) ∧
                  (borellDefect1Func n ρ f = 0 →
                    ∀ {τ : ℝ}, 0 < τ →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ τ)) := by
  intro n f ρ hf_meas hf_range h_mean hρ0 hρ
  have hρ0' := max_lt_iff.mp hρ0
  constructor
  · intro hdef_pos
    exact hpos hf_meas hf_range h_mean hρ0'.1 hρ hdef_pos
  · intro hdef0 τ hτ
    exact hzero hf_meas hf_range h_mean hρ0'.2 hρ hdef0 hτ

/-- From a positive-defect statement and a zero-defect statement, for `ρ > max ρ0pos ρ0zero` and
every `τ > 0`, every mean-`1/2` measurable `[0,1]`-valued `f` with `δ(f) ≥ 0` satisfies
`‖f - Φ(⟨a, ·⟩)‖_{L¹} ≤ C (δ(f)/√(1-ρ))^{1/4-ε} + τ` for some `a`. -/
lemma exists_cdfAffine_with_slack_of_borellTex_branches
    {ρ0pos ρ0zero C ε : ℝ}
    (hε_lt : ε < (1 / 4 : ℝ))
    (hpos :
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0pos < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 < borellDefect1Func n ρ f →
                    ∃ a : Fin n → ℝ,
                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                        C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ borellTexExponent ε)
    (hzero :
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0zero < ρ →
                (0 < ρ ∧ ρ < 1) →
                  borellDefect1Func n ρ f = 0 →
                    ∀ {τ : ℝ}, 0 < τ →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ τ) :
    ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
      Measurable f →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
          gaussianMean n f = (1 / 2 : ℝ) →
            max ρ0pos ρ0zero < ρ →
              (0 < ρ ∧ ρ < 1) →
                0 ≤ borellDefect1Func n ρ f →
                  ∀ {τ : ℝ}, 0 < τ →
                    ∃ a : Fin n → ℝ,
                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                        C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^
                          borellTexExponent ε + τ := by
  intro n f ρ hf_meas hf_range h_mean hρ0 hρ hdef_nonneg τ hτ
  have hρ0' := max_lt_iff.mp hρ0
  by_cases hdef0 : borellDefect1Func n ρ f = 0
  · rcases hzero hf_meas hf_range h_mean hρ0'.2 hρ hdef0 hτ with
      ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [borellTexPowerTerm_eq_zero (n := n) (f := f) (ρ := ρ) (C := C) hε_lt hdef0]
    linarith
  · have hdef_pos : 0 < borellDefect1Func n ρ f :=
      borellDefect1Func_pos_of_nonneg_of_ne hdef_nonneg hdef0
    rcases hpos hf_meas hf_range h_mean hρ0'.1 hρ hdef_pos with
      ⟨a, ha⟩
    refine ⟨a, ?_⟩
    linarith [le_of_lt hτ]

/-- The corrected form of Theorem 1.5 with exponent `1/4 - ε`, assuming its two cases: given a
positive-defect statement (power bound with constant `C`, for `ρ > ρ0pos`) and a zero-defect
statement (closeness within every `τ > 0`, for `ρ > ρ0zero`), there are `ρ0 < 1` and `C' > 0` such
that for `ρ0 < ρ < 1` and mean-`1/2` measurable `[0,1]`-valued `f` both cases hold. The proof takes
`ρ0 = max ρ0pos ρ0zero` and `C' = C`. -/
lemma borellTex_corrected_exists_of_pos_zero
    {ε ρ0pos ρ0zero C : ℝ}
    (hρ0pos_lt : ρ0pos < 1) (hρ0zero_lt : ρ0zero < 1) (hC_pos : 0 < C)
    (hpos :
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0pos < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 < borellDefect1Func n ρ f →
                    ∃ a : Fin n → ℝ,
                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                        C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ borellTexExponent ε)
    (hzero :
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0zero < ρ →
                (0 < ρ ∧ ρ < 1) →
                  borellDefect1Func n ρ f = 0 →
                    ∀ {τ : ℝ}, 0 < τ →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ τ) :
    ∃ ρ0 C' : ℝ, ρ0 < 1 ∧ 0 < C' ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  ((0 < borellDefect1Func n ρ f →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                          C' * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^
                            borellTexExponent ε) ∧
                    (borellDefect1Func n ρ f = 0 →
                      ∀ {τ : ℝ}, 0 < τ →
                        ∃ a : Fin n → ℝ,
                          gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ τ)) := by
  refine ⟨max ρ0pos ρ0zero, C, ?_, hC_pos, ?_⟩
  · exact max_lt_iff.mpr ⟨hρ0pos_lt, hρ0zero_lt⟩
  · exact borellTex_corrected_branches_of_pos_zero (ε := ε) hpos hzero

/-- The slack form of Theorem 1.5 with exponent `1/4 - ε`, assuming the same positive-defect and
zero-defect statements as `borellTex_corrected_exists_of_pos_zero` and `ε < 1/4`: there are
`ρ0 < 1` and `C' > 0` such that for `ρ0 < ρ < 1`, every `τ > 0` and mean-`1/2` measurable
`[0,1]`-valued `f` with `δ(f) ≥ 0`, `‖f - Φ(⟨a, ·⟩)‖_{L¹} ≤ C' (δ(f)/√(1-ρ))^{1/4-ε} + τ` for
some `a`. -/
lemma borellTex_slack_exists_of_pos_zero
    {ε ρ0pos ρ0zero C : ℝ}
    (hε_lt : ε < (1 / 4 : ℝ))
    (hρ0pos_lt : ρ0pos < 1) (hρ0zero_lt : ρ0zero < 1) (hC_pos : 0 < C)
    (hpos :
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0pos < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 < borellDefect1Func n ρ f →
                    ∃ a : Fin n → ℝ,
                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                        C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ borellTexExponent ε)
    (hzero :
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0zero < ρ →
                (0 < ρ ∧ ρ < 1) →
                  borellDefect1Func n ρ f = 0 →
                    ∀ {τ : ℝ}, 0 < τ →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ τ) :
    ∃ ρ0 C' : ℝ, ρ0 < 1 ∧ 0 < C' ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 ≤ borellDefect1Func n ρ f →
                    ∀ {τ : ℝ}, 0 < τ →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                          C' * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^
                            borellTexExponent ε + τ := by
  refine ⟨max ρ0pos ρ0zero, C, ?_, hC_pos, ?_⟩
  · exact max_lt_iff.mpr ⟨hρ0pos_lt, hρ0zero_lt⟩
  · exact exists_cdfAffine_with_slack_of_borellTex_branches
      (ε := ε) hε_lt hpos hzero

end

end OneFunc

end Gaussian.RobustBorell
