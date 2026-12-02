import Gaussian.Hypercontractivity.Aeps.IntegralReduction

/-!
# Domination of the `A_ε` derivative integrand

This file bounds the Gross exponent `q(t) = 1 + e^{2t}` and its derivative on `(0, T)` by their
values at the endpoint `T`, and uses these bounds to reduce the polynomial domination of the
derivative integrand of `A_ε` (`MooGaussianAεSmoothDerivativePolynomialDomination`) to a
polynomial bound on the Ornstein–Uhlenbeck generator term along the regularized orbit
(`MooGaussianAεSmoothLocalGeneratorPolyBound`). The domination is what justifies differentiating
under the integral sign.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

/-- Uniform bound on the Gross exponent over `Set.Ioo 0 T`, with the right endpoint free.

At `T = Real.log (Real.sqrt 2)`, this specializes to `gaussianGrossQ T = 3`. -/
lemma gaussianGrossQ_le_endpoint_of_mem_Ioo
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    gaussianGrossQ s ≤ gaussianGrossQ T :=
  gaussianGrossQ_le_of_le hs.2.le

/-- Uniform bound on the derivative of the Gross exponent over `Set.Ioo 0 T`.

Since `q t = 1 + e^{2t}` we have `q' t = 2 e^{2t} = 2 (q t - 1)`, so the free-endpoint constant is
`2 * (gaussianGrossQ T - 1)`.  At `T = Real.log (Real.sqrt 2)` this is `2 * (3 - 1) = 4`. -/
lemma deriv_gaussianGrossQ_le_endpoint_of_mem_Ioo
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    deriv gaussianGrossQ s ≤ 2 * (gaussianGrossQ T - 1) := by
  rw [deriv_gaussianGrossQ_eq_two_mul_sub_one]
  have := gaussianGrossQ_le_endpoint_of_mem_Ioo hs
  linarith

lemma gaussianGrossQ_le_three_of_mem_Ioo
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2))) :
    gaussianGrossQ s ≤ 3 := by
  have := gaussianGrossQ_le_endpoint_of_mem_Ioo hs
  rwa [gaussianGrossQ_log_sqrt_two] at this

lemma deriv_gaussianGrossQ_le_four_of_mem_Ioo
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2))) :
    deriv gaussianGrossQ s ≤ 4 := by
  have := deriv_gaussianGrossQ_le_endpoint_of_mem_Ioo hs
  rw [gaussianGrossQ_log_sqrt_two] at this
  linarith

lemma abs_log_le_abs_log_eps_add_self
    {ε u : ℝ} (hε : 0 < ε) (hεu : ε ≤ u) :
    |Real.log u| ≤ |Real.log ε| + u := by
  have hu : 0 < u := lt_of_lt_of_le hε hεu
  have hlog_lower : -|Real.log ε| ≤ Real.log u := by
    have hlog_eps_le : Real.log ε ≤ Real.log u := by
      exact Real.log_le_log hε hεu
    have hneg : -|Real.log ε| ≤ Real.log ε := by
      have := neg_abs_le (Real.log ε)
      simpa using this
    linarith
  have hlog_upper : Real.log u ≤ u := by
    have h' := Real.log_le_sub_one_of_pos hu
    linarith
  have hupper : Real.log u ≤ |Real.log ε| + u := by
    calc
      Real.log u ≤ u := hlog_upper
      _ ≤ |Real.log ε| + u := by
        have : 0 ≤ |Real.log ε| := abs_nonneg _
        linarith
  have hlower : -(|Real.log ε| + u) ≤ Real.log u := by
    calc
      -(|Real.log ε| + u) = -|Real.log ε| - u := by ring
      _ ≤ -|Real.log ε| := by linarith
      _ ≤ Real.log u := hlog_lower
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Free-endpoint form of `rpow_sub_one_le_one_add_sq`: for `1 ≤ q ≤ Q`,
`u ^ (q - 1) ≤ 1 + u ^ (Q - 1)` for every `u > 0`.

`1 + u ^ (Q-1)` dominates `u ^ (q-1)` both for `u ≤ 1` (where the first summand
does the work, using `0 ≤ q - 1`) and for `u ≥ 1` (where the second does, using `q - 1 ≤ Q - 1`).
`rpow_sub_one_le_one_add_sq` is the case `Q = 3`. -/
lemma rpow_sub_one_le_one_add_rpow
    {u q Q : ℝ} (hu : 0 < u) (hq1 : 1 ≤ q) (hqQ : q ≤ Q) :
    u ^ (q - 1) ≤ 1 + u ^ (Q - 1) := by
  by_cases hu1 : u ≤ 1
  · have h_nonneg : 0 ≤ u := le_of_lt hu
    have hpow_le_one : u ^ (q - 1) ≤ 1 := by
      apply Real.rpow_le_one h_nonneg hu1
      linarith
    linarith [Real.rpow_nonneg h_nonneg (Q - 1)]
  · have hu_ge1 : 1 ≤ u := le_of_lt (lt_of_not_ge hu1)
    have hpow_le_sq : u ^ (q - 1) ≤ u ^ (Q - 1) := by
      apply Real.rpow_le_rpow_of_exponent_le hu_ge1
      linarith
    linarith [Real.rpow_nonneg (le_of_lt hu) (Q - 1)]

lemma rpow_sub_one_le_one_add_sq
    {u q : ℝ} (hu : 0 < u) (hq1 : 1 ≤ q) (hq2 : q ≤ 3) :
    u ^ (q - 1) ≤ 1 + u ^ (2 : ℝ) := by
  have h := rpow_sub_one_le_one_add_rpow (u := u) (q := q) (Q := 3) hu hq1 hq2
  have h3 : (3 : ℝ) - 1 = (2 : ℝ) := by norm_num
  rwa [h3] at h

/-- Polynomial domination of the Ornstein–Uhlenbeck generator term along the regularized orbit:
for every smooth input `f`, `ε > 0` and `t ∈ (0, T)` there are `C` and `m ≥ 0` with
`|L(P_s f + ε)(x)| ≤ C (1 + ‖x‖^m)` for all `x` and all `s` in the ball of radius
`gaussianGrossLocalRadius T t` around `t`. Proved as
`mooGaussianAεSmoothLocalGeneratorPolyBound_theorem`. -/
def MooGaussianAεSmoothLocalGeneratorPolyBound (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∃ C m : ℝ, 0 ≤ m ∧
        ∀ x : Gaussian.GaussianSpaceEuc n, ∀ s ∈ Metric.ball t (gaussianGrossLocalRadius T t),
          |Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x| ≤ C * (1 + ‖x.ofLp‖ ^ m)

/-- A polynomial bound on the generator term gives polynomial domination of the derivative
integrand of `A_ε`, locally uniformly in time. -/
theorem mooGaussianAεSmoothDerivativePolynomialDomination_of_generator
    (hgen : MooGaussianAεSmoothLocalGeneratorPolyBound T) :
    MooGaussianAεSmoothDerivativePolynomialDomination T := by
  intro n f ε hsmooth hε t ht
  obtain ⟨CLu, mLu, hmLu, hLu⟩ := hgen (n := n) f ε hsmooth hε t ht
  have hQ1 : 1 < gaussianGrossQ T := gaussianGrossQ_one_lt T
  refine ⟨2 * (gaussianGrossQ T - 1) *
        ((1 + ε) ^ gaussianGrossQ T * (|Real.log ε| + (1 + ε))) +
      gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * |CLu|,
    mLu, hmLu, ?_⟩
  intro x s hs
  have hsIoo : s ∈ Set.Ioo (0 : ℝ) T :=
    mem_Ioo_of_mem_gaussianGrossLocalBall ht hs
  have hu_range :
      0 ≤ gaussianUεEuc n f ε s x ∧ gaussianUεEuc n f ε s x ≤ 1 + ε := by
    have hPt := ornsteinUhlenbeck'_range_01 (n := n) (f := f) (hf := hsmooth.range) s x.ofLp
    constructor <;> dsimp [gaussianUεEuc, gaussianUε] <;> linarith
  have hu_ge_eps : ε ≤ gaussianUεEuc n f ε s x := by
    dsimp [gaussianUεEuc, gaussianUε]
    have hPt := ornsteinUhlenbeck'_range_01 (n := n) (f := f) (hf := hsmooth.range) s x.ofLp
    linarith
  have hu_pos : 0 < gaussianUεEuc n f ε s x := lt_of_lt_of_le hε hu_ge_eps
  have hq_le3 : gaussianGrossQ s ≤ gaussianGrossQ T :=
    gaussianGrossQ_le_endpoint_of_mem_Ioo hsIoo
  have hq_ge1 : 1 ≤ gaussianGrossQ s := by
    linarith [gaussianGrossQ_one_lt s]
  have hdu_le4 : deriv gaussianGrossQ s ≤ 2 * (gaussianGrossQ T - 1) :=
    deriv_gaussianGrossQ_le_endpoint_of_mem_Ioo hsIoo
  have hlog :
      |Real.log (gaussianUεEuc n f ε s x)| ≤ |Real.log ε| + (1 + ε) := by
    calc
      |Real.log (gaussianUεEuc n f ε s x)|
          ≤ |Real.log ε| + gaussianUεEuc n f ε s x :=
            abs_log_le_abs_log_eps_add_self hε hu_ge_eps
      _ ≤ |Real.log ε| + (1 + ε) := by linarith
  have hu_rpow_le :
      (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s ≤ (1 + ε) ^ gaussianGrossQ T := by
    have hu_nonneg : 0 ≤ gaussianUεEuc n f ε s x := le_of_lt hu_pos
    have hu_le : gaussianUεEuc n f ε s x ≤ 1 + ε := hu_range.2
    have hq_nonneg : 0 ≤ gaussianGrossQ s := by
      linarith [gaussianGrossQ_one_lt s]
    calc
      (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s
          ≤ (1 + ε) ^ gaussianGrossQ s := by
            exact Real.rpow_le_rpow hu_nonneg hu_le hq_nonneg
      _ ≤ (1 + ε) ^ gaussianGrossQ T := by
            exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ε) hq_le3
  have hterm1 :
      ‖deriv gaussianGrossQ s *
          (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s *
          Real.log (gaussianUεEuc n f ε s x)‖
        ≤ 2 * (gaussianGrossQ T - 1) *
            ((1 + ε) ^ gaussianGrossQ T * (|Real.log ε| + (1 + ε))) := by
    have hdu_nonneg : 0 ≤ deriv gaussianGrossQ s := by
      rw [deriv_gaussianGrossQ]
      positivity
    have hA : |deriv gaussianGrossQ s| ≤ 2 * (gaussianGrossQ T - 1) := by
      rw [abs_of_nonneg]
      · exact hdu_le4
      · exact hdu_nonneg
    have hB : |(gaussianUεEuc n f ε s x) ^ gaussianGrossQ s| ≤ (1 + ε) ^ gaussianGrossQ T := by
      rw [abs_of_nonneg]
      · exact hu_rpow_le
      · exact Real.rpow_nonneg (le_of_lt hu_pos) _
    have hC : |Real.log (gaussianUεEuc n f ε s x)| ≤ |Real.log ε| + (1 + ε) := hlog
    calc
      ‖deriv gaussianGrossQ s *
            (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s *
            Real.log (gaussianUεEuc n f ε s x)‖
          = |deriv gaussianGrossQ s| *
              |(gaussianUεEuc n f ε s x) ^ gaussianGrossQ s| *
              |Real.log (gaussianUεEuc n f ε s x)| := by
                rw [Real.norm_eq_abs, abs_mul, abs_mul]
      _ ≤ 2 * (gaussianGrossQ T - 1) * (1 + ε) ^ gaussianGrossQ T *
            (|Real.log ε| + (1 + ε)) := by
            gcongr
      _ = 2 * (gaussianGrossQ T - 1) *
            ((1 + ε) ^ gaussianGrossQ T * (|Real.log ε| + (1 + ε))) := by ring
  have hu_pow_le :
      (gaussianUεEuc n f ε s x) ^ (gaussianGrossQ s - 1) ≤ 1 + (1 + ε) ^ (gaussianGrossQ T - 1) := by
    have h1 := rpow_sub_one_le_one_add_rpow hu_pos hq_ge1 hq_le3
    have hu_sq_le :
        (gaussianUεEuc n f ε s x) ^ (gaussianGrossQ T - 1) ≤
          (1 + ε) ^ (gaussianGrossQ T - 1) := by
      exact Real.rpow_le_rpow (le_of_lt hu_pos) hu_range.2 (by linarith)
    linarith
  have hterm2 :
      ‖gaussianGrossQ s *
          (gaussianUεEuc n f ε s x) ^ (gaussianGrossQ s - 1) *
          Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x‖
        ≤ gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * (|CLu| * (1 + ‖x.ofLp‖ ^ mLu)) := by
    have hA : |gaussianGrossQ s| ≤ gaussianGrossQ T := by
      rw [abs_of_nonneg]
      · exact hq_le3
      · positivity
    have hB : |(gaussianUεEuc n f ε s x) ^ (gaussianGrossQ s - 1)| ≤ 1 + (1 + ε) ^ (gaussianGrossQ T - 1) := by
      rw [abs_of_nonneg]
      · exact hu_pow_le
      · exact Real.rpow_nonneg (le_of_lt hu_pos) _
    have hpoly : 0 ≤ 1 + ‖x.ofLp‖ ^ mLu := by positivity
    have hC : |Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x| ≤ |CLu| * (1 + ‖x.ofLp‖ ^ mLu) := by
      calc
        |Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x| ≤ CLu * (1 + ‖x.ofLp‖ ^ mLu) := hLu x s hs
        _ ≤ |CLu| * (1 + ‖x.ofLp‖ ^ mLu) := by
          gcongr
          exact le_abs_self CLu
    calc
      ‖gaussianGrossQ s *
            (gaussianUεEuc n f ε s x) ^ (gaussianGrossQ s - 1) *
            Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x‖
          = |gaussianGrossQ s| *
              |(gaussianUεEuc n f ε s x) ^ (gaussianGrossQ s - 1)| *
              |Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x| := by
                rw [Real.norm_eq_abs, abs_mul, abs_mul]
      _ ≤ gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * (|CLu| * (1 + ‖x.ofLp‖ ^ mLu)) := by
            gcongr
  calc
    ‖gaussianAεPointwiseDerivIntegrand n f ε s x‖
        ≤ ‖deriv gaussianGrossQ s *
            (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s *
            Real.log (gaussianUεEuc n f ε s x)‖ +
          ‖gaussianGrossQ s *
            (gaussianUεEuc n f ε s x) ^ (gaussianGrossQ s - 1) *
            Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x‖ := by
            simpa [gaussianAεPointwiseDerivIntegrand] using
              (norm_add_le
                (deriv gaussianGrossQ s *
                  (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s *
                  Real.log (gaussianUεEuc n f ε s x))
                (gaussianGrossQ s *
                  (gaussianUεEuc n f ε s x) ^ (gaussianGrossQ s - 1) *
                  Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x))
    _ ≤ 2 * (gaussianGrossQ T - 1) * ((1 + ε) ^ gaussianGrossQ T * (|Real.log ε| + (1 + ε))) +
          gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * (|CLu| * (1 + ‖x.ofLp‖ ^ mLu)) := by
            gcongr
    _ ≤
        (2 * (gaussianGrossQ T - 1) * ((1 + ε) ^ gaussianGrossQ T * (|Real.log ε| + (1 + ε))) +
          gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * |CLu|) * (1 + ‖x.ofLp‖ ^ mLu) := by
            set A : ℝ := 2 * (gaussianGrossQ T - 1) * ((1 + ε) ^ gaussianGrossQ T * (|Real.log ε| + (1 + ε)))
            set B : ℝ := gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * |CLu|
            have hA_nonneg : 0 ≤ A := by
              dsimp [A]
              have h1 : (0:ℝ) ≤ 2 * (gaussianGrossQ T - 1) := by linarith
              have h2 : (0:ℝ) ≤ (1 + ε) ^ gaussianGrossQ T :=
                Real.rpow_nonneg (by linarith) _
              have h3 : (0:ℝ) ≤ |Real.log ε| + (1 + ε) := by
                have := abs_nonneg (Real.log ε); linarith
              positivity
            have hpow_nonneg : 0 ≤ ‖x.ofLp‖ ^ mLu := by positivity
            calc
              A + gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * (|CLu| * (1 + ‖x.ofLp‖ ^ mLu))
                  = A + B * (1 + ‖x.ofLp‖ ^ mLu) := by
                      dsimp [B]
                      ring
              _ ≤ (A + B) * (1 + ‖x.ofLp‖ ^ mLu) := by
                    nlinarith [hA_nonneg, hpow_nonneg]
              _ = (2 * (gaussianGrossQ T - 1) * ((1 + ε) ^ gaussianGrossQ T * (|Real.log ε| + (1 + ε))) +
                    gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * |CLu|) * (1 + ‖x.ofLp‖ ^ mLu) := by
                    dsimp [A, B]
