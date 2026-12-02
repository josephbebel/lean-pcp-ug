import Gaussian.RobustBorell.PaperMoment.WindowBounds

/-!
# Time-reversal factor facts

Elementary lemmas for the time-reversal power bounds: for `0 < ε < π/2`, every
`θ ∈ [sin (ε/2), sin ε]` lies in `(0, 1)`; `X^(2q) ≤ X^q` and `√(X^(2q)) = X^q` for
`0 ≤ X ≤ 1`; nonnegativity of the time-reversal factor `(e^{-2 log θ} - 1)^{1/4}`; and
`max_le_add_factor_mul_rpow`, which turns a closeness bound `ε ≤ C X^(2q)` into a bound
`O(X^q)` on the `max` term of the time-reversal inequality.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

lemma sin_half_pos_of_pos_lt_piDiv2
    {ε : ℝ} (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2) :
    0 < Real.sin (ε / 2) := by
  have hε2 : 0 < ε / 2 := by linarith
  have hε2_lt_pi : ε / 2 < Real.pi := by
    have : ε / 2 < Real.pi / 2 := by nlinarith [hε_lt_piDiv2]
    exact lt_of_lt_of_le this (by nlinarith [Real.pi_pos])
  exact Real.sin_pos_of_pos_of_lt_pi hε2 hε2_lt_pi

lemma sin_lt_one_of_pos_lt_piDiv2
    {ε : ℝ} (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2) :
    Real.sin ε < 1 := by
  have hsin_lt : Real.sin ε < Real.sin (Real.pi / 2) := by
    have hε_lb : -(Real.pi / 2) ≤ ε := by
      have : 0 ≤ ε := le_of_lt hε
      linarith [this, Real.pi_pos]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hε_lb (le_rfl) hε_lt_piDiv2
  simpa [Real.sin_pi_div_two] using hsin_lt

lemma theta_mem_timeRevWindow_pos_lt_one
    {ε θ : ℝ}
    (hε : 0 < ε) (hε_lt_piDiv2 : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε)) :
    0 < θ ∧ θ < 1 := by
  constructor
  · exact lt_of_lt_of_le (sin_half_pos_of_pos_lt_piDiv2 hε hε_lt_piDiv2) hθ.1
  · exact lt_of_le_of_lt hθ.2 (sin_lt_one_of_pos_lt_piDiv2 hε hε_lt_piDiv2)

lemma rpow_two_mul_le_rpow
    {X q : ℝ}
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hq0 : 0 ≤ q) :
    X ^ (2 * q) ≤ X ^ q := by
  have hq_le : q ≤ 2 * q := by nlinarith [hq0]
  exact Real.rpow_le_rpow_of_exponent_ge' hX0 hX1 hq0 hq_le

lemma sqrt_rpow_two_mul_eq
    {X q : ℝ}
    (hX0 : 0 ≤ X) :
    Real.sqrt (X ^ (2 * q)) = X ^ q := by
  have hX2q_eq : X ^ (2 * q) = (X ^ q) ^ (2 : ℕ) := by
    have hrew : (2 * q : ℝ) = q * (2 : ℝ) := by ring
    calc
      X ^ (2 * q) = X ^ (q * (2 : ℝ)) := by simp [hrew]
      _ = (X ^ q) ^ (2 : ℝ) := by
            simp [Real.rpow_mul hX0]
      _ = (X ^ q) ^ (2 : ℕ) := by
            simp
  have hXq_nonneg : 0 ≤ X ^ q := Real.rpow_nonneg hX0 q
  calc
    Real.sqrt (X ^ (2 * q)) = Real.sqrt ((X ^ q) ^ (2 : ℕ)) := by simp [hX2q_eq]
    _ = |X ^ q| := by simpa [pow_two] using Real.sqrt_sq_eq_abs (X ^ q)
    _ = X ^ q := by simp [abs_of_nonneg hXq_nonneg]

lemma sqrt_mul_rpow_two_eq
    {Cclose X q : ℝ}
    (hCclose0 : 0 ≤ Cclose) (hX0 : 0 ≤ X) :
    Real.sqrt (Cclose * X ^ (2 * q)) = Real.sqrt Cclose * X ^ q := by
  calc
    Real.sqrt (Cclose * X ^ (2 * q))
        = Real.sqrt Cclose * Real.sqrt (X ^ (2 * q)) := by
            simpa using (Real.sqrt_mul hCclose0 (X ^ (2 * q)))
    _ = Real.sqrt Cclose * X ^ q := by
          simp [sqrt_rpow_two_mul_eq (q := q) hX0]

lemma timeRev_factor_base_nonneg
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 ≤ Real.exp (2 * (-Real.log θ)) - 1 := by
  have hlog_nonpos : Real.log θ ≤ 0 := Real.log_nonpos hθ0.le hθ1.le
  have hneglog_nonneg : 0 ≤ -Real.log θ := by nlinarith
  have hx : 0 ≤ 2 * (-Real.log θ) := by nlinarith
  have : 1 ≤ Real.exp (2 * (-Real.log θ)) := Real.one_le_exp hx
  nlinarith

lemma timeRev_factor_quarter_nonneg
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 ≤ (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) := by
  exact Real.rpow_nonneg (timeRev_factor_base_nonneg hθ0 hθ1) _

/-- For `0 < θ < 1`, `0 ≤ X ≤ 1`, `C ≥ 0`, `q ≥ 0` and `ε ≤ C X^{2q}`, with time `t = -log θ`:
`max ε ((e^{2t} - 1)^{1/4} √ε) ≤ (C + (e^{2t} - 1)^{1/4} √C) · X^q`. -/
lemma max_le_add_factor_mul_rpow
    {θ εcloseTR Cclose X q : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hCclose0 : 0 ≤ Cclose)
    (hq0 : 0 ≤ q)
    (hclose : εcloseTR ≤ Cclose * X ^ (2 * q)) :
    max εcloseTR
        ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εcloseTR) ≤
      (Cclose + (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) *
        X ^ q := by
  have hXq_nonneg : 0 ≤ X ^ q := Real.rpow_nonneg hX0 q
  have hX2q_le : X ^ (2 * q) ≤ X ^ q := rpow_two_mul_le_rpow hX0 hX1 hq0
  have hclose' : εcloseTR ≤ Cclose * X ^ q := by
    refine le_trans hclose ?_
    exact mul_le_mul_of_nonneg_left hX2q_le hCclose0
  have hsqrt_close :
      Real.sqrt εcloseTR ≤ Real.sqrt Cclose * X ^ q := by
    have hclose_sqrt : Real.sqrt εcloseTR ≤ Real.sqrt (Cclose * X ^ (2 * q)) := by
      exact Real.sqrt_le_sqrt hclose
    exact le_trans hclose_sqrt (by simp [sqrt_mul_rpow_two_eq (q := q) hCclose0 hX0])
  have hfactor_nonneg :
      0 ≤ (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) := by
    exact timeRev_factor_quarter_nonneg hθ0 hθ1
  have hterm1 :
      εcloseTR ≤ (Cclose + (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) *
        X ^ q := by
    have hcoef_nonneg :
        0 ≤ (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose := by
      exact mul_nonneg hfactor_nonneg (Real.sqrt_nonneg _)
    have hcoef :
        Cclose ≤ Cclose + (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose :=
      le_add_of_nonneg_right hcoef_nonneg
    exact le_trans hclose' (mul_le_mul_of_nonneg_right hcoef hXq_nonneg)
  have hterm2 :
      (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εcloseTR ≤
        (Cclose + (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) *
          X ^ q := by
    have hcoef :
        (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εcloseTR ≤
          (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * (Real.sqrt Cclose * X ^ q) := by
      exact mul_le_mul_of_nonneg_left hsqrt_close hfactor_nonneg
    have hle_add :
        (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * (Real.sqrt Cclose * X ^ q) ≤
          (Cclose + (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) *
            X ^ q := by
      have hcoef :
          (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose ≤
            Cclose + (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose := by
        exact le_add_of_nonneg_left hCclose0
      calc
        (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * (Real.sqrt Cclose * X ^ q)
            = ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) * X ^ q := by
                ring
        _ ≤ (Cclose + (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt Cclose) *
              X ^ q := by
                exact mul_le_mul_of_nonneg_right hcoef hXq_nonneg
    exact le_trans hcoef hle_add
  exact max_le hterm1 hterm2

end BorellTexUniform

end

end Gaussian.RobustBorell
