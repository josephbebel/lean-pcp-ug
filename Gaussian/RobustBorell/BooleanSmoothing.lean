import Boolean.Noise.Stability
import Boolean.Hypercontractivity.Bonami
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore

namespace Gaussian.RobustBorell
open Boolean Probability

/-!
# Boolean smoothing and indicator closeness

Spectral identities for the Boolean smoothing operator `booleanSmooth n f η` (the noise operator
`T_ρ` with `ρ = e^{-η}`): it multiplies the Fourier coefficient at `S` by `e^{-η|S|}`, preserves
the mean, and satisfies `‖f - f_η‖₂² ≤ ‖f‖₂² - ‖f_η‖₂²` for `η ≥ 0`. The file also proves the
`L²` triangle inequality for `booleanL2Distance` and `indicator_closeness_transfer`: for a
`[0,1]`-valued `f` and an indicator `g`, `‖f - g‖₂ ≤ C · ‖f_η - g‖₂` with a constant `C > 0`
that may depend on `f`, `g` and `η`.
-/

/-- For `x ≥ 0`, `(1 - e^{-x})² ≤ 1 - e^{-x}`, since `1 - e^{-x} ∈ [0, 1)`. -/
lemma one_sub_exp_neg_sq_le (x : ℝ) (hx : 0 ≤ x) :
    (1 - Real.exp (-x))^2 ≤ 1 - Real.exp (-x) := by
  have h1 : 0 ≤ 1 - Real.exp (-x) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have h2 : 1 - Real.exp (-x) ≤ 1 := by
    exact sub_le_self _ (Real.exp_pos (-x) |>.le)
  -- For y ∈ [0,1], y² ≤ y.
  nlinarith [sq_nonneg (1 - Real.exp (-x))]

/-- Key identity: `e^{-η·n} = (e^{-η})^n` for natural number exponents. -/
lemma exp_neg_mul_nat (η : ℝ) (n : ℕ) :
    Real.exp (-η * n) = (Real.exp (-η)) ^ n := by
  induction n with
  | zero => simp [Real.exp_zero]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, ih, pow_succ]

/-- The `booleanSmooth` operator equals `Boolean.Cube.Tρ_spec` with `ρ = e^{-η}`. -/
lemma booleanSmooth_eq_Tρ_spec (n : ℕ) (f : BooleanCube n → ℝ) (η : ℝ) :
    booleanSmooth n f η = Cube.Tρ_spec (Real.exp (-η)) f := by
  ext x
  simp only [booleanSmooth, Cube.Tρ_spec]
  apply Finset.sum_congr rfl
  intro S _
  rw [exp_neg_mul_nat]

/-- **L² contraction for booleanSmooth**: `ip (f_η) (f_η) = ∑_S e^{-2η|S|} · (f̂(S))²`. -/
lemma booleanSmooth_l2_contraction (n : ℕ) (f : BooleanCube n → ℝ) (η : ℝ) :
    Cube.ip (booleanSmooth n f η) (booleanSmooth n f η) =
    ∑ S : Finset (Fin n), Real.exp (-2 * η * S.card) * (Cube.fhat f S)^2 := by
  rw [booleanSmooth_eq_Tρ_spec, Cube.l2_contraction]
  apply Finset.sum_congr rfl
  intro S _
  have h : (Real.exp (-η)) ^ (2 * S.card) = Real.exp (-2 * η * S.card) := by
    rw [← exp_neg_mul_nat]
    congr 1
    push_cast
    ring
  rw [h, mul_comm]

/-- The Fourier coefficient of booleanSmooth is the damped coefficient of f. -/
lemma fhat_booleanSmooth (n : ℕ) (f : BooleanCube n → ℝ) (η : ℝ) (S : Finset (Fin n)) :
    Cube.fhat (booleanSmooth n f η) S = Real.exp (-η * S.card) * Cube.fhat f S := by
  -- booleanSmooth = Tρ_spec (e^{-η}), and Tρ_spec has eigenvalue ρ^|S| on character χ_S
  rw [booleanSmooth_eq_Tρ_spec]
  classical
  -- Prevent unfolding of the inner coefficients `Boolean.Cube.fhat f T`.
  set fhatf : Finset (Fin n) → ℝ := Cube.fhat f with hfhatf
  unfold Cube.Tρ_spec
  simp [hfhatf.symm]
  unfold Cube.fhat Cube.ip Cube.avg

  -- The sum ∑_T ρ^|T| f̂(T) χ_T, when paired with χ_S, extracts ρ^|S| f̂(S) by orthogonality.
  have h_point : ∀ x : Cube.Ω (Fin n),
      (∑ T : Finset (Fin n), (Real.exp (-η)) ^ T.card * fhatf T * Cube.χ T x) * Cube.χ S x =
      ∑ T : Finset (Fin n), (Real.exp (-η)) ^ T.card * fhatf T * (Cube.χ T x * Cube.χ S x) := by
    intro x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro T _
    ring

  have h_sum_x :
      (∑ x : Cube.Ω (Fin n),
          (∑ T : Finset (Fin n), (Real.exp (-η)) ^ T.card * fhatf T * Cube.χ T x) * Cube.χ S x) =
        ∑ x : Cube.Ω (Fin n),
          ∑ T : Finset (Fin n),
            (Real.exp (-η)) ^ T.card * fhatf T * (Cube.χ T x * Cube.χ S x) := by
    classical
    refine Finset.sum_congr rfl ?_
    intro x hx
    simpa using h_point x

  -- Swap the `x` and `T` sums, then push the average factor inside the `T`-sum.
  rw [h_sum_x, Finset.sum_comm, Finset.mul_sum]

  have h_ortho : ∀ T : Finset (Fin n),
      (1 : ℝ) / Fintype.card (Cube.Ω (Fin n)) *
        ∑ x, ((Real.exp (-η)) ^ T.card * fhatf T * (Cube.χ T x * Cube.χ S x)) =
      if T = S then (Real.exp (-η)) ^ S.card * fhatf S else 0 := by
    intro T
    have h_avg :
        (1 : ℝ) / Fintype.card (Cube.Ω (Fin n)) * ∑ x, Cube.χ T x * Cube.χ S x =
          if T = S then 1 else 0 := by
      -- `chi_orthonormal` is stated for the inner product `Boolean.Cube.ip`; unfold it to `avg`.
      simpa [Cube.ip, Cube.avg] using (Cube.chi_orthonormal (ι := Fin n) T S)
    by_cases hTS : T = S
    · subst hTS
      simp only [↓reduceIte]
      have key :
          (1 : ℝ) / Fintype.card (Cube.Ω (Fin n)) *
              ∑ x, (Real.exp (-η)) ^ T.card * fhatf T * (Cube.χ T x * Cube.χ T x) =
            (Real.exp (-η)) ^ T.card * fhatf T *
              ((1 : ℝ) / Fintype.card (Cube.Ω (Fin n)) * ∑ x, (Cube.χ T x * Cube.χ T x)) := by
        rw [← Finset.mul_sum]
        ring
      rw [key, h_avg]
      simp
    · simp only [hTS, ↓reduceIte]
      have key :
          (1 : ℝ) / Fintype.card (Cube.Ω (Fin n)) *
              ∑ x, (Real.exp (-η)) ^ T.card * fhatf T * (Cube.χ T x * Cube.χ S x) =
            (Real.exp (-η)) ^ T.card * fhatf T *
              ((1 : ℝ) / Fintype.card (Cube.Ω (Fin n)) * ∑ x, (Cube.χ T x * Cube.χ S x)) := by
        rw [← Finset.mul_sum]
        ring
      rw [key, h_avg]
      simp [hTS]

  have h_sum_T :
      (∑ T : Finset (Fin n),
          (1 : ℝ) / Fintype.card (Cube.Ω (Fin n)) *
            ∑ x, (Real.exp (-η)) ^ T.card * fhatf T * (Cube.χ T x * Cube.χ S x)) =
        ∑ T : Finset (Fin n),
          if T = S then (Real.exp (-η)) ^ S.card * fhatf S else 0 := by
    classical
    refine Finset.sum_congr rfl ?_
    intro T hT
    simpa using h_ortho T

  rw [h_sum_T]
  -- Evaluate the sum over `T` (only the `T = S` term survives).
  simp
  rw [← exp_neg_mul_nat]
  simp [hfhatf]

/-- `booleanSmooth` preserves the mean (empty Fourier coefficient). -/
lemma avg_booleanSmooth (n : ℕ) (f : BooleanCube n → ℝ) (η : ℝ) :
    Cube.avg (booleanSmooth n f η) = Cube.avg f := by
  have h := fhat_booleanSmooth n f η (∅ : Finset (Fin n))
  -- Convert Fourier coefficient at `∅` into `avg`.
  simpa only [Cube.fhat_empty, Finset.card_empty, CharP.cast_eq_zero, mul_zero, Real.exp_zero,
    one_mul] using h

/-- The Fourier coefficient of f - booleanSmooth n f η is the damped coefficient. -/
lemma fhat_diff_booleanSmooth (n : ℕ) (f : BooleanCube n → ℝ) (η : ℝ) (S : Finset (Fin n)) :
    Cube.fhat (f - booleanSmooth n f η) S =
    Cube.fhat f S * (1 - Real.exp (-η * S.card)) := by
  -- Linearity of `fhat`.
  unfold Cube.fhat Cube.ip Cube.avg
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  have h := fhat_booleanSmooth n f η S
  unfold Cube.fhat Cube.ip Cube.avg at h
  rw [h]
  ring

/-- **Smoothing operator spectral identity**: The L² distance between f and f_η
is given by the weighted sum of squared Fourier coefficients.

E[(f - f_η)²] = ∑_S f̂(S)² · (1 - e^{-η|S|})²

This follows from Parseval: both f and f_η are expanded in the Fourier basis,
and the difference f - f_η has coefficient f̂(S) · (1 - e^{-η|S|}) at each S. -/
lemma smoothing_error_spectral (n : ℕ) (f : BooleanCube n → ℝ) (η : ℝ) :
    Cube.ip (f - booleanSmooth n f η) (f - booleanSmooth n f η) =
    ∑ S : Finset (Fin n), (Cube.fhat f S)^2 * (1 - Real.exp (-η * S.card))^2 := by
  -- Apply Parseval to (f - booleanSmooth n f η)
  rw [← Cube.parseval_coeffs]
  apply Finset.sum_congr rfl
  intro S _
  rw [fhat_diff_booleanSmooth]
  ring

/-- **Smoothing L² identity**: E[f²] - E[f_η²] = ∑_S f̂(S)² · (1 - e^{-2η|S|}).

This follows from Parseval applied to f and f_η separately:
- E[f²] = ∑_S f̂(S)²
- E[f_η²] = ∑_S (e^{-η|S|} f̂(S))² = ∑_S e^{-2η|S|} f̂(S)²
- Difference = ∑_S f̂(S)² (1 - e^{-2η|S|}) -/
lemma smoothing_l2_identity (n : ℕ) (f : BooleanCube n → ℝ) (η : ℝ) :
    Cube.ip f f - Cube.ip (booleanSmooth n f η) (booleanSmooth n f η) =
    ∑ S : Finset (Fin n), (Cube.fhat f S)^2 * (1 - Real.exp (-2 * η * S.card)) := by
  -- Parseval for `f` and for `f_η`.
  rw [← Cube.parseval_coeffs, booleanSmooth_l2_contraction]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- **Smoothing error bound**: E[(f - f_η)²] ≤ E[f²] - E[f_η²] when η ≥ 0.

This follows from comparing the spectral representations:
- E[(f - f_η)²] = ∑_S f̂(S)² (1 - e^{-η|S|})²
- E[f²] - E[f_η²] = ∑_S f̂(S)² (1 - e^{-2η|S|})

The inequality holds termwise because (1 - e^{-x})² ≤ 1 - e^{-2x} for x ≥ 0.
Proof: (1 - e^{-x})² = 1 - 2e^{-x} + e^{-2x} ≤ 1 - e^{-2x} iff 2e^{-x} ≥ 2e^{-2x}
       iff e^{-x} ≥ e^{-2x} iff -x ≥ -2x iff x ≥ 0. -/
lemma smoothing_error_le_l2_diff (n : ℕ) (f : BooleanCube n → ℝ) (η : ℝ) (hη : 0 ≤ η) :
    Cube.ip (f - booleanSmooth n f η) (f - booleanSmooth n f η) ≤
    Cube.ip f f - Cube.ip (booleanSmooth n f η) (booleanSmooth n f η) := by
  rw [smoothing_error_spectral, smoothing_l2_identity]
  apply Finset.sum_le_sum
  intro S _
  have hS : 0 ≤ η * S.card := mul_nonneg hη (Nat.cast_nonneg S.card)
  have h_ineq : (1 - Real.exp (-η * S.card))^2 ≤ 1 - Real.exp (-2 * η * S.card) := by
    -- Reduce to the elementary inequality `(1 - y)^2 ≤ 1 - y^2` for `y ∈ [0,1]`
    -- with `y = exp(-η * |S|)`.
    set y : ℝ := Real.exp (-η * (S.card : ℝ))
    have hy0 : 0 ≤ y := (Real.exp_pos _).le
    have hy1 : y ≤ 1 := by
      have hnonpos : -η * (S.card : ℝ) ≤ 0 := by nlinarith [hS]
      simpa [y] using (Real.exp_le_one_iff).2 hnonpos
    have hy_sq_le : y ^ 2 ≤ y := by
      have : y * y ≤ y * 1 := mul_le_mul_of_nonneg_left hy1 hy0
      simpa [pow_two, mul_one] using this
    have hy2 : Real.exp (-(2 * η * (S.card : ℝ))) = y ^ 2 := by
      have h_arith :
          (-(2 * η * (S.card : ℝ))) =
            (-η * (S.card : ℝ)) + (-η * (S.card : ℝ)) := by
        ring_nf
      calc
        Real.exp (-(2 * η * (S.card : ℝ)))
            = Real.exp ((-η * (S.card : ℝ)) + (-η * (S.card : ℝ))) := by simp [h_arith]
        _ = Real.exp (-η * (S.card : ℝ)) * Real.exp (-η * (S.card : ℝ)) := by
          simp [Real.exp_add]
        _ = y ^ 2 := by simp [y, pow_two]
    have h_core : (1 - y) ^ 2 ≤ 1 - y ^ 2 := by nlinarith [hy_sq_le]
    have hy2' : y ^ 2 = Real.exp (-(2 * η * (S.card : ℝ))) := by
      simpa using hy2.symm
    simpa [hy2'] using h_core
  exact mul_le_mul_of_nonneg_left h_ineq (sq_nonneg _)

/-- **L² triangle inequality** for Boolean functions.
‖f - g‖₂ ≤ ‖f - h‖₂ + ‖h - g‖₂ -/
lemma booleanL2Distance_triangle (n : ℕ) (f g h : BooleanCube n → ℝ) :
    booleanL2Distance f g ≤ booleanL2Distance f h + booleanL2Distance h g := by
  unfold booleanL2Distance
  -- Set u = f - h, v = h - g so that f - g = u + v
  set u : BooleanCube n → ℝ := fun x => f x - h x with hu_def
  set v : BooleanCube n → ℝ := fun x => h x - g x with hv_def
  have h_sum : ∀ x, (f x - g x) = u x + v x := fun x => by ring
  have h_lhs : Probability.avg (fun x => (f x - g x) ^ 2) = Probability.avg (fun x => (u x + v x) ^ 2) := by
    congr 1; funext x; rw [h_sum]
  simp only [h_lhs]
  have h_rhs_fh : Probability.avg (fun x => (f x - h x) ^ 2) = Probability.avg (fun x => u x ^ 2) := by rfl
  have h_rhs_hg : Probability.avg (fun x => (h x - g x) ^ 2) = Probability.avg (fun x => v x ^ 2) := by rfl
  simp only [h_rhs_fh, h_rhs_hg]
  -- Apply Cauchy-Schwarz: avg(uv) ≤ sqrt(avg(u²)) * sqrt(avg(v²))
  have h_cs : Probability.avg (fun x => u x * v x) ≤
      Real.sqrt (Probability.avg (fun x => u x ^ 2)) * Real.sqrt (Probability.avg (fun x => v x ^ 2)) := by
    have := @Cube.avg_mul_le_sqrt_mul_sqrt (BooleanCube n) _ ⟨fun _ => false⟩ u v
    convert this using 2
  set a := Real.sqrt (Probability.avg (fun x => u x ^ 2)) with ha_def
  set b := Real.sqrt (Probability.avg (fun x => v x ^ 2)) with hb_def
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = Probability.avg (fun x => u x ^ 2) := by
    rw [ha_def, Real.sq_sqrt (Probability.avg_nonneg (fun x => sq_nonneg _))]
  have hb_sq : b ^ 2 = Probability.avg (fun x => v x ^ 2) := by
    rw [hb_def, Real.sq_sqrt (Probability.avg_nonneg (fun x => sq_nonneg _))]
  -- Expand (u + v)² and bound using Cauchy-Schwarz
  have h_expand : ∀ x, (u x + v x) ^ 2 = u x ^ 2 + 2 * (u x * v x) + v x ^ 2 := fun x => by ring
  have h_avg_bound : Probability.avg (fun x => (u x + v x) ^ 2) ≤ (a + b) ^ 2 := by
    have h1 : Probability.avg (fun x => (u x + v x) ^ 2) =
        Probability.avg (fun x => u x ^ 2) + 2 * Probability.avg (fun x => u x * v x) + Probability.avg (fun x => v x ^ 2) := by
      simp_rw [h_expand]
      simp only [Probability.avg]
      simp only [Finset.sum_add_distrib]
      have h_2mul : ∑ x : BooleanCube n, 2 * (u x * v x) = 2 * ∑ x : BooleanCube n, u x * v x := by
        rw [Finset.mul_sum]
      rw [h_2mul]
      ring
    rw [h1]
    calc Probability.avg (fun x => u x ^ 2) + 2 * Probability.avg (fun x => u x * v x) + Probability.avg (fun x => v x ^ 2)
        ≤ Probability.avg (fun x => u x ^ 2) + 2 * (a * b) + Probability.avg (fun x => v x ^ 2) := by
          have : 2 * Probability.avg (fun x => u x * v x) ≤ 2 * (a * b) :=
            mul_le_mul_of_nonneg_left h_cs (by norm_num)
          linarith
      _ = a ^ 2 + 2 * (a * b) + b ^ 2 := by rw [← ha_sq, ← hb_sq]
      _ = (a + b) ^ 2 := by ring
  calc Real.sqrt (Probability.avg (fun x => (u x + v x) ^ 2))
      ≤ Real.sqrt ((a + b) ^ 2) := Real.sqrt_le_sqrt h_avg_bound
    _ = |a + b| := Real.sqrt_sq_eq_abs _
    _ = a + b := abs_of_nonneg (add_nonneg ha_nonneg hb_nonneg)

/-- If the Boolean L² distance between `f` and `g` is zero, then `f = g` pointwise. -/
lemma eq_of_booleanL2Distance_eq_zero {n : ℕ} (f g : BooleanCube n → ℝ)
    (hfg : booleanL2Distance f g = 0) :
    ∀ x, f x = g x := by
  classical
  -- From `sqrt(avg((f-g)^2)) = 0`, deduce `avg((f-g)^2) = 0`.
  have havg0 : Probability.avg (fun x => (f x - g x) ^ 2) = 0 := by
    have hnonneg : 0 ≤ Probability.avg (fun x => (f x - g x) ^ 2) :=
      Probability.avg_nonneg (α := BooleanCube n) (fun x => sq_nonneg (f x - g x))
    have : Real.sqrt (Probability.avg (fun x => (f x - g x) ^ 2)) = 0 := by
      simpa [booleanL2Distance] using hfg
    exact (Real.sqrt_eq_zero hnonneg).1 this
  have hsum0 : (∑ x : BooleanCube n, (f x - g x) ^ 2) = 0 := by
    have hcardne : (Fintype.card (BooleanCube n) : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Fintype.card_pos (α := BooleanCube n)))
    have hdiv0 :
        (∑ x : BooleanCube n, (f x - g x) ^ 2) / (Fintype.card (BooleanCube n) : ℝ) = 0 := by
      simpa [Probability.avg] using havg0
    have h' := (div_eq_zero_iff).1 hdiv0
    rcases h' with h' | h'
    · exact h'
    · exfalso; exact hcardne h'
  -- Nonnegative terms summing to zero forces each term to be zero.
  have hall0 :
      ∀ x : BooleanCube n, (f x - g x) ^ 2 = 0 := by
    have hnonneg : ∀ x : BooleanCube n, 0 ≤ (f x - g x) ^ 2 := fun x => sq_nonneg (f x - g x)
    have := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (BooleanCube n)))
      (fun x _ => hnonneg x)).1 (by simpa using hsum0)
    intro x
    exact this x (by simp)
  intro x
  have : f x - g x = 0 := by
    exact sq_eq_zero_iff.1 (hall0 x)
  linarith

/--
**Indicator closeness transfer with a data-dependent constant.**

For `[0,1]`-valued `f`, indicator-valued `g`, and `η > 0`, there is a positive `C`
such that `‖f - g‖₂ ≤ C * ‖booleanSmooth n f η - g‖₂`.
The existential constant may depend on all the supplied data; this statement does not
give the uniform constant of the paper's indicator-closeness lemma.

When the smoothed distance is positive, the proof chooses
`C = ‖f - booleanSmooth n f η‖₂ / ‖booleanSmooth n f η - g‖₂ + 1`
and applies the triangle inequality. When it is zero, the spectral smoothing identities
and the range assumptions show that `f = g`.
-/
theorem indicator_closeness_transfer
    (n : ℕ) (f g : BooleanCube n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)  -- f takes values in [0,1]
    (hg : ∀ x, g x = 0 ∨ g x = 1)  -- g is an indicator function
    (η : ℝ) (hη : 0 < η) :
    ∃ (C : ℝ), 0 < C ∧
    booleanL2Distance f g ≤ C * booleanL2Distance (booleanSmooth n f η) g := by
    set fη := booleanSmooth n f η with hfη_def
    set d_fg := booleanL2Distance f g with h_dfg
    set d_f_fη := booleanL2Distance f fη with h_df_fη
    set d_fη_g := booleanL2Distance fη g with h_dfη_g
    -- Case split on whether the smoothed distance `‖f_η - g‖₂` is positive.
    by_cases h_pos : d_fη_g > 0
    · -- Case `d_fη_g > 0`.
      -- Take `C = d_f_fη / d_fη_g + 1`, so that `d_fg ≤ d_f_fη + d_fη_g = C * d_fη_g`.
      have h_f_fη_nonneg : 0 ≤ d_f_fη := by simp only [h_df_fη, booleanL2Distance]; exact Real.sqrt_nonneg _
      use d_f_fη / d_fη_g + 1
      constructor
      · have : 0 ≤ d_f_fη / d_fη_g := div_nonneg h_f_fη_nonneg (le_of_lt h_pos)
        linarith
      · -- Triangle inequality.
        have h_tri : d_fg ≤ d_f_fη + d_fη_g := booleanL2Distance_triangle n f g fη
        calc d_fg ≤ d_f_fη + d_fη_g := h_tri
          _ = (d_f_fη / d_fη_g) * d_fη_g + 1 * d_fη_g := by field_simp
          _ = (d_f_fη / d_fη_g + 1) * d_fη_g := by ring
    · -- Degenerate case: `d_fη_g = 0`, so `f_η = g` pointwise.
      push Not at h_pos
      have h_fη_g_nonneg : 0 ≤ d_fη_g := by simp only [h_dfη_g, booleanL2Distance]; exact Real.sqrt_nonneg _
      have h_zero : d_fη_g = 0 := le_antisymm h_pos h_fη_g_nonneg
      -- Take `C = 1`; it remains to show `f = g`.
      use 1
      constructor
      · norm_num
      · simp only [h_zero, mul_zero]
        -- `f = g` follows from `f_η = g`, the energy gap `‖f - f_η‖₂² ≤ ‖f‖₂² - ‖f_η‖₂²`, and
        -- `‖f‖₂² ≤ E f = E f_η = E g = ‖g‖₂² = ‖f_η‖₂²`, using `0 ≤ f ≤ 1` and `g² = g`.
        have hfη_eq_g : ∀ x, fη x = g x := by
          apply eq_of_booleanL2Distance_eq_zero (n := n) fη g
          simpa [h_dfη_g] using h_zero
        have h_avg_fη_eq_avg_f : Cube.avg fη = Cube.avg f := by
          -- `booleanSmooth` preserves the mean.
          simpa [hfη_def] using (avg_booleanSmooth n f η)
        have h_avg_f_eq_avg_fη : Cube.avg f = Cube.avg fη := h_avg_fη_eq_avg_f.symm
        have h_ip_ff_le : Cube.ip f f ≤ Cube.avg f := by
          -- Use `0 ≤ f ≤ 1` to get `f^2 ≤ f` pointwise.
          have hpt : ∀ x, f x * f x ≤ f x := by
            intro x
            have hx := hf_range x
            have : (f x) ^ 2 ≤ f x := by nlinarith [hx.1, hx.2]
            simpa [pow_two] using this
          have := Cube.avg_le_avg (ι := Fin n) (f := fun x => f x * f x) (g := f) hpt
          simpa [Cube.ip] using this
        have h_ip_gg_eq : Cube.ip g g = Cube.avg g := by
          -- `g` is an indicator, hence `g^2 = g` pointwise.
          have hpt : ∀ x, g x * g x = g x := by
            intro x
            rcases hg x with hx | hx <;> simp [hx]
          simp only [Cube.ip, Cube.avg, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div, hpt]
        have h_avg_fη_eq_avg_g : Cube.avg fη = Cube.avg g := by
          classical
          unfold Cube.avg
          apply congrArg (fun t => ((1 : ℝ) / (Fintype.card (Cube.Ω (Fin n))) : ℝ) * t)
          refine Finset.sum_congr rfl ?_
          intro x _
          simp only [hfη_eq_g x]
        have h_ip_fηfη_eq : Cube.ip fη fη = Cube.ip g g := by
          classical
          unfold Cube.ip
          unfold Cube.avg
          apply congrArg (fun t => ((1 : ℝ) / (Fintype.card (Cube.Ω (Fin n))) : ℝ) * t)
          refine Finset.sum_congr rfl ?_
          intro x _
          simp only [hfη_eq_g x]
        have h_ip_gap_le0 :
            Cube.ip f f - Cube.ip fη fη ≤ 0 := by
          -- Chain: ip(f,f) ≤ avg f = avg fη = avg g = ip(g,g) = ip(fη,fη).
          have h_avg_g_eq : Cube.avg g = Cube.ip fη fη := by
            calc
              Cube.avg g = Cube.ip g g := by simp [h_ip_gg_eq]
              _ = Cube.ip fη fη := by simp [h_ip_fηfη_eq]
          have h_ip_ff_le' : Cube.ip f f ≤ Cube.ip fη fη := by
            calc
              Cube.ip f f ≤ Cube.avg f := h_ip_ff_le
              _ = Cube.avg fη := h_avg_f_eq_avg_fη
              _ = Cube.avg g := h_avg_fη_eq_avg_g
              _ = Cube.ip fη fη := by
                simp only [h_avg_g_eq]
          linarith
        have hη0 : 0 ≤ η := le_of_lt hη
        have h_ip_nonneg : 0 ≤ Cube.ip (f - fη) (f - fη) := by
          -- `ip(u,u) = avg(u^2) ≥ 0`.
          unfold Cube.ip Cube.avg
          have hsum_nonneg :
              0 ≤ ∑ x : BooleanCube n, (f x - fη x) * (f x - fη x) := by
            refine Finset.sum_nonneg ?_
            intro x _
            exact mul_self_nonneg (f x - fη x)
          have hcoef_nonneg : 0 ≤ (1 : ℝ) / (Fintype.card (Cube.Ω (Fin n))) := by positivity
          exact mul_nonneg hcoef_nonneg hsum_nonneg
        have h_ip0 : Cube.ip (f - fη) (f - fη) = 0 := by
          have hle :
              Cube.ip (f - fη) (f - fη) ≤ 0 := by
            have := smoothing_error_le_l2_diff n f η hη0
            have := le_trans this h_ip_gap_le0
            simpa [hfη_def] using this
          exact le_antisymm hle h_ip_nonneg
        have hf_eq_fη : ∀ x, f x = fη x := by
          -- `‖f - f_η‖₂² = 0`, hence `booleanL2Distance f f_η = 0`.
          have : booleanL2Distance f fη = 0 := by
            unfold booleanL2Distance
            have : Probability.avg (fun x : BooleanCube n => (f x - fη x) ^ 2) = 0 := by
              unfold Cube.ip Cube.avg at h_ip0
              have hsum0 :
                  (∑ x : BooleanCube n, (f x - fη x) * (f x - fη x)) = 0 := by
                have hcardne : (Fintype.card (Cube.Ω (Fin n)) : ℝ) ≠ 0 := by
                  exact_mod_cast (ne_of_gt (Fintype.card_pos (α := Cube.Ω (Fin n))))
                have hcoef_ne : ((1 : ℝ) / (Fintype.card (Cube.Ω (Fin n))) : ℝ) ≠ 0 := by
                  exact one_div_ne_zero (by exact_mod_cast (ne_of_gt (Fintype.card_pos (α := Cube.Ω (Fin n)))))
                have : ((1 : ℝ) / (Fintype.card (Cube.Ω (Fin n))) : ℝ) *
                      (∑ x : BooleanCube n, (f x - fη x) * (f x - fη x)) = 0 := by
                  simpa using h_ip0
                exact (mul_eq_zero.mp this).resolve_left hcoef_ne
              have hsum0' : (∑ x : BooleanCube n, (f x - fη x) ^ 2) = 0 := by
                simpa [pow_two] using hsum0
              have hcardne : (Fintype.card (BooleanCube n) : ℝ) ≠ 0 := by
                exact_mod_cast (ne_of_gt (Fintype.card_pos (α := BooleanCube n)))
              unfold Probability.avg
              simp only [hsum0', Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Nat.cast_pow, Nat.cast_ofNat, zero_div]
            have hnonneg : 0 ≤ Probability.avg (fun x : BooleanCube n => (f x - fη x) ^ 2) :=
              Probability.avg_nonneg (α := BooleanCube n) (fun x => sq_nonneg (f x - fη x))
            exact (Real.sqrt_eq_zero hnonneg).2 this
          exact eq_of_booleanL2Distance_eq_zero (n := n) f fη this
        have hf_eq_g : ∀ x, f x = g x := by
          intro x
          calc
            f x = fη x := hf_eq_fη x
            _ = g x := hfη_eq_g x
        have hfg0 : booleanL2Distance f g = 0 := by
          unfold booleanL2Distance
          simp only [avg, hf_eq_g, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
            Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
            Nat.cast_ofNat, zero_div, Real.sqrt_zero]
        have hd_fg0 : d_fg = 0 := by simpa [h_dfg] using hfg0
        linarith [hd_fg0]

end Gaussian.RobustBorell
