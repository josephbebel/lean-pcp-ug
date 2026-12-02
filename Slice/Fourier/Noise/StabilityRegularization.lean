import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Slice.Basic
import Slice.MarkovOp
import Slice.Fourier
import Slice.Fourier.Parseval
import Slice.Fourier.Noise.RegularizationStability
import Slice.Fourier.Noise.HarmonicHeat
open Finset

/-!
# Noise-stability regularization error

Order and nonnegativity preservation for the Markov operator of the Johnson walk and its powers;
the bounds `-1 ≤ λ_d ≤ 1` on its eigenvalues; a remark, with a counterexample, that the degree
projections `degreeProj d` (`d ≥ 1`) do not preserve nonnegativity; and the bound
`noiseStability_regularization_error` on the change in noise stability when `f` is replaced by
its harmonic-heat regularization `H_{1-δ} f`.

## References

* Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*
-/

namespace Slice
open Probability

open BigOperators Real Slice.Fourier

variable {n r : ℕ}

/-- The Markov operator preserves order: if `f ≤ g` pointwise, then `P f ≤ P g` pointwise.

`P f (S)` is a positive multiple of the sum of `f` over the one-step transitions from `S`. -/
lemma markovOp_monotone {n r : ℕ} (hrn : r < n)
    (f g : Slice n r → ℝ) (hfg : ∀ S, f S ≤ g S) :
    ∀ S, markovOp f S ≤ markovOp g S := by
  intro S
  -- `P f S = (r(n-r))⁻¹ · ∑_{transitions} f(neighbour)`, a positive multiple of a sum.
  simp only [markovOp, markovOpLinear]
  apply mul_le_mul_of_nonneg_left
  · apply Finset.sum_le_sum
    intro ab hab
    exact hfg _
  · apply inv_nonneg.mpr
    apply mul_nonneg
    · simp only [Nat.cast_nonneg]
    · have : (n : ℝ) - (r : ℝ) = ((n - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hrn)]
      rw [this]
      simp only [Nat.cast_nonneg]

/-- Powers of the Markov operator preserve order (induction on the power, from
`markovOp_monotone`). -/
lemma markovOpLinear_pow_monotone {n r : ℕ} (hrn : r < n) (k : ℕ)
    (f g : Slice n r → ℝ) (hfg : ∀ S, f S ≤ g S) :
    ∀ S, (markovOpLinear ^ k) f S ≤ (markovOpLinear ^ k) g S := by
  intro S
  induction k generalizing f g with
  | zero =>
    simp only [pow_zero]
    exact hfg S
  | succ k ih =>
    simp only [pow_succ]

    have h_linear_mono : ∀ T, markovOpLinear f T ≤ markovOpLinear g T := by
      intro T
      show markovOp f T ≤ markovOp g T
      exact markovOp_monotone hrn f g hfg T

    exact ih (markovOpLinear f) (markovOpLinear g) h_linear_mono

/-- If `p` has nonnegative coefficients, then `p(P)` preserves pointwise order, where `P` is the
Johnson Markov operator: `p(P) = ∑_k p_k P^k` and each `P^k` is monotone. -/
lemma aeval_monotone_of_nonneg_coeff {n r : ℕ} (hrn : r < n)
    (p : Polynomial ℝ) (hp : ∀ k, 0 ≤ p.coeff k)
    (f g : Slice n r → ℝ) (hfg : ∀ S, f S ≤ g S) :
    ∀ S, (Polynomial.aeval markovOpLinear p) f S ≤
          (Polynomial.aeval markovOpLinear p) g S := by
  intro S
  -- `p(P) f = ∑_k p_k • P^k f`.
  have h_aeval_f : (Polynomial.aeval markovOpLinear p) f =
                    p.sum fun k c => c • ((markovOpLinear ^ k) f) := by
    exact Polynomial.aeval_endomorphism markovOpLinear f p
  have h_aeval_g : (Polynomial.aeval markovOpLinear p) g =
                    p.sum fun k c => c • ((markovOpLinear ^ k) g) := by
    exact Polynomial.aeval_endomorphism markovOpLinear g p

  simp only [Polynomial.sum] at h_aeval_f h_aeval_g
  rw [h_aeval_f, h_aeval_g]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left
  · exact markovOpLinear_pow_monotone hrn k f g hfg S
  · exact hp k

/-! ### Lagrange polynomials with nonnegative coefficients

If the Lagrange polynomial `lagrangeProj n r d` has nonnegative coefficients in the power basis,
then `aeval_monotone_of_nonneg_coeff` and `markovOpLinear_pow_monotone` show that `degreeProj d`
preserves pointwise order, and hence nonnegativity
(`degreeProj_preserves_nonneg_of_coeff_nonneg`).

The hypothesis fails in general. When some eigenvalues are negative (`λ₂ = -1/3` for
`n = 5`, `r = 2`), the Lagrange polynomial `L_s(x) = ∏_{i≠s} (x - λ_i)/(λ_s - λ_i)` can have
negative coefficients: for `n = 5`, `r = 2`, `L_1(x) = -2.4x² + 1.6x + 0.8`. -/

/-- For `0 < r < n` and `d ≤ maxDeg n r`, the Johnson eigenvalue satisfies `λ_d ≤ 1`, since
`λ_0 = 1` and `λ_d` is strictly decreasing in `d` (`lambdaDeg_lt_of_lt`). -/
lemma eigenval_le_one {n r d : ℕ} (hr : 0 < r) (hrn : r < n) (hd : d ≤ maxDeg n r) :
    eigenval n r d ≤ 1 := by
  by_cases h : d = 0
  · -- `λ_0 = 1`.
    rw [h, eigenval_zero_eq_one]
  · -- `0 < d`: `λ_d < λ_0 = 1`.
    have hd_pos : 0 < d := Nat.pos_of_ne_zero h
    have := lambdaDeg_lt_of_lt hr hrn 0 d hd_pos hd
    simp_rw [eigenval_zero_eq_one] at this
    linarith

/-- For `0 < r < n` and `d ≤ maxDeg n r`, the Johnson eigenvalue `λ_d` lies in `[-1, 1]`
(`eigenval_ge_neg_one`, `eigenval_le_one`).

The Johnson walk can have negative eigenvalues (see `Slice.Johnson.SpectralBounds`), so `[0, 1]`
is not a valid range. These bounds do not make individual spectral projections preserve
nonnegativity; see the counterexample below. -/
lemma eigenval_mem_Icc {n r d : ℕ} (hr : 0 < r) (hrn : r < n) (hd : d ≤ maxDeg n r) :
    eigenval n r d ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · exact eigenval_ge_neg_one hr hrn d hd
  · exact eigenval_le_one hr hrn hd

/-- If the Lagrange polynomial `L_s` has nonnegative coefficients, then `degreeProj s`
preserves pointwise nonnegativity. -/
lemma degreeProj_preserves_nonneg_of_coeff_nonneg {n r s : ℕ} (hrn : r < n)
    (h_coeff : ∀ k, 0 ≤ (lagrangeProj n r s).coeff k)
    (f : Slice n r → ℝ) (hf : ∀ S, 0 ≤ f S) :
    ∀ S, 0 ≤ degreeProj s f S := by
  intro S
  unfold degreeProj
  -- Compare `f` with the zero function.
  have h_mono := aeval_monotone_of_nonneg_coeff hrn (lagrangeProj n r s)
                   h_coeff (fun _ => (0 : ℝ)) f (fun T => hf T) S
  have h_aeval_zero : Polynomial.aeval markovOpLinear
                        (lagrangeProj n r s) (fun _ : Slice n r => (0 : ℝ)) =
                      fun _ => 0 := by
    exact (Polynomial.aeval markovOpLinear (lagrangeProj n r s)).map_zero
  rw [h_aeval_zero] at h_mono
  simp at h_mono
  exact h_mono

/-! ### The heat operator as an averaging operator

The heat operator `H_ρ` has two equivalent definitions in Filmus–Kindler–Mossel–Wimmer:
1. Spectral: `H_ρ f = ∑_{d=0}^{deg f} ρ^{d(1-(d-1)/n)} f^{=d}`, where `f^{=d} = degreeProj d f`.
2. Non-spectral: `(H_ρ f)(x) = 𝔼[f(y)]`, where `y` is obtained from `x` by
   `Poisson(((n-1)/2)·log(1/ρ))` random transpositions.

The second shows that `H_ρ` is an averaging operator: if `0 ≤ f ≤ 1`, then `H_ρ f` also takes
values in `[0,1]`. The lemmas below prove the corresponding facts for the Markov operator and its
powers. -/

/-! ### The Markov operator preserves nonnegativity -/

/-- The Markov operator (one random-walk step) preserves pointwise nonnegativity:
`P f (S) = (r(n-r))⁻¹ · ∑_{ab ∈ transitions S} f(step S ab)` is a positive multiple of a sum of
nonnegative values. -/
lemma markovOpLinear_preserves_nonneg {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (hf : ∀ S, 0 ≤ f S) :
    ∀ S, 0 ≤ markovOpLinear f S := by
  intro S
  unfold markovOpLinear
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have h_sum_nonneg : 0 ≤ ∑ ab ∈ (transitions S).attach, f (step S ab.1.1 ab.1.2 ab.2) := by
    apply Finset.sum_nonneg
    intro ab _
    exact hf _
  have h_denom_pos : 0 < (r : ℝ) * ((n : ℝ) - r) := by
    apply mul_pos
    · exact Nat.cast_pos.mpr hr
    · exact sub_pos.mpr (Nat.cast_lt.mpr hrn)
  apply mul_nonneg
  · exact le_of_lt (inv_pos.mpr h_denom_pos)
  · exact h_sum_nonneg

/-- Powers of the Markov operator preserve pointwise nonnegativity (induction on the power). -/
lemma markovOpLinear_pow_preserves_nonneg {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (k : ℕ) (f : Slice n r → ℝ) (hf : ∀ S, 0 ≤ f S) :
    ∀ S, 0 ≤ (markovOpLinear ^ k) f S := by
  induction k with
  | zero =>
    intro S
    simp [hf S]
  | succ k ih =>
    -- `P^{k+1} f = P (P^k f)`.
    intro S
    rw [pow_succ']
    change markovOpLinear ((markovOpLinear ^ k) f) S ≥ 0
    exact markovOpLinear_preserves_nonneg hr hrn _ ih S

/-! ### Spectral projections do not preserve nonnegativity

The Markov operator and its powers preserve pointwise nonnegativity because they average
nonnegative values (`markovOpLinear_preserves_nonneg`, `markovOpLinear_pow_preserves_nonneg`,
`markovOp_monotone`). This property does not extend to individual eigenspace projections.

`degreeProj d` is the orthogonal projection onto the `d`-th eigenspace of `markovOpLinear`. Like
every orthogonal projection it is positive semidefinite (`⟪Tx, x⟫ ≥ 0`), which is different from
preserving the cone of pointwise nonnegative functions, and for finite reversible Markov chains the eigenspace projections need
not have nonnegative matrix entries.

Counterexample: take `n = 4`, `r = 2` (six states `{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}`)
and `degreeProj 1`, the projection onto the degree-1 eigenspace (eigenvalue `λ₁ = 0`). Then
`degreeProj 1 (δ_{{2,3}})({0,1}) = -0.5 < 0`.

The case `d = 0` is an exception: `degreeProj 0` projects onto the constants by averaging, and
does preserve nonnegativity (`degreeProj_zero_preserves_nonneg`).
-/


/-- Equation (1) in the proof of Majority is Stablest on the slice (Filmus–Kindler–Mossel–Wimmer):
for `0 < ρ < 1`, `0 < δ < 1/2` and `r ≤ n/2`, replacing `f` by its harmonic-heat regularization
`H_{1-δ} f` changes the noise stability by at most

`|Stab_ρ(f) - Stab_ρ(H_{1-δ} f)| ≤ 2δ · √ρ / (1 - √ρ)² · ‖f‖₂²`.

With `e_s = s(1 - (s-1)/n)`, the degree-`s` part of `H_{1-δ} f` is `(1-δ)^{e_s} f^{=s}`
(`harmonicHeat_degreeProj`), so the difference is `∑_s ρ^{e_s} (1 - (1-δ)^{2e_s}) ‖f^{=s}‖₂²`.
Since `s/2 ≤ e_s ≤ s` for `s ≤ maxDeg n r`, Bernoulli's inequality bounds each term by
`(√ρ)^s · 2sδ · ‖f‖₂²`, and `∑_s s (√ρ)^s ≤ √ρ/(1-√ρ)²`.

For `f : Slice n r → [0,1]`, `‖f‖₂² ≤ 1`. -/
lemma noiseStability_regularization_error {n r : ℕ}
    (f : Slice n r → ℝ)
    (ρ δ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (hδ : 0 < δ ∧ δ < 1/2)
    (hr : r ≤ n / 2) :
    |sliceNoiseStability ρ f -
     sliceNoiseStability ρ (harmonicHeat (1-δ) f)| ≤
    2 * δ * Real.sqrt ρ / (1 - Real.sqrt ρ)^2 * l2NormSq f := by
  -- Main case `0 < r < n`; when `r = 0` or `n ≤ r` there is only the degree-0 term and the two
  -- stabilities coincide.
  by_cases hrn : r < n
  · by_cases hr0 : 0 < r
    · -- Case `0 < r < n`.

      -- The exponent `e_s = s(1 - (s-1)/n)`.
      let exp : ℕ → ℝ := fun d => (d : ℝ) * (1 - ((d : ℝ) - 1) / (n : ℝ))

      have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ.1
      have hsqrt_lt_one : Real.sqrt ρ < 1 := by
        rw [Real.sqrt_lt' one_pos]
        simp only [one_pow]
        exact hρ.2

      have hδ_pos : 0 < 1 - δ := by linarith [hδ.1, hδ.2]
      have hδ_lt_one : 1 - δ < 1 := by linarith [hδ.1]
      have hδ_le_one : 1 - δ ≤ 1 := le_of_lt hδ_lt_one

      have l2NormSq_smul : ∀ (c : ℝ) (g : Slice n r → ℝ),
          l2NormSq (fun S => c * g S) = c^2 * l2NormSq g := by
        intro c g
        unfold l2NormSq l2Inner avg
        simp only [mul_mul_mul_comm]
        have h_factor : ∑ x : Slice n r, c * c * (g x * g x) = c * c * ∑ x : Slice n r, g x * g x := by
          rw [Finset.mul_sum]
        rw [h_factor, sq, mul_div_assoc]

      have h_l2_nonneg : 0 ≤ l2NormSq f := by
        unfold l2NormSq l2Inner avg
        apply div_nonneg
        · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg (f S)
        · exact Nat.cast_nonneg _

      have h_rhs_nonneg : 0 ≤ 2 * δ * Real.sqrt ρ / (1 - Real.sqrt ρ) ^ 2 * l2NormSq f := by
        apply mul_nonneg
        · apply div_nonneg
          · apply mul_nonneg; linarith [hδ.1]; exact Real.sqrt_nonneg ρ
          · apply sq_nonneg
        · exact h_l2_nonneg

      -- `s/2 ≤ e_s ≤ s` for `s ≤ maxDeg n r ≤ n/2`.

      have hn_pos : 0 < n := Nat.lt_of_lt_of_le hr0 (Nat.le_of_lt hrn)
      have hn_ne_zero : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn_pos)

      have exp_le_id : ∀ s : ℕ, exp s ≤ s := by
        intro s
        simp only [exp]
        by_cases hs0 : s = 0
        · simp [hs0]
        · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
          have hs_ge_one : 1 ≤ s := hs_pos
          have h_frac_nonneg : 0 ≤ ((s : ℝ) - 1) / (n : ℝ) := by
            apply div_nonneg _ (Nat.cast_nonneg n)
            have : (1 : ℝ) ≤ s := by exact_mod_cast hs_ge_one
            linarith
          have hs_nonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          nlinarith [hs_nonneg, h_frac_nonneg]

      -- `e_s ≥ s/2`, since `(s-1)/n ≤ 1/2`.
      have exp_ge_half : ∀ s : ℕ, s ≤ maxDeg n r → exp s ≥ (s : ℝ) / 2 := by
        intro s hs_maxDeg
        simp only [exp]
        have h_maxDeg_le : maxDeg n r ≤ n / 2 := by
          unfold maxDeg
          calc min r (n - r) ≤ r := Nat.min_le_left r (n - r)
            _ ≤ n / 2 := hr
        have hs_le_half_n : s ≤ n / 2 := Nat.le_trans hs_maxDeg h_maxDeg_le
        have h2s_le_n : 2 * s ≤ n := by omega
        have hn_cast_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
        have h_frac_bound : ((s : ℝ) - 1) / (n : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hn_cast_pos (by norm_num : (0 : ℝ) < 2)]
          have hs_cast : (s : ℝ) ≤ (n : ℝ) / 2 := by
            have : (s : ℕ) ≤ n / 2 := hs_le_half_n
            have h1 : (s : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
            have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
            linarith
          have hn_cast_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hs_cast_nonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          nlinarith [hs_cast_nonneg, hn_cast_nonneg, hs_cast]
        have hs_nonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        nlinarith [hs_nonneg, h_frac_bound]

      -- l2Inner is nonnegative (it's a squared norm)
      have l2Inner_nonneg : ∀ g : Slice n r → ℝ, 0 ≤ l2Inner g g := by
        intro g
        unfold l2Inner avg
        apply div_nonneg
        · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg (g S)
        · exact Nat.cast_nonneg _

      -- Bernoulli: `1 - (1-δ)^m ≤ mδ` (`one_add_mul_le_pow`).
      have bernoulli_bound : ∀ m : ℕ, 1 - (1 - δ)^m ≤ m * δ := by
        intro m
        have h_neg_two_le : (-2 : ℝ) ≤ -δ := by linarith [hδ.2]
        have h := one_add_mul_le_pow h_neg_two_le m
        have h' : 1 - (m : ℝ) * δ ≤ (1 - δ)^m := by
          have heq1 : 1 + (m : ℝ) * -δ = 1 - (m : ℝ) * δ := by ring
          have heq2 : (1 + -δ : ℝ)^m = (1 - δ)^m := by ring_nf
          rw [← heq1, ← heq2]; exact h
        linarith

      -- `ρ^{e_s} ≤ ρ^{s/2} = (√ρ)^s`.
      have power_mono : ∀ s : ℕ, s ≤ maxDeg n r → ρ^(exp s) ≤ (Real.sqrt ρ)^s := by
        intro s hs_maxDeg
        have h_exp_ge : exp s ≥ (s : ℝ) / 2 := exp_ge_half s hs_maxDeg
        have h1 : ρ^(exp s) ≤ ρ^((s : ℝ) / 2) := by
          apply Real.rpow_le_rpow_of_exponent_ge hρ.1 (le_of_lt hρ.2) h_exp_ge
        have h2 : ρ^((s : ℝ) / 2) = (Real.sqrt ρ)^s := by
          rw [Real.sqrt_eq_rpow]
          rw [← Real.rpow_natCast (ρ^(1/2)) s]
          rw [← Real.rpow_mul (le_of_lt hρ.1)]
          congr 1
          field_simp
        rw [h2] at h1
        exact h1

      -- `1 - (1-δ)^{2e_s} ≤ 1 - (1-δ)^{2s} ≤ 2sδ`.
      have damping_bound : ∀ s : ℕ, 1 - (1 - δ)^(2 * exp s) ≤ 2 * s * δ := by
        intro s
        have h_exp_le : exp s ≤ s := exp_le_id s
        have h_pow_ge : (1 - δ)^(2 * exp s) ≥ (1 - δ)^(2 * (s : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le_one
          have : 2 * exp s ≤ 2 * (s : ℝ) := by linarith [h_exp_le]
          linarith
        have h1 : 1 - (1 - δ)^(2 * exp s) ≤ 1 - (1 - δ)^(2 * (s : ℝ)) := by linarith [h_pow_ge]
        have h2 : 1 - (1 - δ)^(2 * (s : ℝ)) ≤ 2 * s * δ := by
          have h_pow_eq : (1 - δ)^(2 * (s : ℝ)) = (1 - δ)^(2 * s) := by
            rw [← Real.rpow_natCast]
            congr 1
            simp only [Nat.cast_mul, Nat.cast_ofNat]
          rw [h_pow_eq]
          have h_bern := bernoulli_bound (2 * s)
          calc 1 - (1 - δ)^(2 * s)
            ≤ (2 * s : ℕ) * δ := h_bern
            _ = 2 * (s : ℝ) * δ := by simp only [Nat.cast_mul, Nat.cast_ofNat]
        linarith [h1, h2]

      -- `‖(H_{1-δ} f)^{=s}‖₂² = (1-δ)^{2e_s} ‖f^{=s}‖₂²`.

      have h_heat_norm : ∀ s : ℕ, s ≤ maxDeg n r →
          l2Inner (degreeProj s (harmonicHeat (1 - δ) f)) (degreeProj s (harmonicHeat (1 - δ) f)) =
          (1 - δ)^(2 * exp s) * l2Inner (degreeProj s f) (degreeProj s f) := by
        intro s hs
        have h_proj := harmonicHeat_degreeProj hr0 hrn (1 - δ) s hs f
        rw [h_proj]
        have h_sq := l2NormSq_smul ((1 - δ)^(exp s)) (degreeProj s f)
        unfold l2NormSq at h_sq
        convert h_sq using 2
        have h_pow_eq : (1 - δ)^(2 * exp s) = ((1 - δ)^(exp s))^2 := by
          rw [← Real.rpow_natCast ((1 - δ)^(exp s)) 2, ← Real.rpow_mul (le_of_lt hδ_pos)]
          congr 1; ring
        exact h_pow_eq

      -- The difference is `∑_s ρ^{e_s} (1 - (1-δ)^{2e_s}) ‖f^{=s}‖₂²`, a sum of nonnegative terms.
      have h_diff_eq : sliceNoiseStability ρ f - sliceNoiseStability ρ (harmonicHeat (1 - δ) f) =
          ∑ s ∈ Finset.range (maxDeg n r + 1),
            ρ^(exp s) * (1 - (1 - δ)^(2 * exp s)) * l2Inner (degreeProj s f) (degreeProj s f) := by
        unfold sliceNoiseStability
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.mem_range] at hs
        have hs' : s ≤ maxDeg n r := Nat.lt_succ_iff.mp hs
        rw [h_heat_norm s hs']
        ring

      have h_terms_nonneg : ∀ s ∈ Finset.range (maxDeg n r + 1),
          0 ≤ ρ^(exp s) * (1 - (1 - δ)^(2 * exp s)) * l2Inner (degreeProj s f) (degreeProj s f) := by
        intro s hs
        apply mul_nonneg
        apply mul_nonneg
        · exact Real.rpow_nonneg (le_of_lt hρ.1) (exp s)
        · have h_pow_le_one : (1 - δ)^(2 * exp s) ≤ 1 := by
            apply Real.rpow_le_one (le_of_lt hδ_pos) hδ_le_one
            have h_exp_nonneg : 0 ≤ exp s := by
              simp only [exp]
              apply mul_nonneg (Nat.cast_nonneg s)
              apply sub_nonneg.mpr
              rw [div_le_one (by exact_mod_cast hn_pos : (0 : ℝ) < n)]
              have h_maxDeg_le_n : maxDeg n r ≤ n := by
                unfold maxDeg
                calc Nat.min r (n - r) ≤ n - r := min_le_right r (n - r)
                  _ ≤ n := Nat.sub_le n r
              calc (s : ℝ) - 1 ≤ s := by linarith
                _ ≤ maxDeg n r := by rw [Finset.mem_range] at hs; exact_mod_cast Nat.lt_succ_iff.mp hs
                _ ≤ n := by exact_mod_cast h_maxDeg_le_n
            linarith
          linarith
        · exact l2Inner_nonneg (degreeProj s f)

      have h_diff_nonneg : 0 ≤ sliceNoiseStability ρ f - sliceNoiseStability ρ (harmonicHeat (1 - δ) f) := by
        rw [h_diff_eq]
        apply Finset.sum_nonneg h_terms_nonneg

      rw [abs_of_nonneg h_diff_nonneg, h_diff_eq]

      -- Termwise: `ρ^{e_s} (1 - (1-δ)^{2e_s}) ≤ (√ρ)^s · 2sδ`.
      have h_termwise : ∀ s ∈ Finset.range (maxDeg n r + 1),
          ρ^(exp s) * (1 - (1 - δ)^(2 * exp s)) * l2Inner (degreeProj s f) (degreeProj s f) ≤
          (Real.sqrt ρ)^s * (2 * s * δ) * l2Inner (degreeProj s f) (degreeProj s f) := by
        intro s hs
        rw [Finset.mem_range] at hs
        have hs' : s ≤ maxDeg n r := Nat.lt_succ_iff.mp hs
        apply mul_le_mul_of_nonneg_right _ (l2Inner_nonneg (degreeProj s f))
        have h1 : ρ^(exp s) ≤ (Real.sqrt ρ)^s := power_mono s hs'
        have h2 : 1 - (1 - δ)^(2 * exp s) ≤ 2 * s * δ := damping_bound s
        have h3 : 0 ≤ 1 - (1 - δ)^(2 * exp s) := by
          have h_pow_le_one : (1 - δ)^(2 * exp s) ≤ 1 := by
            apply Real.rpow_le_one (le_of_lt hδ_pos) hδ_le_one
            apply mul_nonneg (by linarith : (0 : ℝ) ≤ 2)
            simp only [exp]
            apply mul_nonneg (Nat.cast_nonneg s)
            apply sub_nonneg.mpr
            rw [div_le_one (by exact_mod_cast hn_pos : (0 : ℝ) < n)]
            have h_maxDeg_le_n : maxDeg n r ≤ n := by
              unfold maxDeg
              calc Nat.min r (n - r) ≤ n - r := min_le_right r (n - r)
                _ ≤ n := Nat.sub_le n r
            calc (s : ℝ) - 1 ≤ s := by linarith
              _ ≤ maxDeg n r := by exact_mod_cast hs'
              _ ≤ n := by exact_mod_cast h_maxDeg_le_n
          linarith
        have h4 : ρ^(exp s) * (1 - (1 - δ)^(2 * exp s)) ≤ (Real.sqrt ρ)^s * (1 - (1 - δ)^(2 * exp s)) :=
          mul_le_mul_of_nonneg_right h1 h3
        have h5 : (Real.sqrt ρ)^s * (1 - (1 - δ)^(2 * exp s)) ≤ (Real.sqrt ρ)^s * (2 * s * δ) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (Real.sqrt_nonneg ρ) s)
        linarith

      calc ∑ s ∈ Finset.range (maxDeg n r + 1),
            ρ^(exp s) * (1 - (1 - δ)^(2 * exp s)) * l2Inner (degreeProj s f) (degreeProj s f)
        ≤ ∑ s ∈ Finset.range (maxDeg n r + 1),
            (Real.sqrt ρ)^s * (2 * s * δ) * l2Inner (degreeProj s f) (degreeProj s f) :=
          Finset.sum_le_sum h_termwise
        _ = 2 * δ * ∑ s ∈ Finset.range (maxDeg n r + 1),
            s * (Real.sqrt ρ)^s * l2Inner (degreeProj s f) (degreeProj s f) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _; ring
        _ ≤ 2 * δ * (∑ s ∈ Finset.range (maxDeg n r + 1), s * (Real.sqrt ρ)^s) * l2NormSq f := by
          -- `‖f^{=s}‖₂² ≤ ‖f‖₂²` by Parseval.
          have h_parseval := parseval_slice hr0 hrn f
          have h_norm_part_le : ∀ s ∈ Finset.range (maxDeg n r + 1),
              l2NormSq (degreeProj s f) ≤ l2NormSq f := by
            intro s hs
            rw [h_parseval]
            apply Finset.single_le_sum _ hs
            intro t _
            unfold l2NormSq l2Inner avg
            apply div_nonneg
            · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg _
            · exact Nat.cast_nonneg _
          have h_weights_nonneg : ∀ s ∈ Finset.range (maxDeg n r + 1),
              0 ≤ s * (Real.sqrt ρ)^s := by
            intro s _
            apply mul_nonneg (Nat.cast_nonneg s) (pow_nonneg (Real.sqrt_nonneg ρ) s)
          have h_inner_sum_le :
              ∑ s ∈ Finset.range (maxDeg n r + 1), s * (Real.sqrt ρ)^s * l2Inner (degreeProj s f) (degreeProj s f)
              ≤ (∑ s ∈ Finset.range (maxDeg n r + 1), s * (Real.sqrt ρ)^s) * l2NormSq f := by
            calc ∑ s ∈ Finset.range (maxDeg n r + 1), s * (Real.sqrt ρ)^s * l2Inner (degreeProj s f) (degreeProj s f)
                ≤ ∑ s ∈ Finset.range (maxDeg n r + 1), s * (Real.sqrt ρ)^s * l2NormSq f := by
                  apply Finset.sum_le_sum
                  intro s hs
                  apply mul_le_mul_of_nonneg_left (h_norm_part_le s hs) (h_weights_nonneg s hs)
              _ = (∑ s ∈ Finset.range (maxDeg n r + 1), s * (Real.sqrt ρ)^s) * l2NormSq f := by
                  rw [Finset.sum_mul]
          calc 2 * δ * ∑ s ∈ Finset.range (maxDeg n r + 1), s * (Real.sqrt ρ)^s * l2Inner (degreeProj s f) (degreeProj s f)
              ≤ 2 * δ * ((∑ s ∈ Finset.range (maxDeg n r + 1), s * (Real.sqrt ρ)^s) * l2NormSq f) := by
                apply mul_le_mul_of_nonneg_left h_inner_sum_le (by linarith [hδ.1])
            _ = 2 * δ * (∑ s ∈ Finset.range (maxDeg n r + 1), s * (Real.sqrt ρ)^s) * l2NormSq f := by ring
        _ ≤ 2 * δ * (Real.sqrt ρ / (1 - Real.sqrt ρ)^2) * l2NormSq f := by
          apply mul_le_mul_of_nonneg_right _ h_l2_nonneg
          apply mul_le_mul_of_nonneg_left _ (by linarith [hδ.1])
          -- `∑_{s ≤ maxDeg} s (√ρ)^s ≤ ∑' s, s (√ρ)^s = √ρ/(1-√ρ)²`.
          have h_sqrt_norm : ‖Real.sqrt ρ‖ < 1 := by
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg ρ)]
            exact hsqrt_lt_one
          have h_tsum_eq := tsum_coe_mul_geometric_of_norm_lt_one h_sqrt_norm
          have h_summable : Summable (fun s : ℕ => (s : ℝ) * (Real.sqrt ρ)^s) := by
            exact (hasSum_coe_mul_geometric_of_norm_lt_one h_sqrt_norm).summable
          have h_terms_nonneg : ∀ s : ℕ, 0 ≤ (s : ℝ) * (Real.sqrt ρ)^s := by
            intro s
            apply mul_nonneg (Nat.cast_nonneg s) (pow_nonneg (Real.sqrt_nonneg ρ) s)
          calc ∑ s ∈ Finset.range (maxDeg n r + 1), (s : ℝ) * (Real.sqrt ρ)^s
              ≤ ∑' s : ℕ, (s : ℝ) * (Real.sqrt ρ)^s :=
                h_summable.sum_le_tsum _ (fun s _ => h_terms_nonneg s)
            _ = Real.sqrt ρ / (1 - Real.sqrt ρ)^2 := h_tsum_eq
        _ = 2 * δ * Real.sqrt ρ / (1 - Real.sqrt ρ)^2 * l2NormSq f := by ring
    · -- Case `r = 0`: `maxDeg n 0 = 0`, `degreeProj 0` is the identity, and both stabilities
      -- equal `‖f‖₂²`.
      simp only [not_lt, Nat.le_zero] at hr0
      subst hr0
      have h_l2_nonneg : 0 ≤ l2NormSq f := by
        unfold l2NormSq l2Inner avg
        apply div_nonneg
        · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg (f S)
        · exact Nat.cast_nonneg _
      have h_rhs_nonneg : 0 ≤ 2 * δ * Real.sqrt ρ / (1 - Real.sqrt ρ) ^ 2 * l2NormSq f := by
        apply mul_nonneg
        · apply div_nonneg
          · apply mul_nonneg
            · linarith [hδ.1]
            · exact Real.sqrt_nonneg ρ
          · apply sq_nonneg
        · exact h_l2_nonneg
      have h_maxDeg : maxDeg n 0 = 0 := by unfold maxDeg; simp
      have h_card : Fintype.card (Slice n 0) = 1 := by simp
      have h_ss : Subsingleton (Slice n 0) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h_card)
      have h_stab_eq : sliceNoiseStability ρ f = sliceNoiseStability ρ (harmonicHeat (1 - δ) f) := by
        unfold sliceNoiseStability harmonicHeat
        simp only [h_maxDeg, zero_add, Finset.range_one, Finset.sum_singleton,
                   Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul]
        have h_idemp : degreeProj 0 (degreeProj 0 f) = degreeProj 0 f := by
          have h_lag_eq_one : lagrangeProj n 0 0 = 1 := by
            unfold lagrangeProj
            simp only [h_maxDeg, zero_add, Finset.range_one]
            exact Lagrange.basis_singleton 0
          have h_degProj_eq_id : ∀ g : Slice n 0 → ℝ, degreeProj 0 g = g := by
            intro g
            unfold degreeProj
            rw [h_lag_eq_one]
            simp only [map_one]
            rfl
          rw [h_degProj_eq_id, h_degProj_eq_id]
        rw [h_idemp]
      rw [h_stab_eq, sub_self, abs_zero]
      exact h_rhs_nonneg
  · -- Case `n ≤ r`: with `r ≤ n/2` this forces `n = r = 0`.
    push Not at hrn
    have hn0 : n = 0 := by omega
    subst hn0
    have hr0 : r = 0 := by omega
    subst hr0
    have h_l2_nonneg : 0 ≤ l2NormSq f := by
      unfold l2NormSq l2Inner avg
      apply div_nonneg
      · apply Finset.sum_nonneg; intro S _; exact mul_self_nonneg (f S)
      · exact Nat.cast_nonneg _
    have h_rhs_nonneg : 0 ≤ 2 * δ * Real.sqrt ρ / (1 - Real.sqrt ρ) ^ 2 * l2NormSq f := by
      apply mul_nonneg
      · apply div_nonneg
        · apply mul_nonneg
          · linarith [hδ.1]
          · exact Real.sqrt_nonneg ρ
        · apply sq_nonneg
      · exact h_l2_nonneg
    have h_maxDeg : maxDeg 0 0 = 0 := by unfold maxDeg; simp
    have h_card : Fintype.card (Slice 0 0) = 1 := by simp
    have h_stab_eq : sliceNoiseStability ρ f = sliceNoiseStability ρ (harmonicHeat (1 - δ) f) := by
      unfold sliceNoiseStability harmonicHeat
      simp only [h_maxDeg, zero_add, Finset.range_one, Finset.sum_singleton,
                 Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul]
      have h_idemp : degreeProj 0 (degreeProj 0 f) = degreeProj 0 f := by
        -- As in the case `r = 0`, `L_0 = 1`, so `degreeProj 0` is the identity.
        have h_lag_eq_one : lagrangeProj 0 0 0 = 1 := by
          unfold lagrangeProj
          simp only [h_maxDeg, zero_add, Finset.range_one]
          exact Lagrange.basis_singleton 0
        have h_degProj_eq_id : ∀ g : Slice 0 0 → ℝ, degreeProj 0 g = g := by
          intro g
          unfold degreeProj
          rw [h_lag_eq_one]
          simp only [map_one]
          rfl
        rw [h_degProj_eq_id, h_degProj_eq_id]
      rw [h_idemp]
    rw [h_stab_eq, sub_self, abs_zero]
    exact h_rhs_nonneg

end Slice
