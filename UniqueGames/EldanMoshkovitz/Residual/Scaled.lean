import UniqueGames.EldanMoshkovitz.Radial.InverseEven
import UniqueGames.EldanMoshkovitz.Radial.Argument
import UniqueGames.EldanMoshkovitz.Sphere.Law

/-!
# The §6.3 residual estimate, with the radial scaling kept intact

Section 6.3 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games*
(ECCC TR20-093), bounds the two residual tensors `T_res`, `T'_res` by

```text
‖T_res‖₂² = 𝔼 [ ( h(Γ₁ / √(|Γ₃|²/n)) − h(√(1−θ₁²) Γ₁ / √((Γ₁²+|Γ₃|²)/n)) )² ]
          ≤ C_k (θ₁⁴ + 1/n²).
```

The printed chain of inequalities passes through the weight `(2 + |Γ₁|)^{8k}`, that is, it
replaces the argument `x = √n Γ₁/|Γ₃|` of equation (24) by `Γ₁`. That replacement is not a
pointwise inequality: for fixed `Γ₁ = 1`, `x → ∞` as `|Γ₃| → 0` while `(2 + |Γ₁|)^{8k}` stays
constant (`UniqueGames/EldanMoshkovitz/ERRATA.md` E237). This file therefore keeps the scaled
argument `x = √n Γ₁/|Γ₃|` throughout:

* `sq_eval_radial_argument_sub_le`: the squared pointwise estimate with the scaled weight
  `(1 + |x|)^{2 deg h + 6}`, obtained from `abs_eval_radial_argument_sub_le`;
* `integral_radialArg_pow_le`: the Gaussian moment `𝔼 x^{2i} ≤ 6^i 𝔼_γ (1+|·|)^{2i}` of the
  scaled argument, obtained by independence from the general even inverse radial moment
  `integral_inv_even_gaussianPi_le`;
* `integral_sq_eval_radial_argument_sub_le`, the §6.3 residual bound: the scalar Gaussian
  expectation that Parseval identifies with `‖T_res‖₂²` is `≤ C(h)·(θ⁴ + 1/n²)`, with an explicit
  constant `C(h) = residualConst h`. The rotated residual coefficient bounds and their transport
  to these scalar coordinates are in `UniqueGames.EldanMoshkovitz.Residual.Parseval`, including
  the perturbed residual whose radius contains the extra `Γ₂` term.

Throughout, `Γ₁` and `Γ₃` live on `ℝ × (Fin N → ℝ)` under `γ ⊗ γ^N`, and the total dimension is
`n = N + 2`; the paper's `Γ₂` direction does not appear in `T_res`.

**On the constant.** `residualConst h` depends on the coefficient `ℓ¹` norm `absCoeffSum h` and
on `deg h`, not on `k` alone. The paper's `C_k` depends only on `k` because it also uses
`‖h‖_{L₂(γ)} ≤ 2` (equation (22) together with Lemma 6.3) to bound the coefficients of a
polynomial of degree at most `8k`. `residualConst_le_of_natDegree_le` in
`UniqueGames.EldanMoshkovitz.Polynomial.GaussianCoefficient` bounds `residualConst` by a
degree-dependent multiple of the squared Gaussian `L₂` norm. The scalar estimate in this file is
stated with the polynomial-dependent constant and does not use a bound on that norm.
-/

open scoped BigOperators ENNReal NNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Set Function WithLp

namespace UniqueGames.EldanMoshkovitz
open Gaussian

noncomputable section

/-! ## The squared pointwise estimate -/

/-- `2·(deg h + 3)`, the even weight exponent left by squaring equation (24). -/
def residualExp (p : Polynomial ℝ) : ℕ := 2 * (p.natDegree + 3)

/-- The algebraic core of the squared residual estimate: for `N > 0`, if `u² t² ≤ W` and
`u² t⁶ ≤ W`, then `(K u t (θ² + t²/N))² ≤ 2 K² W (θ⁴ + 1/N²)`. -/
theorem sq_residual_algebra {K u t θ N W : ℝ} (hN : 0 < N)
    (h2 : u ^ 2 * t ^ 2 ≤ W) (h6 : u ^ 2 * t ^ 6 ≤ W) :
    (K * u * (t * (θ ^ 2 + t ^ 2 / N))) ^ 2 ≤ 2 * K ^ 2 * W * (θ ^ 4 + 1 / N ^ 2) := by
  have hkey : (θ ^ 2 + t ^ 2 / N) ^ 2 ≤ 2 * θ ^ 4 + 2 * (t ^ 2 / N) ^ 2 := by
    nlinarith [sq_nonneg (θ ^ 2 - t ^ 2 / N)]
  have hNne : N ≠ 0 := ne_of_gt hN
  have hK2 : (0 : ℝ) ≤ K ^ 2 := sq_nonneg K
  have hth : (0 : ℝ) ≤ θ ^ 4 := by positivity
  have hN2 : (0 : ℝ) < N ^ 2 := by positivity
  calc
    (K * u * (t * (θ ^ 2 + t ^ 2 / N))) ^ 2
        = K ^ 2 * (u ^ 2 * t ^ 2) * (θ ^ 2 + t ^ 2 / N) ^ 2 := by ring
    _ ≤ K ^ 2 * (u ^ 2 * t ^ 2) * (2 * θ ^ 4 + 2 * (t ^ 2 / N) ^ 2) := by
        have hnn : (0 : ℝ) ≤ K ^ 2 * (u ^ 2 * t ^ 2) := by positivity
        exact mul_le_mul_of_nonneg_left hkey hnn
    _ = 2 * K ^ 2 * (u ^ 2 * t ^ 2) * θ ^ 4 + 2 * K ^ 2 * (u ^ 2 * t ^ 6) / N ^ 2 := by
        field_simp
    _ ≤ 2 * K ^ 2 * W * θ ^ 4 + 2 * K ^ 2 * W / N ^ 2 := by
        have hA : 2 * K ^ 2 * (u ^ 2 * t ^ 2) * θ ^ 4 ≤ 2 * K ^ 2 * W * θ ^ 4 := by
          have : 2 * K ^ 2 * (u ^ 2 * t ^ 2) ≤ 2 * K ^ 2 * W := by nlinarith
          exact mul_le_mul_of_nonneg_right this hth
        have hB : 2 * K ^ 2 * (u ^ 2 * t ^ 6) / N ^ 2 ≤ 2 * K ^ 2 * W / N ^ 2 := by
          have hnum : 2 * K ^ 2 * (u ^ 2 * t ^ 6) ≤ 2 * K ^ 2 * W := by nlinarith
          exact div_le_div_of_nonneg_right hnum hN2.le
        linarith
    _ = 2 * K ^ 2 * W * (θ ^ 4 + 1 / N ^ 2) := by field_simp

/-- For `t ≥ 0` and `j ≤ 6`, `((1 + t)^D)² t^j ≤ (1 + t)^(2(D + 3))`; this gives the two weight
comparisons used with `sq_residual_algebra`. -/
theorem pow_mul_pow_le_pow_add (t : ℝ) (ht : 0 ≤ t) (D j : ℕ) (hj : j ≤ 6) :
    ((1 + t) ^ D) ^ 2 * t ^ j ≤ (1 + t) ^ (2 * (D + 3)) := by
  have h1t : (1 : ℝ) ≤ 1 + t := by linarith
  have htj : t ^ j ≤ (1 + t) ^ 6 := by
    calc t ^ j ≤ (1 + t) ^ j := pow_le_pow_left₀ ht (by linarith) j
      _ ≤ (1 + t) ^ 6 := pow_le_pow_right₀ h1t hj
  have hbase : (0 : ℝ) ≤ ((1 + t) ^ D) ^ 2 := sq_nonneg _
  calc ((1 + t) ^ D) ^ 2 * t ^ j ≤ ((1 + t) ^ D) ^ 2 * (1 + t) ^ 6 :=
        mul_le_mul_of_nonneg_left htj hbase
    _ = (1 + t) ^ (2 * (D + 3)) := by
        rw [← pow_mul, ← pow_add]
        ring_nf

/-- The squared §6.3 pointwise residual estimate, with the radial scaling of equation (24)
kept: for `n > 0`, `r > 0` and `θ² ≤ 1`, writing `x = a/√(r²/n)` for the unperturbed argument,

`(h(√(1−θ²) a / √((a² + r²)/n)) − h(x))² ≤ 2 (absCoeffSum h · deg h)² (1+|x|)^{2 deg h + 6}
(θ⁴ + 1/n²)`. -/
theorem sq_eval_radial_argument_sub_le (p : Polynomial ℝ) {n : ℕ} (hn : 0 < n)
    {θ a r : ℝ} (hr : 0 < r) (hθ : θ ^ 2 ≤ 1) :
    (p.eval (Real.sqrt (1 - θ ^ 2) * a / Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ))) -
        p.eval (a / Real.sqrt (r ^ 2 / (n : ℝ)))) ^ 2 ≤
      2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
        (1 + |a / Real.sqrt (r ^ 2 / (n : ℝ))|) ^ residualExp p *
        (θ ^ 4 + 1 / (n : ℝ) ^ 2) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  set A : ℝ := a / Real.sqrt (r ^ 2 / (n : ℝ)) with hA_def
  -- The unperturbed argument is `√n a / r`.
  have hA : A = Real.sqrt (n : ℝ) * a / r := by
    rw [hA_def, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
    field_simp
  have ht : |A| = Real.sqrt (n : ℝ) * |a| / r := by
    rw [hA, abs_div, abs_mul, abs_of_pos hnsqrt, abs_of_pos hr]
  have hts : |A| ^ 2 = (n : ℝ) * a ^ 2 / r ^ 2 := by
    rw [ht, div_pow, mul_pow, Real.sq_sqrt hnpos.le, sq_abs]
  have hquot : (a / r) ^ 2 = |A| ^ 2 / (n : ℝ) := by
    rw [hts, div_pow]
    field_simp
  -- Equation (24) on the exact radial arguments.
  have h1 := abs_eval_radial_argument_sub_le p (a := a) hn hr hθ
  rw [← hA_def] at h1
  rw [hquot, ← ht] at h1
  have hKnn : 0 ≤ absCoeffSum p * (p.natDegree : ℝ) :=
    mul_nonneg (absCoeffSum_nonneg p) (Nat.cast_nonneg _)
  -- Square the pointwise estimate.
  have hsq : (p.eval (Real.sqrt (1 - θ ^ 2) * a / Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ))) -
      p.eval A) ^ 2 ≤
      (absCoeffSum p * (p.natDegree : ℝ) * (1 + |A|) ^ p.natDegree *
        (|A| * (θ ^ 2 + |A| ^ 2 / (n : ℝ)))) ^ 2 := by
    have habs : |p.eval (Real.sqrt (1 - θ ^ 2) * a / Real.sqrt ((a ^ 2 + r ^ 2) / (n : ℝ))) -
        p.eval A| ≤ absCoeffSum p * (p.natDegree : ℝ) * (1 + |A|) ^ p.natDegree *
          (|A| * (θ ^ 2 + |A| ^ 2 / (n : ℝ))) := by
      refine h1.trans (le_of_eq ?_)
      ring
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs] at hpow
  refine hsq.trans ?_
  have h2 := pow_mul_pow_le_pow_add |A| (abs_nonneg A) p.natDegree 2 (by norm_num)
  have h6 := pow_mul_pow_le_pow_add |A| (abs_nonneg A) p.natDegree 6 (by norm_num)
  have hfin := sq_residual_algebra (K := absCoeffSum p * (p.natDegree : ℝ))
    (u := (1 + |A|) ^ p.natDegree) (t := |A|) (θ := θ)
    (N := (n : ℝ)) (W := (1 + |A|) ^ (2 * (p.natDegree + 3))) hnpos h2 h6
  rw [residualExp]
  exact hfin

/-! ## The scaled radial argument and its Gaussian moments -/

/-- The Euclidean length of the `Γ₃` block. -/
def gammaNorm {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin N))‖

/-- The joint law of `(Γ₁, Γ₃)` in §6.3: `γ ⊗ γ^N`. -/
def residualLaw (N : ℕ) : Measure (ℝ × (Fin N → ℝ)) :=
  (gaussianReal 0 1).prod (_root_.gaussianPi N)

instance (N : ℕ) : IsProbabilityMeasure (residualLaw N) := by
  rw [residualLaw]
  infer_instance

/-- The unperturbed argument `Γ₁ / √(|Γ₃|²/n)` of §6.3, with `n = N + 2`. -/
def radialArg {N : ℕ} (z : ℝ × (Fin N → ℝ)) : ℝ :=
  z.1 / Real.sqrt (gammaNorm z.2 ^ 2 / ((N : ℝ) + 2))

lemma gammaNorm_pos {N : ℕ} {y : Fin N → ℝ} (hy : y ≠ 0) : 0 < gammaNorm y := by
  rw [gammaNorm, norm_pos_iff]
  simpa using hy

/-- Off the `Γ₃`-origin the even powers of the scaled argument factorize. -/
lemma radialArg_pow_eq {N : ℕ} (i : ℕ) {z : ℝ × (Fin N → ℝ)} (hz : z.2 ≠ 0) :
    radialArg z ^ (2 * i) =
      (((N : ℝ) + 2) ^ i * z.1 ^ (2 * i)) * gammaNorm z.2 ^ (-((2 * i : ℕ) : ℝ)) := by
  have hr : 0 < gammaNorm z.2 := gammaNorm_pos hz
  have hn : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have harg : radialArg z = Real.sqrt ((N : ℝ) + 2) * z.1 / gammaNorm z.2 := by
    rw [radialArg, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr.le]
    field_simp
  have hrpow : gammaNorm z.2 ^ (-((2 * i : ℕ) : ℝ)) = (gammaNorm z.2 ^ (2 * i))⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.rpow_natCast]
  have hsq : Real.sqrt ((N : ℝ) + 2) ^ (2 * i) = ((N : ℝ) + 2) ^ i := by
    rw [pow_mul, Real.sq_sqrt hn.le]
  rw [harg, hrpow, div_pow, mul_pow, hsq]
  field_simp

/-! ### One-dimensional Gaussian moments -/

/-- `∫ (1+|x|)^m dγ`, the explicit one-dimensional constant appearing in the final bound. -/
def oneAddAbsMoment (m : ℕ) : ℝ := ∫ x : ℝ, (1 + |x|) ^ m ∂(gaussianReal 0 1)

lemma oneAddAbsMoment_nonneg (m : ℕ) : 0 ≤ oneAddAbsMoment m :=
  integral_nonneg (fun x => by positivity)

lemma integrable_even_pow_gaussianReal (m : ℕ) :
    Integrable (fun x : ℝ => x ^ (2 * m)) (gaussianReal 0 1) := by
  refine (gaussianReal_integrable_pow_one_add_abs (2 * m)).mono' (by fun_prop) ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) (by linarith [abs_nonneg x]) _

lemma integral_even_pow_le (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1) ≤ oneAddAbsMoment (2 * m) := by
  refine integral_mono_of_nonneg ?_ (gaussianReal_integrable_pow_one_add_abs (2 * m)) ?_
  · filter_upwards [] with x
    have hx : x ^ (2 * m) = (x ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hx]
    positivity
  · filter_upwards [] with x
    have h1 : x ^ (2 * m) ≤ |x| ^ (2 * m) := by
      rw [← abs_pow]
      exact le_abs_self _
    exact h1.trans (pow_le_pow_left₀ (abs_nonneg x) (by linarith [abs_nonneg x]) _)


/-! ### Elementary even-power facts -/

lemma even_pow_nonneg (x : ℝ) (i : ℕ) : 0 ≤ x ^ (2 * i) := by
  have hx : x ^ (2 * i) = (x ^ i) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hx]
  positivity

lemma abs_pow_even (x : ℝ) (i : ℕ) : |x| ^ (2 * i) = x ^ (2 * i) := by
  rw [← abs_pow, abs_of_nonneg (even_pow_nonneg x i)]

/-- `(1+|x|)^{2i} ≤ 2^{2i}(1 + x^{2i})`: the step that turns the weight into a moment. -/
lemma one_add_abs_pow_le (x : ℝ) (i : ℕ) :
    (1 + |x|) ^ (2 * i) ≤ 2 ^ (2 * i) * (1 + x ^ (2 * i)) := by
  have hx0 : (0 : ℝ) ≤ |x| := abs_nonneg x
  have h : 1 + |x| ≤ 2 * max 1 |x| := by
    rcases le_total |x| 1 with h1 | h1
    · rw [max_eq_left h1]; linarith
    · rw [max_eq_right h1]; linarith
  have hmax : (1 : ℝ) ≤ max 1 |x| := le_max_left _ _
  have hstep : (max 1 |x|) ^ (2 * i) ≤ 1 + x ^ (2 * i) := by
    rcases le_total |x| 1 with h1 | h1
    · rw [max_eq_left h1, one_pow]
      linarith [even_pow_nonneg x i]
    · rw [max_eq_right h1, abs_pow_even]
      linarith
  calc (1 + |x|) ^ (2 * i) ≤ (2 * max 1 |x|) ^ (2 * i) :=
        pow_le_pow_left₀ (by linarith) h _
    _ = 2 ^ (2 * i) * (max 1 |x|) ^ (2 * i) := by rw [mul_pow]
    _ ≤ 2 ^ (2 * i) * (1 + x ^ (2 * i)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)

/-! ### Integrability and the moment bound for the scaled argument -/

lemma ae_snd_ne_zero (N : ℕ) (hN : 0 < N) :
    ∀ᵐ z : ℝ × (Fin N → ℝ) ∂(residualLaw N), z.2 ≠ 0 := by
  rw [Filter.eventually_iff, mem_ae_iff]
  have hset : {z : ℝ × (Fin N → ℝ) | z.2 ≠ 0}ᶜ = Set.univ ×ˢ ({0} : Set (Fin N → ℝ)) := by
    ext z
    simp [Set.mem_prod]
  rw [hset, residualLaw, Measure.prod_prod, gaussianPi_singleton_zero hN, mul_zero]

lemma integrable_inv_gammaNorm {N i : ℕ} (hN : 2 * i + 1 ≤ N) :
    Integrable (fun y : Fin N → ℝ => gammaNorm y ^ (-((2 * i : ℕ) : ℝ)))
      (_root_.gaussianPi N) := by
  simpa [gammaNorm] using integrable_inv_natPow_gaussianPi (n := N) (q := 2 * i) (by omega)

lemma integrable_radialArg_prod {N i : ℕ} (hN : 2 * i + 1 ≤ N) :
    Integrable (fun z : ℝ × (Fin N → ℝ) =>
      (((N : ℝ) + 2) ^ i * z.1 ^ (2 * i)) * gammaNorm z.2 ^ (-((2 * i : ℕ) : ℝ)))
      (residualLaw N) := by
  rw [residualLaw]
  exact Integrable.mul_prod ((integrable_even_pow_gaussianReal i).const_mul _)
    (integrable_inv_gammaNorm hN)

lemma integrable_radialArg_pow {N i : ℕ} (hN : 2 * i + 1 ≤ N) :
    Integrable (fun z : ℝ × (Fin N → ℝ) => radialArg z ^ (2 * i)) (residualLaw N) := by
  refine (integrable_radialArg_prod hN).congr ?_
  filter_upwards [ae_snd_ne_zero N (by omega)] with z hz
  exact (radialArg_pow_eq i hz).symm

lemma integral_radialArg_pow_eq {N i : ℕ} (hNi : 2 * i + 1 ≤ N) :
    ∫ z, radialArg z ^ (2 * i) ∂(residualLaw N) =
      (∫ x : ℝ, ((N : ℝ) + 2) ^ i * x ^ (2 * i) ∂(gaussianReal 0 1)) *
        (∫ y : Fin N → ℝ, gammaNorm y ^ (-((2 * i : ℕ) : ℝ)) ∂(_root_.gaussianPi N)) := by
  have hN : 0 < N := by omega
  have hcongr : ∫ z, radialArg z ^ (2 * i) ∂(residualLaw N) =
      ∫ z : ℝ × (Fin N → ℝ),
        (((N : ℝ) + 2) ^ i * z.1 ^ (2 * i)) * gammaNorm z.2 ^ (-((2 * i : ℕ) : ℝ))
        ∂(residualLaw N) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_snd_ne_zero N hN] with z hz
    exact radialArg_pow_eq i hz
  rw [hcongr]
  have hint := integrable_radialArg_prod (N := N) (i := i) hNi
  rw [residualLaw] at hint ⊢
  rw [MeasureTheory.integral_prod _ hint]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]

/-- The Gaussian moment of the scaled radial argument: for `4i + 1 ≤ N`,
`𝔼 radialArg^(2i) ≤ 6^i · oneAddAbsMoment (2i)` under `residualLaw N`. The variable
`√n Γ₁/|Γ₃|` is a scaled Student `t` variable, so the bound depends only on `i`. -/
theorem integral_radialArg_pow_le {N i : ℕ} (hN : 4 * i + 1 ≤ N) :
    ∫ z, radialArg z ^ (2 * i) ∂(residualLaw N) ≤ 6 ^ i * oneAddAbsMoment (2 * i) := by
  have hNpos : 0 < N := by omega
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
  rw [integral_radialArg_pow_eq (i := i) (by omega)]
  have hfst : (∫ x : ℝ, ((N : ℝ) + 2) ^ i * x ^ (2 * i) ∂(gaussianReal 0 1))
      ≤ ((N : ℝ) + 2) ^ i * oneAddAbsMoment (2 * i) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_even_pow_le i) (by positivity)
  have hfst0 : (0 : ℝ) ≤ ∫ x : ℝ, ((N : ℝ) + 2) ^ i * x ^ (2 * i) ∂(gaussianReal 0 1) := by
    refine integral_nonneg ?_
    intro x
    exact mul_nonneg (by positivity) (even_pow_nonneg x i)
  have hsnd : (∫ y : Fin N → ℝ, gammaNorm y ^ (-((2 * i : ℕ) : ℝ)) ∂(_root_.gaussianPi N))
      ≤ (2 / (N : ℝ)) ^ i := by
    simpa [gammaNorm] using integral_inv_even_gaussianPi_le (n := N) (j := i) hN
  have hsnd0 : (0 : ℝ) ≤ ∫ y : Fin N → ℝ,
      gammaNorm y ^ (-((2 * i : ℕ) : ℝ)) ∂(_root_.gaussianPi N) :=
    integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg _) _)
  have hprod : (∫ x : ℝ, ((N : ℝ) + 2) ^ i * x ^ (2 * i) ∂(gaussianReal 0 1)) *
      (∫ y : Fin N → ℝ, gammaNorm y ^ (-((2 * i : ℕ) : ℝ)) ∂(_root_.gaussianPi N)) ≤
      (((N : ℝ) + 2) ^ i * oneAddAbsMoment (2 * i)) * (2 / (N : ℝ)) ^ i :=
    mul_le_mul hfst hsnd hsnd0 (mul_nonneg (by positivity) (oneAddAbsMoment_nonneg _))
  refine hprod.trans ?_
  have hratio : ((N : ℝ) + 2) * (2 / (N : ℝ)) ≤ 6 := by
    have hNpos' : (0 : ℝ) < (N : ℝ) := by linarith
    have hrw : ((N : ℝ) + 2) * (2 / (N : ℝ)) = (2 * (N : ℝ) + 4) / (N : ℝ) := by
      field_simp
      ring
    rw [hrw, div_le_iff₀ hNpos']
    linarith
  have hpow : (((N : ℝ) + 2) ^ i) * (2 / (N : ℝ)) ^ i ≤ 6 ^ i := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hratio i
  calc (((N : ℝ) + 2) ^ i * oneAddAbsMoment (2 * i)) * (2 / (N : ℝ)) ^ i
      = ((((N : ℝ) + 2) ^ i) * (2 / (N : ℝ)) ^ i) * oneAddAbsMoment (2 * i) := by ring
    _ ≤ 6 ^ i * oneAddAbsMoment (2 * i) :=
        mul_le_mul_of_nonneg_right hpow (oneAddAbsMoment_nonneg _)


/-! ## The §6.3 residual estimate -/

/-- The paper's `C_k` for the residual estimate, made completely explicit: it depends only on the
polynomial `h` (through its degree and its coefficient `ℓ¹` norm) and on the one-dimensional
Gaussian moment `∫ (1+|x|)^{2 deg h + 6} dγ`. -/
def residualConst (p : Polynomial ℝ) : ℝ :=
  2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 * 2 ^ (2 * (p.natDegree + 3)) *
    (1 + 6 ^ (p.natDegree + 3) * oneAddAbsMoment (2 * (p.natDegree + 3)))

theorem residualConst_nonneg (p : Polynomial ℝ) : 0 ≤ residualConst p := by
  have hm : 0 ≤ 6 ^ (p.natDegree + 3) * oneAddAbsMoment (2 * (p.natDegree + 3)) :=
    mul_nonneg (by positivity) (oneAddAbsMoment_nonneg _)
  rw [residualConst]
  have h1 : (0 : ℝ) ≤ 2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
      2 ^ (2 * (p.natDegree + 3)) := by positivity
  exact mul_nonneg h1 (by linarith)

/-- **The scalar Gaussian expectation that §6.3 bounds by `C_k (θ₁⁴ + 1/n²)`.**

`Γ₁` is `z.1`, `Γ₃` is `z.2`, and the total dimension is `n = N + 2`.  This is precisely the
right-hand side of the paper's display

```text
‖T_res‖₂² = 𝔼[(h(Γ₁/√(|Γ₃|²/n)) − h(√(1−θ₁²)Γ₁/√((Γ₁²+|Γ₃|²)/n)))²],
```

i.e. the value of `‖T_res‖₂²` *after* Parseval has been applied to equations (19)–(20).  The
coefficient estimates using Hermite orthonormality are in
`UniqueGames.EldanMoshkovitz.Residual.Parseval`; the theorem here bounds the scalar expectation.

Unlike the printed argument, the polynomial weight here is evaluated at the *scaled* argument
`√n Γ₁/|Γ₃|`, not at `Γ₁`; the loss is absorbed by the exact even inverse-radial moment
`integral_inv_even_gaussianPi_le`, which is why the dimension hypothesis is `4(deg h + 3) + 1 ≤ N`
rather than a fixed constant. -/
theorem integral_sq_eval_radial_argument_sub_le (p : Polynomial ℝ) {N : ℕ}
    (hN : 4 * (p.natDegree + 3) + 1 ≤ N) {θ : ℝ} (hθ : θ ^ 2 ≤ 1) :
    ∫ z : ℝ × (Fin N → ℝ),
        (p.eval (Real.sqrt (1 - θ ^ 2) * z.1 /
              Real.sqrt ((z.1 ^ 2 + gammaNorm z.2 ^ 2) / ((N : ℝ) + 2))) -
            p.eval (radialArg z)) ^ 2 ∂(residualLaw N)
      ≤ residualConst p * (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
  have hNpos : 0 < N := by omega
  have hcast : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
  have hthnn : (0 : ℝ) ≤ θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2 := by positivity
  have hcnn : (0 : ℝ) ≤ 2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
      2 ^ (2 * (p.natDegree + 3)) * (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by positivity
  -- The pointwise estimate, with the scaled argument replaced by its moment weight.
  have hle : ∀ᵐ z ∂(residualLaw N),
      (p.eval (Real.sqrt (1 - θ ^ 2) * z.1 /
            Real.sqrt ((z.1 ^ 2 + gammaNorm z.2 ^ 2) / ((N : ℝ) + 2))) -
          p.eval (radialArg z)) ^ 2 ≤
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 * 2 ^ (2 * (p.natDegree + 3)) *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) * (1 + radialArg z ^ (2 * (p.natDegree + 3))) := by
    filter_upwards [ae_snd_ne_zero N hNpos] with z hz
    have hr : 0 < gammaNorm z.2 := gammaNorm_pos hz
    have h1 := sq_eval_radial_argument_sub_le p (n := N + 2) (by omega) (a := z.1)
      (r := gammaNorm z.2) hr hθ
    rw [hcast, residualExp] at h1
    have hAeq : radialArg z = z.1 / Real.sqrt (gammaNorm z.2 ^ 2 / ((N : ℝ) + 2)) := rfl
    rw [← hAeq] at h1
    refine h1.trans ?_
    have h2 := one_add_abs_pow_le (radialArg z) (p.natDegree + 3)
    calc 2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          (1 + |radialArg z|) ^ (2 * (p.natDegree + 3)) *
          (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)
        ≤ 2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 *
          (2 ^ (2 * (p.natDegree + 3)) * (1 + radialArg z ^ (2 * (p.natDegree + 3)))) *
          (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hthnn
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 * 2 ^ (2 * (p.natDegree + 3)) *
            (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
            (1 + radialArg z ^ (2 * (p.natDegree + 3))) := by ring
  -- The dominating function is integrable.
  have hpow : Integrable
      (fun z : ℝ × (Fin N → ℝ) => radialArg z ^ (2 * (p.natDegree + 3))) (residualLaw N) :=
    integrable_radialArg_pow (by omega)
  have hint : Integrable (fun z : ℝ × (Fin N → ℝ) =>
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 * 2 ^ (2 * (p.natDegree + 3)) *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) * (1 + radialArg z ^ (2 * (p.natDegree + 3))))
      (residualLaw N) :=
    (((integrable_const (1 : ℝ)).add hpow)).const_mul _
  have hnn : (0 : ℝ × (Fin N → ℝ) → ℝ) ≤ᵐ[residualLaw N] fun z =>
      (p.eval (Real.sqrt (1 - θ ^ 2) * z.1 /
            Real.sqrt ((z.1 ^ 2 + gammaNorm z.2 ^ 2) / ((N : ℝ) + 2))) -
          p.eval (radialArg z)) ^ 2 :=
    Filter.Eventually.of_forall (fun z => sq_nonneg _)
  refine (integral_mono_of_nonneg hnn hint hle).trans ?_
  -- Evaluate the integral of the dominating function.
  have hval : ∫ z : ℝ × (Fin N → ℝ),
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 * 2 ^ (2 * (p.natDegree + 3)) *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) * (1 + radialArg z ^ (2 * (p.natDegree + 3)))
      ∂(residualLaw N) =
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 * 2 ^ (2 * (p.natDegree + 3)) *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
        (1 + ∫ z, radialArg z ^ (2 * (p.natDegree + 3)) ∂(residualLaw N)) := by
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hpow]
    simp
  rw [hval]
  have hmom := integral_radialArg_pow_le (N := N) (i := p.natDegree + 3) (by omega)
  have hstep : (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 * 2 ^ (2 * (p.natDegree + 3)) *
      (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
      (1 + ∫ z, radialArg z ^ (2 * (p.natDegree + 3)) ∂(residualLaw N)) ≤
      (2 * (absCoeffSum p * (p.natDegree : ℝ)) ^ 2 * 2 ^ (2 * (p.natDegree + 3)) *
        (θ ^ 4 + 1 / ((N : ℝ) + 2) ^ 2)) *
        (1 + 6 ^ (p.natDegree + 3) * oneAddAbsMoment (2 * (p.natDegree + 3))) := by
    refine mul_le_mul_of_nonneg_left ?_ hcnn
    linarith
  refine hstep.trans (le_of_eq ?_)
  rw [residualConst]
  ring


end

end UniqueGames.EldanMoshkovitz
