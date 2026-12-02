import Gaussian.Hypercontractivity.OU.DualSqrtTwo
import Gaussian.Hypercontractivity.OU.GeneralTime

/-!
# Dual Gaussian hypercontractivity at every correlation

The **dual** form of Gaussian hypercontractivity

`𝔼_{s-correlated}[f(X) f(Y)] ≤ (∫ |f|^{1+s})^{2/(1+s)}`

for **every** `s ∈ (0, 1)` and bounded measurable `f` (`gaussian_bonami_beckner_of_bdd`).

The proof uses the primal estimate at an arbitrary time from
`Gaussian.Hypercontractivity.OU.GeneralTime`, the duality identities at a general correlation,
Hölder at the conjugate pair `(1+s, (1+s)/s)`, and the semigroup tower law. The extension from
bounded measurable inputs to `MemLp f 2` is in
`Gaussian.Hypercontractivity.BonamiBecknerTruncation`.

All bounded-input statements carry measurability and a uniform absolute bound. Since `γⁿ` is a
probability measure, these hypotheses provide the integrability needed for every displayed
Bochner integral. At `s = 1/2` the result specializes to
`gaussian_bonami_beckner_half_of_bdd`; the cases `f = 0` and `f = 1` give equality, and
the limits `s ↑ 1` and `s ↓ 0` recover the `L²` identity and Jensen's inequality, respectively.
-/

namespace Gaussian
namespace Hypercontractivity

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-! ## Hölder at a general conjugate pair -/

/-- **Hölder** at an arbitrary conjugate pair `(p, q)` for bounded measurable functions on `γⁿ`.

This is `integral_mul_le_rpow_three_halves_mul_rpow_three` with the exponents left free; the
`MemLp` side conditions come from boundedness on a probability measure. -/
lemma integral_mul_le_rpow_mul_rpow_of_bdd {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (u v : (Fin n → ℝ) → ℝ) (hu_meas : Measurable u) (hv_meas : Measurable v)
    (Mu Mv : ℝ) (huM : ∀ z, |u z| ≤ Mu) (hvM : ∀ z, |v z| ≤ Mv) :
    ∫ x, u x * v x ∂(Gaussian.gaussianPi n)
      ≤ (∫ x, |u x| ^ p ∂(Gaussian.gaussianPi n)) ^ (1 / p)
        * (∫ x, |v x| ^ q ∂(Gaussian.gaussianPi n)) ^ (1 / q) := by
  classical
  have hu_mem : MemLp u (ENNReal.ofReal p) (Gaussian.gaussianPi n) :=
    MemLp.of_bound hu_meas.aestronglyMeasurable Mu
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using huM z)
  have hv_mem : MemLp v (ENNReal.ofReal q) (Gaussian.gaussianPi n) :=
    MemLp.of_bound hv_meas.aestronglyMeasurable Mv
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hvM z)
  have hH := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (μ := Gaussian.gaussianPi n) hpq hu_mem hv_mem
  simp only [Real.norm_eq_abs] at hH
  have hmul_int : Integrable (fun x => u x * v x) (Gaussian.gaussianPi n) := by
    refine Integrable.of_bound (hu_meas.mul hv_meas).aestronglyMeasurable (Mu * Mv) ?_
    filter_upwards with z
    have h0u : (0 : ℝ) ≤ Mu := le_trans (abs_nonneg _) (huM z)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (huM z) (hvM z) (abs_nonneg _) h0u
  have habs_int : Integrable (fun x => |u x| * |v x|) (Gaussian.gaussianPi n) := by
    refine Integrable.of_bound
      ((hu_meas.abs).mul (hv_meas.abs)).aestronglyMeasurable (Mu * Mv) ?_
    filter_upwards with z
    have h0u : (0 : ℝ) ≤ Mu := le_trans (abs_nonneg _) (huM z)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
    exact mul_le_mul (huM z) (hvM z) (abs_nonneg _) h0u
  have hle : ∫ x, u x * v x ∂(Gaussian.gaussianPi n) ≤ ∫ x, |u x| * |v x| ∂(Gaussian.gaussianPi n) := by
    refine integral_mono hmul_int habs_int ?_
    intro x
    calc u x * v x ≤ |u x * v x| := le_abs_self _
      _ = |u x| * |v x| := abs_mul _ _
  exact hle.trans hH

/-! ## The tower law at a general correlation -/

/-- **The tower law folded through the semigroup property**, at a general correlation:

`𝔼_{ρ²}[f(X) f(Y)] = ∫ f · U_ρ(U_ρ f)`.

This is `gaussianExpectation_half_eq_integral_mul_noiseOp_noiseOp` with `ρ = 1/√2` replaced by an
arbitrary `ρ` with `ρ² < 1`. -/
lemma gaussianExpectation_sq_eq_integral_mul_noiseOp_noiseOp
    (ρ : ℝ) (hρ_sq : ρ ^ 2 < 1)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) (M : ℝ) (hM : ∀ z, |f z| ≤ M) :
    Gaussian.gaussianExpectation (n := n) (ρ ^ 2) (fun x y => f x * f y)
      = ∫ x, f x * gaussianNoiseOp n ρ (gaussianNoiseOp n ρ f) x ∂(Gaussian.gaussianPi n) := by
  classical
  have hM0 : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) (hM (fun _ => 0))
  have haffine :
      Measurable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
        f (fun i => (ρ ^ 2) * z₁z₂.1 i
            + Real.sqrt (1 - (ρ ^ 2) ^ 2) * z₁z₂.2 i)) := by
    refine hf_meas.comp (Measurable.of_eval fun i => ?_)
    exact ((measurable_pi_apply i).comp measurable_fst).const_mul _ |>.add
      (((measurable_pi_apply i).comp measurable_snd).const_mul _)
  have h_int :
      Integrable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          (f z₁z₂.1) * f (fun i => (ρ ^ 2) * z₁z₂.1 i
              + Real.sqrt (1 - (ρ ^ 2) ^ 2) * z₁z₂.2 i))
        ((Gaussian.gaussianPi n).prod (Gaussian.gaussianPi n)) := by
    refine Integrable.of_bound
      ((hf_meas.comp measurable_fst).mul haffine).aestronglyMeasurable (M * M) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0
  have htower := Gaussian.gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp (n := n)
    (ρ ^ 2) f f hf_meas hf_meas h_int
  rw [htower]
  have hsemi := Gaussian.gaussianNoiseOp_semigroup_of_sq_lt_one (n := n)
    ρ ρ hρ_sq hρ_sq f hf_meas ⟨M, hM⟩
  rw [show ρ * ρ = ρ ^ 2 from (pow_two ρ).symm] at hsemi
  rw [hsemi]

/-! ## The dual endpoint at an arbitrary time -/

/-- **Gaussian Bonami–Beckner (dual form) at correlation `ρ = e^{-T}`**, for bounded measurable
`f` and any `T > 0`:

`𝔼_{ρ²-correlated}[f(X) f(Y)] ≤ (∫ |f|^{1+ρ²})^{2/(1+ρ²)}`.

The argument is the one for `gaussian_bonami_beckner_half_of_bdd`, with the exponent pair
`(3/2, 3)` replaced by `(1 + s, q)` where `s = ρ² = e^{-2T}` and
`q = 1 + e^{2T} = (1+s)/s = gaussianGrossQ T`. The saturation `ρ²(q−1) = 1` holds for every `T`,
so the same six steps go through. -/
theorem gaussian_bonami_beckner_of_bdd_time
    (T : ℝ) (hT0 : 0 < T)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (M : ℝ) (hM_pos : 0 < M) (hM : ∀ z, |f z| ≤ M) :
    Gaussian.gaussianExpectation (n := n) (Real.exp (-T) ^ 2) (fun x y => f x * f y)
      ≤ (∫ x, |f x| ^ (1 + Real.exp (-T) ^ 2) ∂(Gaussian.gaussianPi n)) ^
          (2 / (1 + Real.exp (-T) ^ 2)) := by
  classical
  set ρ : ℝ := Real.exp (-T) with hρdef
  set s : ℝ := ρ ^ 2 with hsdef
  set q : ℝ := gaussianGrossQ T with hqdef
  -- Basic facts about `ρ`, `s`, `q`.
  have hρ_pos : 0 < ρ := by rw [hρdef]; exact Real.exp_pos _
  have hρ_lt_one : ρ < 1 := by
    rw [hρdef]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hs_pos : 0 < s := by rw [hsdef]; positivity
  have hs_lt_one : s < 1 := by
    rw [hsdef]
    nlinarith [hρ_pos, hρ_lt_one]
  have hρ_sq_lt : ρ ^ 2 < 1 := hs_lt_one
  have hq_pos : 0 < q := by
    rw [hqdef]; exact lt_trans zero_lt_one (gaussianGrossQ_one_lt T)
  -- `s * q = 1 + s`, i.e. `q = (1+s)/s`.
  have hexp_mul : Real.exp (-T) ^ 2 * Real.exp (2 * T) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have hsq : s * q = 1 + s := by
    have hexpand : s * q = s * 1 + Real.exp (-T) ^ 2 * Real.exp (2 * T) := by
      rw [hqdef, gaussianGrossQ, hsdef, hρdef]; ring
    rw [hexpand, hexp_mul]
    ring
  have hq_eq : q = (1 + s) / s := by
    field_simp
    linarith [hsq]
  have hp_pos : (0 : ℝ) < 1 + s := by linarith
  have hconj : Real.HolderConjugate (1 + s) q := by
    refine Real.holderConjugate_iff.2 ⟨by linarith, ?_⟩
    rw [hq_eq]
    field_simp
  -- The two operators and their bounds.
  set g : (Fin n → ℝ) → ℝ := gaussianNoiseOp n ρ f with hgdef
  have hg_meas : Measurable g := by
    rw [hgdef]
    exact (Gaussian.stronglyMeasurable_gaussianNoiseOp n ρ f hf_meas).measurable
  have hgM : ∀ z, |g z| ≤ M := by
    intro z
    rw [hgdef]
    exact Gaussian.abs_gaussianNoiseOp_le_of_abs_le (n := n) (ρ := ρ) (f := f) (M := M) hM z
  have hUg_meas : Measurable (gaussianNoiseOp n ρ g) :=
    (Gaussian.stronglyMeasurable_gaussianNoiseOp n ρ g hg_meas).measurable
  have hUgM : ∀ z, |gaussianNoiseOp n ρ g z| ≤ M := fun z =>
    Gaussian.abs_gaussianNoiseOp_le_of_abs_le (n := n) (ρ := ρ) (f := g) (M := M) hgM z
  -- Abbreviations for the two sides.
  set A : ℝ := ∫ x, f x * gaussianNoiseOp n ρ g x ∂(Gaussian.gaussianPi n) with hAdef
  set B : ℝ := (∫ x, |f x| ^ (1 + s) ∂(Gaussian.gaussianPi n)) ^ (1 / (1 + s)) with hBdef
  have hint_nonneg : (0 : ℝ) ≤ ∫ x, |f x| ^ (1 + s) ∂(Gaussian.gaussianPi n) :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hB_nonneg : 0 ≤ B := by rw [hBdef]; exact Real.rpow_nonneg hint_nonneg _
  -- Steps 1+2: the left-hand side is `A`.
  have hLHS : Gaussian.gaussianExpectation (n := n) s (fun x y => f x * f y) = A := by
    rw [hAdef, hgdef, hsdef]
    exact gaussianExpectation_sq_eq_integral_mul_noiseOp_noiseOp ρ hρ_sq_lt f hf_meas M hM
  -- Step 3: `A = ∫ g²`, by self-adjointness of `U_ρ`.
  have hA_eq_sq : A = ∫ x, (g x) ^ (2 : ℝ) ∂(Gaussian.gaussianPi n) := by
    have hswap :
        ∫ x, g x * gaussianNoiseOp n ρ f x ∂(Gaussian.gaussianPi n)
          = ∫ x, f x * gaussianNoiseOp n ρ g x ∂(Gaussian.gaussianPi n) :=
      integral_mul_gaussianNoiseOp_comm ρ
        (by rw [abs_of_pos hρ_pos]; exact hρ_lt_one) f g hf_meas hg_meas M M hM hgM
    rw [hAdef, ← hswap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show g x * gaussianNoiseOp n ρ f x = (g x) ^ (2 : ℝ)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hgdef]
    ring
  -- `x ^ (2 : ℝ)` is nonnegative even for a negative base (`Real.rpow_natCast`).
  have hg_sq_nonneg : ∀ x, (0 : ℝ) ≤ (g x) ^ (2 : ℝ) := by
    intro x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    positivity
  have hA_nonneg : 0 ≤ A := by
    rw [hA_eq_sq]
    exact integral_nonneg hg_sq_nonneg
  -- Step 5: the primal endpoint at time `T`, applied to `g`.
  have hOU : ∀ (h : (Fin n → ℝ) → ℝ), ornsteinUhlenbeck' n T h = gaussianNoiseOp n ρ h := by
    intro h
    rw [hρdef]
    rfl
  have hEndpoint :
      ∫ x, |gaussianNoiseOp n ρ g x| ^ q ∂(Gaussian.gaussianPi n)
        ≤ (∫ x, (g x) ^ (2 : ℝ) ∂(Gaussian.gaussianPi n)) ^ (q / 2) := by
    have h := gaussianOUHypercontractive_of_bdd_general (n := n) g hg_meas hM_pos hgM T hT0
    rw [hOU g] at h
    exact h
  -- Step 4: Hölder at `(1+s, q)`.
  have hHolder : A ≤ B * (∫ x, |gaussianNoiseOp n ρ g x| ^ q ∂(Gaussian.gaussianPi n)) ^ (1 / q) := by
    rw [hAdef, hBdef]
    exact integral_mul_le_rpow_mul_rpow_of_bdd hconj f (gaussianNoiseOp n ρ g)
      hf_meas hUg_meas M M hM hUgM
  -- Combine 4 and 5 into `A ≤ B * √A`.
  have hA_le : A ≤ B * Real.sqrt A := by
    refine hHolder.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hB_nonneg
    have hlhs_nonneg : 0 ≤ ∫ x, |gaussianNoiseOp n ρ g x| ^ q ∂(Gaussian.gaussianPi n) :=
      integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
    have hsq_nonneg : 0 ≤ ∫ x, (g x) ^ (2 : ℝ) ∂(Gaussian.gaussianPi n) :=
      integral_nonneg hg_sq_nonneg
    have hstep :
        (∫ x, |gaussianNoiseOp n ρ g x| ^ q ∂(Gaussian.gaussianPi n)) ^ (1 / q)
          ≤ ((∫ x, (g x) ^ (2 : ℝ) ∂(Gaussian.gaussianPi n)) ^ (q / 2)) ^ (1 / q) :=
      Real.rpow_le_rpow hlhs_nonneg hEndpoint (one_div_nonneg.2 hq_pos.le)
    refine hstep.trans (le_of_eq ?_)
    rw [← Real.rpow_mul hsq_nonneg, hA_eq_sq, Real.sqrt_eq_rpow]
    congr 1
    field_simp
  -- Step 6: `A ≤ B √A` gives `A ≤ B²`.
  have hfinal : A ≤ B ^ 2 := le_sq_of_le_mul_sqrt hA_nonneg hB_nonneg hA_le
  rw [hLHS]
  refine hfinal.trans (le_of_eq ?_)
  rw [hBdef, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hint_nonneg]
  congr 1
  push_cast
  ring

/-- **Gaussian Bonami–Beckner (dual form) for every `s ∈ (0, 1)`**, for bounded measurable `f`:

`𝔼_{s-correlated}[f(X) f(Y)] ≤ (∫ |f|^{1+s})^{2/(1+s)}`.

This is the `s`-parameterisation of `gaussian_bonami_beckner_of_bdd_time`, via `T = -(log s)/2`
(so that `e^{-2T} = s`; `T > 0 ⟺ s < 1`).

It is exactly `Gaussian.Hypercontractivity.gaussian_bonami_beckner` restricted to bounded
measurable `f`; the point `s = 1/2` recovers `gaussian_bonami_beckner_half_of_bdd`. -/
theorem gaussian_bonami_beckner_of_bdd
    (s : ℝ) (hs_pos : 0 < s) (hs1 : s < 1)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (M : ℝ) (hM_pos : 0 < M) (hM : ∀ z, |f z| ≤ M) :
    Gaussian.gaussianExpectation (n := n) s (fun x y => f x * f y)
      ≤ (∫ x, |f x| ^ (1 + s) ∂(Gaussian.gaussianPi n)) ^ (2 / (1 + s)) := by
  set T : ℝ := -(Real.log s) / 2 with hTdef
  have hlog_neg : Real.log s < 0 := Real.log_neg hs_pos hs1
  have hT0 : 0 < T := by rw [hTdef]; linarith
  have hexp : Real.exp (-T) ^ 2 = s := by
    rw [hTdef]
    rw [← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * -(-(Real.log s) / 2) = Real.log s by push_cast; ring]
    exact Real.exp_log hs_pos
  have h := gaussian_bonami_beckner_of_bdd_time (n := n) T hT0 f hf_meas M hM_pos hM
  rwa [hexp] at h

/-- The `s ∈ [1/2, 1)` special case of `gaussian_bonami_beckner_of_bdd`. -/
theorem gaussian_bonami_beckner_of_bdd_of_half_le
    (s : ℝ) (hs_half : 1 / 2 ≤ s) (hs1 : s < 1)
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (M : ℝ) (hM_pos : 0 < M) (hM : ∀ z, |f z| ≤ M) :
    Gaussian.gaussianExpectation (n := n) s (fun x y => f x * f y)
      ≤ (∫ x, |f x| ^ (1 + s) ∂(Gaussian.gaussianPi n)) ^ (2 / (1 + s)) :=
  gaussian_bonami_beckner_of_bdd s (by linarith) hs1 f hf_meas M hM_pos hM

end

end Hypercontractivity
end Gaussian
