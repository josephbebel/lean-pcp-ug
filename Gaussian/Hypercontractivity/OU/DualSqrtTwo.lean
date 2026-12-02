import Gaussian.Hypercontractivity.OU.Concrete
import Gaussian.NoiseStability.ExpectationSwap
import Gaussian.NoiseOp.Semigroup

/-!
# Dual Gaussian hypercontractivity at `s = 1/2`

The **dual** `(3/2, 2)` form of Gaussian hypercontractivity at `s = 1/2`, obtained from the
*primal* `(2 → 3)` estimate `Gaussian.mooGaussianOUHypercontractiveSqrtTwo_of_bdd_theorem` by the
standard self-adjointness + Hölder duality argument.

## Context

`Gaussian.Hypercontractivity.BonamiBeckner` states

`𝔼_{s-correlated}[f(X) f(Y)] ≤ (∫ |f|^{1+s})^{2/(1+s)}`

for `0 < s < 1`. This file proves **the single point `s = 1/2`, for bounded measurable `f`**.

Writing `ρ = √s`, the duality argument needs the primal bound `‖U_ρ h‖_q ≤ ‖h‖₂` at
`q = (1+s)/s`; the constraint `ρ²(q−1) = s · (1/s) = 1` is saturated for every `s`. At `s = 1/2`
this is the primal estimate at `q = 3`, `ρ = 1/√2`. `Gaussian.Hypercontractivity.OU.DualGeneral`
runs the same six steps for every `s ∈ (0, 1)` (bounded `f`), and
`Gaussian.Hypercontractivity.BonamiBecknerTruncation` extends that to `f ∈ L²` by truncation.

## The argument

With `ρ = 1/√2`, `g := U_ρ f`, `A := ∫ g²`, `B := (∫|f|^{3/2})^{2/3} = ‖f‖_{3/2}`:

1. `𝔼_{1/2}[f(X)f(Y)] = ∫ f · U_{1/2} f`            (tower law)
2. `U_{1/2} f = U_ρ (U_ρ f) = U_ρ g`                  (semigroup, `ρ² = 1/2`)
3. `A = ∫ (U_ρ f) · g = ∫ f · (U_ρ g)`                (self-adjointness of `U_ρ`)
   — so the left-hand side of (1) *is* `A`.
4. `A = ∫ f · U_ρ g ≤ B · (∫ |U_ρ g|³)^{1/3}`         (Hölder, `3/2` and `3` conjugate)
5. `∫ |U_ρ g|³ ≤ (∫ g²)^{3/2} = A^{3/2}`              (the primal estimate, applied to `g`)
6. `A ≤ B · √A`, hence `A ≤ B²`                       (`le_sq_of_le_mul_sqrt` below)

## Integrability

`gaussianExpectation`, `∫ f · U_ρ g` and `∫ |f|^{3/2}` are Bochner integrals, which return `0`
on non-integrable integrands, so a bound of this shape can be vacuously true. That is
why every statement here carries `Measurable f` **and** a uniform bound `∀ z, |f z| ≤ M`: on a
probability measure a bounded measurable function is in every `L^p`, so every integral appearing
below is finite and none of the inequalities is vacuous. (Boundedness is also what the primal
estimate `mooGaussianOUHypercontractiveSqrtTwo_of_bdd_theorem` requires, and it is satisfied by
the indicator to which the level-`d` inequality applies the result.)

Sanity checks: at `f = 0` both sides are `0`; for `f = 1` the left side is `1` and the right side
is `1`; the left side is `≥ 0` because it equals `∫ g² ≥ 0`, consistent with the right side being
a power of a nonnegative integral.
-/

namespace Gaussian
namespace Hypercontractivity

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-! ## An algebraic lemma -/

/-- If `A ≤ B · √A` with `A, B ≥ 0`, then `A ≤ B²`.

This is step 6 of the duality argument: it is what turns the self-improving bound
`‖U_ρ f‖₂² ≤ ‖f‖_{3/2} · ‖U_ρ f‖₂` into `‖U_ρ f‖₂² ≤ ‖f‖_{3/2}²`. -/
lemma le_sq_of_le_mul_sqrt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A ≤ B * Real.sqrt A) : A ≤ B ^ 2 := by
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · rw [← hA0]
    positivity
  · have hs : 0 < Real.sqrt A := Real.sqrt_pos.2 hApos
    have hsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
    have hle : Real.sqrt A ≤ B := by nlinarith [hs, hsq]
    nlinarith [hs, hsq, hle]

/-! ## The auxiliary steps

Self-adjointness of `U_ρ`, Hölder at `(3/2, 3)`, and the tower law at `s = 1/2`, each stated as a
separate lemma.
-/

/-- **Self-adjointness of the Ornstein–Uhlenbeck operator** on bounded measurable functions:
`∫ g · U_ρ f = ∫ f · U_ρ g`.

The ingredients are in `Gaussian.NoiseStability.ExpectationSwap`:
`Gaussian.gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp` (the tower law
`𝔼_ρ[g(X) f(Y)] = ∫ g · U_ρ f`) and `Gaussian.gaussianExpectation_swap` (swap-invariance of the
correlated law). Their integrability side conditions are discharged by `Integrable.of_bound`:
both integrands are bounded by `Mf * Mg` and the measures involved are probability measures. -/
lemma integral_mul_gaussianNoiseOp_comm (ρ : ℝ) (hρ : |ρ| < 1)
    (f g : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) (hg_meas : Measurable g)
    (Mf Mg : ℝ) (hfM : ∀ z, |f z| ≤ Mf) (hgM : ∀ z, |g z| ≤ Mg) :
    ∫ x, g x * gaussianNoiseOp n ρ f x ∂(Gaussian.gaussianPi n)
      = ∫ x, f x * gaussianNoiseOp n ρ g x ∂(Gaussian.gaussianPi n) := by
  classical
  have hMf0 : (0 : ℝ) ≤ Mf := le_trans (abs_nonneg _) (hfM (fun _ => 0))
  have hMg0 : (0 : ℝ) ≤ Mg := le_trans (abs_nonneg _) (hgM (fun _ => 0))
  -- Measurability of the affine composition `(z₁, z₂) ↦ h (ρ z₁ + √(1-ρ²) z₂)`.
  have haffine : ∀ h : (Fin n → ℝ) → ℝ, Measurable h →
      Measurable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
        h (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)) := by
    intro h hh
    refine hh.comp (Measurable.of_eval fun i => ?_)
    exact ((measurable_pi_apply i).comp measurable_fst).const_mul _ |>.add
      (((measurable_pi_apply i).comp measurable_snd).const_mul _)
  -- The tower law's integrability hypothesis, for either ordering.
  have htower_int : ∀ (a b : (Fin n → ℝ) → ℝ) (Ma Mb : ℝ), Measurable a → Measurable b →
      (∀ z, |a z| ≤ Ma) → (∀ z, |b z| ≤ Mb) → 0 ≤ Ma →
      Integrable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          (a z₁z₂.1) * b (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i))
        ((Gaussian.gaussianPi n).prod (Gaussian.gaussianPi n)) := by
    intro a b Ma Mb ha hb haM hbM hMa0
    refine Integrable.of_bound
      ((ha.comp measurable_fst).mul (haffine b hb)).aestronglyMeasurable (Ma * Mb) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (haM _) (hbM _) (abs_nonneg _) hMa0
  -- Both sides as correlated expectations.
  have hL := Gaussian.gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp (n := n) ρ g f
    hg_meas hf_meas (htower_int g f Mg Mf hg_meas hf_meas hgM hfM hMg0)
  have hR := Gaussian.gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp (n := n) ρ f g
    hf_meas hg_meas (htower_int f g Mf Mg hf_meas hg_meas hfM hgM hMf0)
  rw [← hL, ← hR]
  -- Swap-invariance of the correlated law, applied to `F x y = f x * g y`.
  have hswap_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          (fun x y => f x * g y) (fun i => (xy i).1) (fun i => (xy i).2))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
    have hmeas :
        Measurable (fun xy : Fin n → ℝ × ℝ =>
          f (fun i => (xy i).1) * g (fun i => (xy i).2)) := by
      refine (hf_meas.comp (Measurable.of_eval fun i => ?_)).mul
        (hg_meas.comp (Measurable.of_eval fun i => ?_))
      · exact measurable_fst.comp (measurable_pi_apply i)
      · exact measurable_snd.comp (measurable_pi_apply i)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Mf * Mg) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hfM _) (hgM _) (abs_nonneg _) hMf0
  have hswap := Gaussian.gaussianExpectation_swap (n := n) ρ hρ (fun x y => f x * g y) hswap_int
  -- `gaussianExpectation ρ (fun x y => f y * g x) = gaussianExpectation ρ (fun x y => f x * g y)`,
  -- and the left side is `gaussianExpectation ρ (fun x y => g x * f y)` up to `mul_comm`.
  calc Gaussian.gaussianExpectation (n := n) ρ (fun x y => g x * f y)
      = Gaussian.gaussianExpectation (n := n) ρ (fun x y => (fun x y => f x * g y) y x) := by
        simp only [mul_comm]
    _ = Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * g y) := hswap

/-- **Hölder** at the conjugate pair `(3/2, 3)` for bounded measurable functions on `γⁿ`.

`∫ u · v ≤ (∫ |u|^{3/2})^{2/3} · (∫ |v|³)^{1/3}`.

Instantiates `MeasureTheory.integral_mul_norm_le_Lp_mul_Lq` at `p = 3/2`, `q = 3` (conjugate since
`(3/2)⁻¹ + 3⁻¹ = 2/3 + 1/3 = 1`).  The `MemLp` side conditions come from boundedness on the
probability measure `γⁿ`. -/
lemma integral_mul_le_rpow_three_halves_mul_rpow_three
    (u v : (Fin n → ℝ) → ℝ) (hu_meas : Measurable u) (hv_meas : Measurable v)
    (Mu Mv : ℝ) (huM : ∀ z, |u z| ≤ Mu) (hvM : ∀ z, |v z| ≤ Mv) :
    ∫ x, u x * v x ∂(Gaussian.gaussianPi n)
      ≤ (∫ x, |u x| ^ (3 / 2 : ℝ) ∂(Gaussian.gaussianPi n)) ^ (2 / 3 : ℝ)
        * (∫ x, |v x| ^ (3 : ℕ) ∂(Gaussian.gaussianPi n)) ^ (1 / 3 : ℝ) := by
  classical
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hu_mem : MemLp u (ENNReal.ofReal (3 / 2 : ℝ)) (Gaussian.gaussianPi n) :=
    MemLp.of_bound hu_meas.aestronglyMeasurable Mu
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using huM z)
  have hv_mem : MemLp v (ENNReal.ofReal (3 : ℝ)) (Gaussian.gaussianPi n) :=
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
  refine hle.trans (hH.trans (le_of_eq ?_))
  -- Match the exponents: `1/(3/2) = 2/3`, and `|v|^(3:ℝ) = |v|^(3:ℕ)`.
  have hv_pow : ∀ x, |v x| ^ (3 : ℝ) = |v x| ^ (3 : ℕ) := by
    intro x
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
  simp only [hv_pow]
  norm_num

/-- **The tower law specialised to `s = 1/2` and folded through the semigroup property.**

`𝔼_{1/2}[f(X) f(Y)] = ∫ f · U_{1/√2}(U_{1/√2} f)`.

Combines `Gaussian.gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp` at `ρ = 1/2` with
`Gaussian.gaussianNoiseOp_semigroup_of_sq_lt_one` at `ρ₁ = ρ₂ = 1/√2` (whose product is
`1/2`, and whose hypotheses `ρᵢ² < 1`, `Measurable f`, `f` bounded are all met here).

The tower law's integrability side condition is discharged by `Integrable.of_bound` (`|f ⊗ f| ≤ M²`
on a probability measure). -/
lemma gaussianExpectation_half_eq_integral_mul_noiseOp_noiseOp
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f) (M : ℝ) (hM : ∀ z, |f z| ≤ M) :
    Gaussian.gaussianExpectation (n := n) (1 / 2 : ℝ) (fun x y => f x * f y)
      = ∫ x, f x *
          gaussianNoiseOp n (1 / Real.sqrt 2)
            (gaussianNoiseOp n (1 / Real.sqrt 2) f) x ∂(Gaussian.gaussianPi n) := by
  classical
  have hM0 : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) (hM (fun _ => 0))
  have haffine :
      Measurable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
        f (fun i => (1 / 2 : ℝ) * z₁z₂.1 i
            + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * z₁z₂.2 i)) := by
    refine hf_meas.comp (Measurable.of_eval fun i => ?_)
    exact ((measurable_pi_apply i).comp measurable_fst).const_mul _ |>.add
      (((measurable_pi_apply i).comp measurable_snd).const_mul _)
  have h_int :
      Integrable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          (f z₁z₂.1) * f (fun i => (1 / 2 : ℝ) * z₁z₂.1 i
              + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * z₁z₂.2 i))
        ((Gaussian.gaussianPi n).prod (Gaussian.gaussianPi n)) := by
    refine Integrable.of_bound
      ((hf_meas.comp measurable_fst).mul haffine).aestronglyMeasurable (M * M) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0
  have htower := Gaussian.gaussianExpectation_mul_eq_integral_mul_gaussianNoiseOp (n := n)
    (1 / 2 : ℝ) f f hf_meas hf_meas h_int
  rw [htower]
  -- `U_{1/√2} ∘ U_{1/√2} = U_{1/2}`.
  have hsq : ((1 : ℝ) / Real.sqrt 2) ^ 2 < 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hprod : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsemi := Gaussian.gaussianNoiseOp_semigroup_of_sq_lt_one (n := n)
    (1 / Real.sqrt 2) (1 / Real.sqrt 2) hsq hsq f hf_meas ⟨M, hM⟩
  rw [hprod] at hsemi
  rw [hsemi]

/-! ## The dual endpoint -/

/-- **Gaussian Bonami–Beckner (dual form) at `s = 1/2`, for bounded measurable `f`.**

`𝔼_{(1/2)-correlated}[f(X) f(Y)] ≤ (∫ |f|^{3/2})^{4/3}`.

This is the `s = 1/2` instance of `Gaussian.Hypercontractivity.gaussian_bonami_beckner`,
restricted to bounded measurable `f`; the bounded case for every `s ∈ (0, 1)` is
`gaussian_bonami_beckner_of_bdd`. The hypercontractive content is
`Gaussian.mooGaussianOUHypercontractiveSqrtTwo_of_bdd_theorem`, and the three lemmas above
supply the duality steps. -/
theorem gaussian_bonami_beckner_half_of_bdd
    (f : (Fin n → ℝ) → ℝ) (hf_meas : Measurable f)
    (M : ℝ) (hM_pos : 0 < M) (hM : ∀ z, |f z| ≤ M) :
    Gaussian.gaussianExpectation (n := n) (1 / 2 : ℝ) (fun x y => f x * f y)
      ≤ (∫ x, |f x| ^ (1 + (1 / 2 : ℝ)) ∂(Gaussian.gaussianPi n)) ^ (2 / (1 + (1 / 2 : ℝ))) := by
  classical
  set ρ : ℝ := 1 / Real.sqrt 2 with hρdef
  set g : (Fin n → ℝ) → ℝ := gaussianNoiseOp n ρ f with hgdef
  -- `ρ` is a legitimate correlation: `0 < ρ < 1` and `ρ ^ 2 = 1/2`.
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hρ_pos : 0 < ρ := by rw [hρdef]; positivity
  have hρ_sq : ρ ^ 2 = 1 / 2 := by
    rw [hρdef, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hρ_sq_lt : ρ ^ 2 < 1 := by rw [hρ_sq]; norm_num
  -- `g` is measurable and bounded by `M`, so the primal endpoint applies to it.
  have hg_meas : Measurable g := by
    rw [hgdef]
    exact (Gaussian.stronglyMeasurable_gaussianNoiseOp n ρ f hf_meas).measurable
  have hgM : ∀ z, |g z| ≤ M := by
    intro z
    rw [hgdef]
    exact Gaussian.abs_gaussianNoiseOp_le_of_abs_le (n := n) (ρ := ρ) (f := f) (M := M) hM z
  set A : ℝ := ∫ x, f x * gaussianNoiseOp n ρ g x ∂(Gaussian.gaussianPi n) with hAdef
  set B : ℝ := (∫ x, |f x| ^ (3 / 2 : ℝ) ∂(Gaussian.gaussianPi n)) ^ (2 / 3 : ℝ) with hBdef
  have hB_nonneg : 0 ≤ B := by
    rw [hBdef]
    exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _
  -- The left-hand side is `A`.
  have hLHS : Gaussian.gaussianExpectation (n := n) (1 / 2 : ℝ) (fun x y => f x * f y) = A := by
    rw [hAdef, hgdef]
    exact gaussianExpectation_half_eq_integral_mul_noiseOp_noiseOp f hf_meas M hM
  -- `A = ∫ g ^ 2`, by self-adjointness of `U_ρ`.
  have hA_eq_sq : A = ∫ x, (g x) ^ 2 ∂(Gaussian.gaussianPi n) := by
    have hswap :
        ∫ x, g x * gaussianNoiseOp n ρ f x ∂(Gaussian.gaussianPi n)
          = ∫ x, f x * gaussianNoiseOp n ρ g x ∂(Gaussian.gaussianPi n) :=
      integral_mul_gaussianNoiseOp_comm ρ
        (by rw [abs_of_pos hρ_pos]; nlinarith [hρ_sq]) f g hf_meas hg_meas M M hM hgM
    rw [hAdef, ← hswap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [hgdef]
    ring
  have hA_nonneg : 0 ≤ A := by
    rw [hA_eq_sq]
    exact integral_nonneg fun x => sq_nonneg _
  -- The primal endpoint applied to `g`.
  have hEndpoint :
      ∫ x, |gaussianNoiseOp n ρ g x| ^ (3 : ℕ) ∂(Gaussian.gaussianPi n)
        ≤ (∫ x, (g x) ^ (2 : ℕ) ∂(Gaussian.gaussianPi n)) ^ (3 / 2 : ℝ) := by
    have := Gaussian.mooGaussianOUHypercontractiveSqrtTwo_of_bdd_theorem
      (n := n) g hg_meas (M := M) hM_pos hgM
    rw [hρdef]
    exact this
  -- Hölder.
  have hHolder :
      A ≤ B * (∫ x, |gaussianNoiseOp n ρ g x| ^ (3 : ℕ) ∂(Gaussian.gaussianPi n)) ^ (1 / 3 : ℝ) := by
    rw [hAdef, hBdef]
    exact integral_mul_le_rpow_three_halves_mul_rpow_three f (gaussianNoiseOp n ρ g)
      hf_meas ((Gaussian.stronglyMeasurable_gaussianNoiseOp n ρ g hg_meas).measurable)
      M M hM
      (fun z => Gaussian.abs_gaussianNoiseOp_le_of_abs_le
        (n := n) (ρ := ρ) (f := g) (M := M) hgM z)
  -- Hölder and the endpoint give `A ≤ B * √A`.
  have hA_le : A ≤ B * Real.sqrt A := by
    refine hHolder.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hB_nonneg
    -- `(∫|U_ρ g|³)^{1/3} ≤ ((∫ g²)^{3/2})^{1/3} = (∫ g²)^{1/2} = √A`.
    have hsq_nonneg : 0 ≤ ∫ x, (g x) ^ (2 : ℕ) ∂(Gaussian.gaussianPi n) :=
      integral_nonneg fun x => by positivity
    have hlhs_nonneg : 0 ≤ ∫ x, |gaussianNoiseOp n ρ g x| ^ (3 : ℕ) ∂(Gaussian.gaussianPi n) :=
      integral_nonneg fun x => by positivity
    have hstep :
        (∫ x, |gaussianNoiseOp n ρ g x| ^ (3 : ℕ) ∂(Gaussian.gaussianPi n)) ^ (1 / 3 : ℝ)
          ≤ ((∫ x, (g x) ^ (2 : ℕ) ∂(Gaussian.gaussianPi n)) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hlhs_nonneg hEndpoint (by norm_num)
    refine hstep.trans (le_of_eq ?_)
    rw [← Real.rpow_mul hsq_nonneg, hA_eq_sq, Real.sqrt_eq_rpow]
    norm_num
  -- `A ≤ B √A` gives `A ≤ B²`.
  have hfinal : A ≤ B ^ 2 := le_sq_of_le_mul_sqrt hA_nonneg hB_nonneg hA_le
  rw [hLHS]
  refine hfinal.trans (le_of_eq ?_)
  rw [hBdef, ← Real.rpow_natCast _ 2, ← Real.rpow_mul
    (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)]
  norm_num

end

end Hypercontractivity
end Gaussian
