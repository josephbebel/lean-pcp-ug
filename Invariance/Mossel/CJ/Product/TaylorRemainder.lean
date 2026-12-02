import Invariance.Mossel.CJ.Product.Taylor

/-!
# Product Taylor remainder for the invariance principle

This file proves the analytic remainder estimate for the coordinatewise product smoother
`productSmooth ψ`, used for `truncProd` in Theorems 4.1 and 4.2 of Mossel, *Gaussian bounds for
noise correlation of functions*. The remainder is controlled by a third-derivative bound along
the one-dimensional product line `t ↦ ∏ j, ψ(base j + t inc j)`, together with the
identification of the first two line derivatives with the explicit product Taylor coefficients
from `Invariance.Mossel.CJ.Product.Taylor`; that identification is proved here.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/-- The ordered cubic sum `∑_{a,b,c} |inc a · inc b · inc c|` that bounds the third-order Taylor
remainder. -/
def orderedTripleAbs {k : ℕ} (inc : Fin k → ℝ) : ℝ :=
  ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, |inc a * inc b * inc c|

/-- The `ℓ¹` weight `∑_{j ∈ s} |inc j|` of the increment over a finite set of coordinates. -/
def productLineWeight {k : ℕ} (inc : Fin k → ℝ) (s : Finset (Fin k)) : ℝ :=
  ∑ j ∈ s, |inc j|

theorem productLineWeight_nonneg {k : ℕ} (inc : Fin k → ℝ)
    (s : Finset (Fin k)) :
    0 ≤ productLineWeight inc s := by
  unfold productLineWeight
  positivity

/-- Second-derivative constant for a product of scalar product-line factors. -/
def productLineSecondConstant (D₁ D₂ : ℝ) : ℝ :=
  D₂ + D₁ ^ (2 : ℕ)

/-- Third-derivative constant for a product of scalar product-line factors. -/
def productLineThirdConstant (D₁ D₂ D₃ : ℝ) : ℝ :=
  D₃ + 3 * D₁ * D₂ + D₁ ^ (3 : ℕ)

theorem productLineSecondConstant_nonneg {D₁ D₂ : ℝ} (hD₂ : 0 ≤ D₂) :
    0 ≤ productLineSecondConstant D₁ D₂ := by
  unfold productLineSecondConstant
  positivity

theorem productLineThirdConstant_nonneg {D₁ D₂ D₃ : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD₃ : 0 ≤ D₃) :
    0 ≤ productLineThirdConstant D₁ D₂ D₃ := by
  unfold productLineThirdConstant
  positivity

theorem productLineSecond_insert_bound {D₁ D₂ a S : ℝ}
    (hD₂ : 0 ≤ D₂) (ha : 0 ≤ a) (hS : 0 ≤ S) :
    D₂ * a ^ (2 : ℕ) + 2 * (D₁ * a) * (D₁ * S) +
        productLineSecondConstant D₁ D₂ * S ^ (2 : ℕ)
      ≤ productLineSecondConstant D₁ D₂ * (a + S) ^ (2 : ℕ) := by
  unfold productLineSecondConstant
  have hD1a_sq : 0 ≤ (D₁ * a) ^ (2 : ℕ) := sq_nonneg (D₁ * a)
  have hD2aS : 0 ≤ D₂ * (a * S) := mul_nonneg hD₂ (mul_nonneg ha hS)
  nlinarith

theorem productLineThird_insert_bound {D₁ D₂ D₃ a S : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD₃ : 0 ≤ D₃)
    (ha : 0 ≤ a) (hS : 0 ≤ S) :
    D₃ * a ^ (3 : ℕ) +
        3 * (D₂ * a ^ (2 : ℕ)) * (D₁ * S) +
        3 * (D₁ * a) * (productLineSecondConstant D₁ D₂ * S ^ (2 : ℕ)) +
        productLineThirdConstant D₁ D₂ D₃ * S ^ (3 : ℕ)
      ≤ productLineThirdConstant D₁ D₂ D₃ * (a + S) ^ (3 : ℕ) := by
  unfold productLineSecondConstant productLineThirdConstant
  have ha3 : 0 ≤ a ^ (3 : ℕ) := pow_nonneg ha 3
  have hS3 : 0 ≤ S ^ (3 : ℕ) := pow_nonneg hS 3
  have ha2S : 0 ≤ a ^ (2 : ℕ) * S :=
    mul_nonneg (sq_nonneg a) hS
  have haS2 : 0 ≤ a * S ^ (2 : ℕ) :=
    mul_nonneg ha (sq_nonneg S)
  have hD1D2 : 0 ≤ D₁ * D₂ := mul_nonneg hD₁ hD₂
  have hD1sq : 0 ≤ D₁ ^ (2 : ℕ) := sq_nonneg D₁
  have hD1cube : 0 ≤ D₁ ^ (3 : ℕ) := pow_nonneg hD₁ 3
  nlinarith

theorem orderedTripleAbs_nonneg {k : ℕ} (inc : Fin k → ℝ) :
    0 ≤ orderedTripleAbs inc := by
  unfold orderedTripleAbs
  positivity

theorem abs_triple_le_orderedTripleAbs {k : ℕ}
    (inc : Fin k → ℝ) (a b c : Fin k) :
    |inc a * inc b * inc c| ≤ orderedTripleAbs inc := by
  unfold orderedTripleAbs
  have hc_nonneg :
      ∀ z ∈ (Finset.univ : Finset (Fin k)), 0 ≤ |inc a * inc b * inc z| := by
    intro z _hz
    exact abs_nonneg _
  have hc :
      |inc a * inc b * inc c|
        ≤ ∑ z : Fin k, |inc a * inc b * inc z| := by
    simpa using Finset.single_le_sum hc_nonneg (Finset.mem_univ c)
  have hb_nonneg :
      ∀ y ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ ∑ z : Fin k, |inc a * inc y * inc z| := by
    intro y _hy
    exact Finset.sum_nonneg fun z _hz => abs_nonneg _
  have hb :
      (∑ z : Fin k, |inc a * inc b * inc z|)
        ≤ ∑ y : Fin k, ∑ z : Fin k, |inc a * inc y * inc z| := by
    simpa using Finset.single_le_sum hb_nonneg (Finset.mem_univ b)
  have ha_nonneg :
      ∀ x ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ ∑ y : Fin k, ∑ z : Fin k, |inc x * inc y * inc z| := by
    intro x _hx
    exact Finset.sum_nonneg fun y _hy =>
      Finset.sum_nonneg fun z _hz => abs_nonneg _
  have ha :
      (∑ y : Fin k, ∑ z : Fin k, |inc a * inc y * inc z|)
        ≤ ∑ x : Fin k, ∑ y : Fin k, ∑ z : Fin k,
            |inc x * inc y * inc z| := by
    simpa using Finset.single_le_sum ha_nonneg (Finset.mem_univ a)
  exact hc.trans (hb.trans ha)

theorem abs_cube_le_orderedTripleAbs {k : ℕ}
    (inc : Fin k → ℝ) (a : Fin k) :
    |inc a| ^ (3 : ℕ) ≤ orderedTripleAbs inc := by
  have h := abs_triple_le_orderedTripleAbs inc a a a
  have hcube : |inc a| ^ (3 : ℕ) = |inc a * inc a * inc a| := by
    rw [abs_mul, abs_mul]
    ring
  simpa [hcube] using h

theorem orderedTripleAbs_eq_productLineWeight_univ_pow_three {k : ℕ}
    (inc : Fin k → ℝ) :
  orderedTripleAbs inc = productLineWeight inc Finset.univ ^ (3 : ℕ) := by
  unfold orderedTripleAbs productLineWeight
  symm
  calc
    (∑ j : Fin k, |inc j|) ^ (3 : ℕ)
        =
      (∑ a : Fin k, |inc a|) * (∑ b : Fin k, |inc b|) *
        (∑ c : Fin k, |inc c|) := by
        ring
    _ =
      (∑ a : Fin k, ∑ b : Fin k, |inc a| * |inc b|) *
        (∑ c : Fin k, |inc c|) := by
        rw [Fintype.sum_mul_sum]
    _ =
      ∑ a : Fin k, (∑ b : Fin k, |inc a| * |inc b|) *
        (∑ c : Fin k, |inc c|) := by
        rw [Finset.sum_mul]
    _ =
      ∑ a : Fin k, ∑ b : Fin k,
        (|inc a| * |inc b|) * (∑ c : Fin k, |inc c|) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.sum_mul]
    _ =
      ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        (|inc a| * |inc b|) * |inc c| := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [Finset.mul_sum]
    _ =
      ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
        |inc a * inc b * inc c| := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        refine Finset.sum_congr rfl ?_
        intro c _hc
        rw [abs_mul, abs_mul]

/--
Uniform scalar derivative bounds for the product-line third-derivative estimate: `ψ` is `C^3`,
`|ψ| ≤ 1`, and `|ψ'| ≤ D₁`, `|ψ''| ≤ D₂`, `|ψ'''| ≤ D₃` everywhere, with `D₁, D₂, D₃ ≥ 0`. The
zeroth bound is normalized to `1`, as for the clamp smoother used for `truncProd`.
-/
structure ScalarProductC3Bounds (ψ : ℝ → ℝ) (D₁ D₂ D₃ : ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ψ
  value_le_one : ∀ x : ℝ, |ψ x| ≤ 1
  deriv_le : ∀ x : ℝ, |deriv ψ x| ≤ D₁
  deriv2_le : ∀ x : ℝ, |iteratedDeriv 2 ψ x| ≤ D₂
  deriv3_le : ∀ x : ℝ, |iteratedDeriv 3 ψ x| ≤ D₃
  deriv_nonneg : 0 ≤ D₁
  deriv2_nonneg : 0 ≤ D₂
  deriv3_nonneg : 0 ≤ D₃

/-- Zeroth scalar factor along a product line. -/
def scalarProductLine0 {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) (j : Fin k) (t : ℝ) : ℝ :=
  ψ (base j + t * inc j)

/-- First scalar derivative factor along a product line. -/
def scalarProductLine1 {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) (j : Fin k) (t : ℝ) : ℝ :=
  deriv ψ (base j + t * inc j) * inc j

/-- Second scalar derivative factor along a product line. -/
def scalarProductLine2 {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) (j : Fin k) (t : ℝ) : ℝ :=
  iteratedDeriv 2 ψ (base j + t * inc j) * inc j ^ (2 : ℕ)

/-- Third scalar derivative factor along a product line. -/
def scalarProductLine3 {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) (j : Fin k) (t : ℝ) : ℝ :=
  iteratedDeriv 3 ψ (base j + t * inc j) * inc j ^ (3 : ℕ)

/-- Product of scalar product-line factors over a chosen finite set. -/
def productTaylorLineOn {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) (s : Finset (Fin k)) (t : ℝ) : ℝ :=
  ∏ j ∈ s, scalarProductLine0 ψ base inc j t

/-- Scalar affine-chain identity for iterated derivatives up to order three. -/
theorem iteratedDeriv_scalarAffineLine_at
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (n : ℕ) (hn : n ≤ 3) (x u t : ℝ) :
    iteratedDeriv n (fun s : ℝ => ψ (x + u * s)) t =
      u ^ n * iteratedDeriv n ψ (x + u * t) := by
  have hshift : ContDiff ℝ n (fun y : ℝ => ψ (x + y)) := by
    have hbase : ContDiff ℝ 3 (fun y : ℝ => ψ (x + y)) :=
      hψ.comp (contDiff_const.add contDiff_id)
    have hn' : ((n : ℕ∞) : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞) := by
      exact WithTop.coe_le_coe.2 (WithTop.coe_le_coe.2 hn)
    exact hbase.of_le hn'
  have hcomp :
      iteratedDeriv n (fun s : ℝ => ψ (x + u * s)) =
        fun s : ℝ =>
          u ^ n * iteratedDeriv n (fun y : ℝ => ψ (x + y)) (u * s) := by
    simpa [Function.comp_def] using
      (iteratedDeriv_comp_const_mul
        (n := n) (f := fun y : ℝ => ψ (x + y)) (h := hshift) u)
  have hshift_deriv :
      iteratedDeriv n (fun y : ℝ => ψ (x + y)) =
        fun y : ℝ => iteratedDeriv n ψ (x + y) := by
    simpa [add_assoc] using
      (iteratedDeriv_comp_const_add (n := n) (f := ψ) x)
  calc
    iteratedDeriv n (fun s : ℝ => ψ (x + u * s)) t
        = u ^ n *
            iteratedDeriv n (fun y : ℝ => ψ (x + y)) (u * t) := by
        rw [hcomp]
    _ = u ^ n * iteratedDeriv n ψ (x + u * t) := by
        rw [hshift_deriv]

/-- Order-one Leibniz bound for real iterated derivatives. -/
theorem abs_iteratedDeriv_one_mul_le
    {f g : ℝ → ℝ} {t A₀ A₁ B₀ B₁ : ℝ}
    (hf : ContDiffAt ℝ 1 f t) (hg : ContDiffAt ℝ 1 g t)
    (hf0 : |iteratedDeriv 0 f t| ≤ A₀)
    (hf1 : |iteratedDeriv 1 f t| ≤ A₁)
    (hg0 : |iteratedDeriv 0 g t| ≤ B₀)
    (hg1 : |iteratedDeriv 1 g t| ≤ B₁)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) :
    |iteratedDeriv 1 (fun u : ℝ => f u * g u) t|
      ≤ A₁ * B₀ + A₀ * B₁ := by
  have hmul :
      iteratedDeriv 1 (fun u : ℝ => f u * g u) t =
        ∑ i ∈ Finset.range (1 + 1),
          (1 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (1 - i) g t := by
    rw [show (fun u : ℝ => f u * g u) = f * g by rfl]
    exact iteratedDeriv_mul (n := 1) (f := f) (g := g) (x := t) hf hg
  rw [hmul]
  have habs_sum :
      |∑ i ∈ Finset.range (1 + 1),
          (1 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (1 - i) g t|
        ≤
        ∑ i ∈ Finset.range (1 + 1),
          |(1 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (1 - i) g t| := by
    exact Finset.abs_sum_le_sum_abs _ _
  refine habs_sum.trans ?_
  have hsum_exp :
      (∑ i ∈ Finset.range (1 + 1),
          |(1 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (1 - i) g t|)
        =
      |(1 : ℕ).choose 0 * iteratedDeriv 0 f t * iteratedDeriv 1 g t| +
        |(1 : ℕ).choose 1 * iteratedDeriv 1 f t * iteratedDeriv 0 g t| := by
    simp [Finset.sum_range_succ]
  rw [hsum_exp]
  have h0 :
      |(1 : ℕ).choose 0 * iteratedDeriv 0 f t * iteratedDeriv 1 g t|
        ≤ A₀ * B₁ := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, abs_mul]
    calc
      |iteratedDeriv 0 f t| * |iteratedDeriv 1 g t|
          ≤ A₀ * |iteratedDeriv 1 g t| := by
          exact mul_le_mul_of_nonneg_right hf0 (abs_nonneg _)
      _ ≤ A₀ * B₁ := by
          exact mul_le_mul_of_nonneg_left hg1 hA₀
  have h1 :
      |(1 : ℕ).choose 1 * iteratedDeriv 1 f t * iteratedDeriv 0 g t|
        ≤ A₁ * B₀ := by
    simp only [Nat.choose_self, Nat.cast_one, one_mul, abs_mul]
    calc
      |iteratedDeriv 1 f t| * |iteratedDeriv 0 g t|
          ≤ A₁ * |iteratedDeriv 0 g t| := by
          exact mul_le_mul_of_nonneg_right hf1 (abs_nonneg _)
      _ ≤ A₁ * B₀ := by
          exact mul_le_mul_of_nonneg_left hg0 hA₁
  nlinarith

/-- Order-two Leibniz bound for real iterated derivatives. -/
theorem abs_iteratedDeriv_two_mul_le
    {f g : ℝ → ℝ} {t A₀ A₁ A₂ B₀ B₁ B₂ : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t)
    (hf0 : |iteratedDeriv 0 f t| ≤ A₀)
    (hf1 : |iteratedDeriv 1 f t| ≤ A₁)
    (hf2 : |iteratedDeriv 2 f t| ≤ A₂)
    (hg0 : |iteratedDeriv 0 g t| ≤ B₀)
    (hg1 : |iteratedDeriv 1 g t| ≤ B₁)
    (hg2 : |iteratedDeriv 2 g t| ≤ B₂)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) :
    |iteratedDeriv 2 (fun u : ℝ => f u * g u) t|
      ≤ A₂ * B₀ + 2 * A₁ * B₁ + A₀ * B₂ := by
  have hmul :
      iteratedDeriv 2 (fun u : ℝ => f u * g u) t =
        ∑ i ∈ Finset.range (2 + 1),
          (2 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (2 - i) g t := by
    rw [show (fun u : ℝ => f u * g u) = f * g by rfl]
    exact iteratedDeriv_mul (n := 2) (f := f) (g := g) (x := t) hf hg
  rw [hmul]
  have habs_sum :
      |∑ i ∈ Finset.range (2 + 1),
          (2 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (2 - i) g t|
        ≤
        ∑ i ∈ Finset.range (2 + 1),
          |(2 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (2 - i) g t| := by
    exact Finset.abs_sum_le_sum_abs _ _
  refine habs_sum.trans ?_
  have hsum_exp :
      (∑ i ∈ Finset.range (2 + 1),
          |(2 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (2 - i) g t|)
        =
      |(2 : ℕ).choose 0 * iteratedDeriv 0 f t * iteratedDeriv 2 g t| +
        |(2 : ℕ).choose 1 * iteratedDeriv 1 f t * iteratedDeriv 1 g t| +
          |(2 : ℕ).choose 2 * iteratedDeriv 2 f t * iteratedDeriv 0 g t| := by
    simp [Finset.sum_range_succ]
  rw [hsum_exp]
  have h0 :
      |(2 : ℕ).choose 0 * iteratedDeriv 0 f t * iteratedDeriv 2 g t|
        ≤ A₀ * B₂ := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, abs_mul]
    calc
      |iteratedDeriv 0 f t| * |iteratedDeriv 2 g t|
          ≤ A₀ * |iteratedDeriv 2 g t| := by
          exact mul_le_mul_of_nonneg_right hf0 (abs_nonneg _)
      _ ≤ A₀ * B₂ := by
          exact mul_le_mul_of_nonneg_left hg2 hA₀
  have h1 :
      |(2 : ℕ).choose 1 * iteratedDeriv 1 f t * iteratedDeriv 1 g t|
        ≤ 2 * A₁ * B₁ := by
    have hlhs :
        |((2 : ℕ).choose 1 : ℝ) * iteratedDeriv 1 f t * iteratedDeriv 1 g t|
          = 2 * |iteratedDeriv 1 f t| * |iteratedDeriv 1 g t| := by
      simp [abs_mul, mul_assoc]
    rw [hlhs]
    calc
      2 * |iteratedDeriv 1 f t| * |iteratedDeriv 1 g t|
          ≤ 2 * A₁ * |iteratedDeriv 1 g t| := by
          gcongr
      _ ≤ 2 * A₁ * B₁ := by
          gcongr
  have h2 :
      |(2 : ℕ).choose 2 * iteratedDeriv 2 f t * iteratedDeriv 0 g t|
        ≤ A₂ * B₀ := by
    simp only [Nat.choose_self, Nat.cast_one, one_mul, abs_mul]
    calc
      |iteratedDeriv 2 f t| * |iteratedDeriv 0 g t|
          ≤ A₂ * |iteratedDeriv 0 g t| := by
          exact mul_le_mul_of_nonneg_right hf2 (abs_nonneg _)
      _ ≤ A₂ * B₀ := by
          exact mul_le_mul_of_nonneg_left hg0 hA₂
  nlinarith

/-- Order-three Leibniz bound for real iterated derivatives. -/
theorem abs_iteratedDeriv_three_mul_le
    {f g : ℝ → ℝ} {t A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : ℝ}
    (hf : ContDiffAt ℝ 3 f t) (hg : ContDiffAt ℝ 3 g t)
    (hf0 : |iteratedDeriv 0 f t| ≤ A₀)
    (hf1 : |iteratedDeriv 1 f t| ≤ A₁)
    (hf2 : |iteratedDeriv 2 f t| ≤ A₂)
    (hf3 : |iteratedDeriv 3 f t| ≤ A₃)
    (hg0 : |iteratedDeriv 0 g t| ≤ B₀)
    (hg1 : |iteratedDeriv 1 g t| ≤ B₁)
    (hg2 : |iteratedDeriv 2 g t| ≤ B₂)
    (hg3 : |iteratedDeriv 3 g t| ≤ B₃)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hA₃ : 0 ≤ A₃) :
    |iteratedDeriv 3 (fun u : ℝ => f u * g u) t|
      ≤ A₃ * B₀ + 3 * A₂ * B₁ + 3 * A₁ * B₂ + A₀ * B₃ := by
  have hmul :
      iteratedDeriv 3 (fun u : ℝ => f u * g u) t =
        ∑ i ∈ Finset.range (3 + 1),
          (3 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (3 - i) g t := by
    rw [show (fun u : ℝ => f u * g u) = f * g by rfl]
    exact iteratedDeriv_mul (n := 3) (f := f) (g := g) (x := t) hf hg
  rw [hmul]
  have habs_sum :
      |∑ i ∈ Finset.range (3 + 1),
          (3 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (3 - i) g t|
        ≤
        ∑ i ∈ Finset.range (3 + 1),
          |(3 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (3 - i) g t| := by
    exact Finset.abs_sum_le_sum_abs _ _
  refine habs_sum.trans ?_
  have hsum_exp :
      (∑ i ∈ Finset.range (3 + 1),
          |(3 : ℕ).choose i * iteratedDeriv i f t *
            iteratedDeriv (3 - i) g t|)
        =
      |(3 : ℕ).choose 0 * iteratedDeriv 0 f t * iteratedDeriv 3 g t| +
        |(3 : ℕ).choose 1 * iteratedDeriv 1 f t * iteratedDeriv 2 g t| +
          |(3 : ℕ).choose 2 * iteratedDeriv 2 f t * iteratedDeriv 1 g t| +
            |(3 : ℕ).choose 3 * iteratedDeriv 3 f t * iteratedDeriv 0 g t| := by
    simp [Finset.sum_range_succ, add_assoc, add_comm]
  rw [hsum_exp]
  have h0 :
      |(3 : ℕ).choose 0 * iteratedDeriv 0 f t * iteratedDeriv 3 g t|
        ≤ A₀ * B₃ := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, abs_mul]
    calc
      |iteratedDeriv 0 f t| * |iteratedDeriv 3 g t|
          ≤ A₀ * |iteratedDeriv 3 g t| := by
          exact mul_le_mul_of_nonneg_right hf0 (abs_nonneg _)
      _ ≤ A₀ * B₃ := by
          exact mul_le_mul_of_nonneg_left hg3 hA₀
  have h1 :
      |(3 : ℕ).choose 1 * iteratedDeriv 1 f t * iteratedDeriv 2 g t|
        ≤ 3 * A₁ * B₂ := by
    have hlhs :
        |((3 : ℕ).choose 1 : ℝ) * iteratedDeriv 1 f t * iteratedDeriv 2 g t|
          = 3 * |iteratedDeriv 1 f t| * |iteratedDeriv 2 g t| := by
      simp [abs_mul, mul_assoc]
    rw [hlhs]
    calc
      3 * |iteratedDeriv 1 f t| * |iteratedDeriv 2 g t|
          ≤ 3 * A₁ * |iteratedDeriv 2 g t| := by
          gcongr
      _ ≤ 3 * A₁ * B₂ := by
          gcongr
  have h2 :
      |(3 : ℕ).choose 2 * iteratedDeriv 2 f t * iteratedDeriv 1 g t|
        ≤ 3 * A₂ * B₁ := by
    have hlhs :
        |((3 : ℕ).choose 2 : ℝ) * iteratedDeriv 2 f t * iteratedDeriv 1 g t|
          = 3 * |iteratedDeriv 2 f t| * |iteratedDeriv 1 g t| := by
      simp [abs_mul, mul_assoc]
    rw [hlhs]
    calc
      3 * |iteratedDeriv 2 f t| * |iteratedDeriv 1 g t|
          ≤ 3 * A₂ * |iteratedDeriv 1 g t| := by
          gcongr
      _ ≤ 3 * A₂ * B₁ := by
          gcongr
  have h3 :
      |(3 : ℕ).choose 3 * iteratedDeriv 3 f t * iteratedDeriv 0 g t|
        ≤ A₃ * B₀ := by
    simp only [Nat.choose_self, Nat.cast_one, one_mul, abs_mul]
    calc
      |iteratedDeriv 3 f t| * |iteratedDeriv 0 g t|
          ≤ A₃ * |iteratedDeriv 0 g t| := by
          exact mul_le_mul_of_nonneg_right hf3 (abs_nonneg _)
      _ ≤ A₃ * B₀ := by
          exact mul_le_mul_of_nonneg_left hg0 hA₃
  nlinarith

namespace ScalarProductC3Bounds

variable {k : ℕ} {ψ : ℝ → ℝ} {D₁ D₂ D₃ : ℝ}
variable (base inc : Fin k → ℝ) (t : ℝ)

theorem abs_line0_le_one
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (j : Fin k) :
    |scalarProductLine0 ψ base inc j t| ≤ 1 := by
  exact ScalarProductC3Bounds.value_le_one H _

theorem abs_line1_le
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (j : Fin k) :
    |scalarProductLine1 ψ base inc j t| ≤ D₁ * |inc j| := by
  unfold scalarProductLine1
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (ScalarProductC3Bounds.deriv_le H _) (abs_nonneg _)

theorem abs_line2_le
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (j : Fin k) :
    |scalarProductLine2 ψ base inc j t| ≤ D₂ * |inc j| ^ (2 : ℕ) := by
  unfold scalarProductLine2
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right
    (ScalarProductC3Bounds.deriv2_le H _) (by positivity)

theorem abs_line3_le
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (j : Fin k) :
    |scalarProductLine3 ψ base inc j t| ≤ D₃ * |inc j| ^ (3 : ℕ) := by
  unfold scalarProductLine3
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right
    (ScalarProductC3Bounds.deriv3_le H _) (by positivity)

theorem abs_prod_line0_le_one
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (s : Finset (Fin k)) :
    |∏ j ∈ s, scalarProductLine0 ψ base inc j t| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀
    (fun j _hj => abs_nonneg _)
    (fun j _hj => abs_line0_le_one base inc t H j)

theorem abs_productTaylorLineOn_le_one
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (s : Finset (Fin k)) :
    |productTaylorLineOn ψ base inc s t| ≤ 1 := by
  simpa [productTaylorLineOn] using abs_prod_line0_le_one base inc t H s

theorem contDiff_productTaylorLineOn
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (s : Finset (Fin k)) :
    ContDiff ℝ 3 (productTaylorLineOn ψ base inc s) := by
  have hfactor : ∀ j ∈ s,
      ContDiff ℝ 3 (fun t : ℝ => scalarProductLine0 ψ base inc j t) := by
    intro j _hj
    unfold scalarProductLine0
    exact H.contDiff.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  rw [show productTaylorLineOn ψ base inc s =
      (fun y : ℝ => ∏ i ∈ s, scalarProductLine0 ψ base inc i y) by rfl]
  exact contDiff_prod (t := s) hfactor

theorem abs_iteratedDeriv_one_scalarProductLine0_le
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (j : Fin k) :
    |iteratedDeriv 1 (fun u : ℝ => scalarProductLine0 ψ base inc j u) t|
      ≤ D₁ * |inc j| := by
  have h :=
    iteratedDeriv_scalarAffineLine_at
      H.contDiff 1 (by decide) (base j) (inc j) t
  change |iteratedDeriv 1 (fun u : ℝ => ψ (base j + u * inc j)) t|
      ≤ D₁ * |inc j|
  rw [show (fun u : ℝ => ψ (base j + u * inc j)) =
      (fun u : ℝ => ψ (base j + inc j * u)) by
        funext u
        ring_nf]
  rw [h]
  simp only [iteratedDeriv_one, pow_one, abs_mul]
  have hder := H.deriv_le (base j + inc j * t)
  calc
    |inc j| * |deriv ψ (base j + inc j * t)|
        ≤ |inc j| * D₁ := by
        exact mul_le_mul_of_nonneg_left hder (abs_nonneg _)
    _ = D₁ * |inc j| := by ring

theorem abs_iteratedDeriv_two_scalarProductLine0_le
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (j : Fin k) :
    |iteratedDeriv 2 (fun u : ℝ => scalarProductLine0 ψ base inc j u) t|
      ≤ D₂ * |inc j| ^ (2 : ℕ) := by
  have h :=
    iteratedDeriv_scalarAffineLine_at
      H.contDiff 2 (by decide) (base j) (inc j) t
  change |iteratedDeriv 2 (fun u : ℝ => ψ (base j + u * inc j)) t|
      ≤ D₂ * |inc j| ^ (2 : ℕ)
  rw [show (fun u : ℝ => ψ (base j + u * inc j)) =
      (fun u : ℝ => ψ (base j + inc j * u)) by
        funext u
        ring_nf]
  rw [h]
  rw [abs_mul, abs_pow]
  calc
    |inc j| ^ (2 : ℕ) * |iteratedDeriv 2 ψ (base j + inc j * t)|
        ≤ |inc j| ^ (2 : ℕ) * D₂ := by
        exact mul_le_mul_of_nonneg_left
          (H.deriv2_le (base j + inc j * t)) (by positivity)
    _ = D₂ * |inc j| ^ (2 : ℕ) := by ring

theorem abs_iteratedDeriv_three_scalarProductLine0_le
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (j : Fin k) :
    |iteratedDeriv 3 (fun u : ℝ => scalarProductLine0 ψ base inc j u) t|
      ≤ D₃ * |inc j| ^ (3 : ℕ) := by
  have h :=
    iteratedDeriv_scalarAffineLine_at
      H.contDiff 3 (by decide) (base j) (inc j) t
  change |iteratedDeriv 3 (fun u : ℝ => ψ (base j + u * inc j)) t|
      ≤ D₃ * |inc j| ^ (3 : ℕ)
  rw [show (fun u : ℝ => ψ (base j + u * inc j)) =
      (fun u : ℝ => ψ (base j + inc j * u)) by
        funext u
        ring_nf]
  rw [h]
  rw [abs_mul, abs_pow]
  calc
    |inc j| ^ (3 : ℕ) * |iteratedDeriv 3 ψ (base j + inc j * t)|
        ≤ |inc j| ^ (3 : ℕ) * D₃ := by
        exact mul_le_mul_of_nonneg_left
          (H.deriv3_le (base j + inc j * t)) (by positivity)
    _ = D₃ * |inc j| ^ (3 : ℕ) := by ring

theorem abs_iteratedDeriv_one_productTaylorLineOn_le
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (s : Finset (Fin k)) :
    |iteratedDeriv 1 (productTaylorLineOn ψ base inc s) t|
      ≤ D₁ * productLineWeight inc s := by
  classical
  refine Finset.induction_on s ?empty ?insert
  · rw [show productTaylorLineOn ψ base inc ∅ = fun _ : ℝ => 1 by
        funext u
        simp [productTaylorLineOn]]
    rw [show iteratedDeriv 1 (fun _ : ℝ => (1 : ℝ)) t = 0 by
        rw [iteratedDeriv_const]
        norm_num]
    simp [productLineWeight]
  · intro a s ha ih
    have hinsert_fun :
        productTaylorLineOn ψ base inc (insert a s) =
          fun u : ℝ =>
            scalarProductLine0 ψ base inc a u *
              productTaylorLineOn ψ base inc s u := by
      funext u
      simp [productTaylorLineOn, ha]
    rw [hinsert_fun]
    have hf : ContDiffAt ℝ 1
        (fun u : ℝ => scalarProductLine0 ψ base inc a u) t := by
      have hf3 : ContDiff ℝ 3
          (fun u : ℝ => scalarProductLine0 ψ base inc a u) := by
        unfold scalarProductLine0
        exact H.contDiff.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
      exact (hf3.of_le
        (Boolean.Lindeberg.withTopNatInf_le_of_nat_le (a := 1) (b := 3) (by omega))).contDiffAt
    have hg : ContDiffAt ℝ 1 (productTaylorLineOn ψ base inc s) t := by
      exact ((contDiff_productTaylorLineOn (base := base) (inc := inc) H s).of_le
        (Boolean.Lindeberg.withTopNatInf_le_of_nat_le (a := 1) (b := 3) (by omega))).contDiffAt
    have hf0 :
        |iteratedDeriv 0 (fun u : ℝ => scalarProductLine0 ψ base inc a u) t| ≤
          1 := by
      simpa [iteratedDeriv_zero] using abs_line0_le_one base inc t H a
    have hf1 :
        |iteratedDeriv 1 (fun u : ℝ => scalarProductLine0 ψ base inc a u) t| ≤
          D₁ * |inc a| :=
      abs_iteratedDeriv_one_scalarProductLine0_le base inc t H a
    have hg0 :
        |iteratedDeriv 0 (productTaylorLineOn ψ base inc s) t| ≤ 1 := by
      simpa [iteratedDeriv_zero] using abs_productTaylorLineOn_le_one base inc t H s
    have hg1 :
        |iteratedDeriv 1 (productTaylorLineOn ψ base inc s) t| ≤
          D₁ * productLineWeight inc s :=
      ih
    have hprod := abs_iteratedDeriv_one_mul_le
      (f := fun u : ℝ => scalarProductLine0 ψ base inc a u)
      (g := productTaylorLineOn ψ base inc s)
      (t := t) (A₀ := 1) (A₁ := D₁ * |inc a|)
      (B₀ := 1) (B₁ := D₁ * productLineWeight inc s)
      hf hg hf0 hf1 hg0 hg1 (by norm_num)
      (mul_nonneg H.deriv_nonneg (abs_nonneg _))
    calc
      |iteratedDeriv 1
          (fun u : ℝ =>
            scalarProductLine0 ψ base inc a u *
              productTaylorLineOn ψ base inc s u) t|
          ≤ (D₁ * |inc a|) * 1 +
              1 * (D₁ * productLineWeight inc s) := hprod
      _ = D₁ * productLineWeight inc (insert a s) := by
          simp [productLineWeight, ha]
          ring

theorem abs_iteratedDeriv_two_productTaylorLineOn_le
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (s : Finset (Fin k)) :
    |iteratedDeriv 2 (productTaylorLineOn ψ base inc s) t|
      ≤ productLineSecondConstant D₁ D₂ *
        productLineWeight inc s ^ (2 : ℕ) := by
  classical
  refine Finset.induction_on s ?empty ?insert
  · rw [show productTaylorLineOn ψ base inc ∅ = fun _ : ℝ => 1 by
        funext u
        simp [productTaylorLineOn]]
    rw [show iteratedDeriv 2 (fun _ : ℝ => (1 : ℝ)) t = 0 by
        rw [iteratedDeriv_const]
        norm_num]
    simp [productLineWeight]
  · intro a s ha ih
    have hinsert_fun :
        productTaylorLineOn ψ base inc (insert a s) =
          fun u : ℝ =>
            scalarProductLine0 ψ base inc a u *
              productTaylorLineOn ψ base inc s u := by
      funext u
      simp [productTaylorLineOn, ha]
    rw [hinsert_fun]
    have hf : ContDiffAt ℝ 2
        (fun u : ℝ => scalarProductLine0 ψ base inc a u) t := by
      have hf3 : ContDiff ℝ 3
          (fun u : ℝ => scalarProductLine0 ψ base inc a u) := by
        unfold scalarProductLine0
        exact H.contDiff.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
      exact (hf3.of_le
        (Boolean.Lindeberg.withTopNatInf_le_of_nat_le (a := 2) (b := 3) (by omega))).contDiffAt
    have hg : ContDiffAt ℝ 2 (productTaylorLineOn ψ base inc s) t := by
      exact ((contDiff_productTaylorLineOn (base := base) (inc := inc) H s).of_le
        (Boolean.Lindeberg.withTopNatInf_le_of_nat_le (a := 2) (b := 3) (by omega))).contDiffAt
    have hf0 :
        |iteratedDeriv 0 (fun u : ℝ => scalarProductLine0 ψ base inc a u) t| ≤
          1 := by
      simpa [iteratedDeriv_zero] using abs_line0_le_one base inc t H a
    have hf1 :
        |iteratedDeriv 1 (fun u : ℝ => scalarProductLine0 ψ base inc a u) t| ≤
          D₁ * |inc a| :=
      abs_iteratedDeriv_one_scalarProductLine0_le base inc t H a
    have hf2 :
        |iteratedDeriv 2 (fun u : ℝ => scalarProductLine0 ψ base inc a u) t| ≤
          D₂ * |inc a| ^ (2 : ℕ) :=
      abs_iteratedDeriv_two_scalarProductLine0_le base inc t H a
    have hg0 :
        |iteratedDeriv 0 (productTaylorLineOn ψ base inc s) t| ≤ 1 := by
      simpa [iteratedDeriv_zero] using abs_productTaylorLineOn_le_one base inc t H s
    have hg1 :
        |iteratedDeriv 1 (productTaylorLineOn ψ base inc s) t| ≤
          D₁ * productLineWeight inc s :=
      abs_iteratedDeriv_one_productTaylorLineOn_le base inc t H s
    have hg2 :
        |iteratedDeriv 2 (productTaylorLineOn ψ base inc s) t| ≤
          productLineSecondConstant D₁ D₂ *
            productLineWeight inc s ^ (2 : ℕ) :=
      ih
    have hprod := abs_iteratedDeriv_two_mul_le
      (f := fun u : ℝ => scalarProductLine0 ψ base inc a u)
      (g := productTaylorLineOn ψ base inc s)
      (t := t) (A₀ := 1) (A₁ := D₁ * |inc a|)
      (A₂ := D₂ * |inc a| ^ (2 : ℕ))
      (B₀ := 1) (B₁ := D₁ * productLineWeight inc s)
      (B₂ := productLineSecondConstant D₁ D₂ *
        productLineWeight inc s ^ (2 : ℕ))
      hf hg hf0 hf1 hf2 hg0 hg1 hg2 (by norm_num)
      (mul_nonneg H.deriv_nonneg (abs_nonneg _))
      (mul_nonneg H.deriv2_nonneg (by positivity))
    have hS : 0 ≤ productLineWeight inc s := productLineWeight_nonneg inc s
    calc
      |iteratedDeriv 2
          (fun u : ℝ =>
            scalarProductLine0 ψ base inc a u *
              productTaylorLineOn ψ base inc s u) t|
          ≤ (D₂ * |inc a| ^ (2 : ℕ)) * 1 +
              2 * (D₁ * |inc a|) * (D₁ * productLineWeight inc s) +
                1 * (productLineSecondConstant D₁ D₂ *
                  productLineWeight inc s ^ (2 : ℕ)) := hprod
      _ ≤ productLineSecondConstant D₁ D₂ *
            (|inc a| + productLineWeight inc s) ^ (2 : ℕ) := by
          simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm, add_left_comm] using
            productLineSecond_insert_bound
              H.deriv2_nonneg (abs_nonneg (inc a)) hS
      _ = productLineSecondConstant D₁ D₂ *
            productLineWeight inc (insert a s) ^ (2 : ℕ) := by
          simp [productLineWeight, ha]

theorem abs_iteratedDeriv_three_productTaylorLineOn_le
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (s : Finset (Fin k)) :
    |iteratedDeriv 3 (productTaylorLineOn ψ base inc s) t|
      ≤ productLineThirdConstant D₁ D₂ D₃ *
        productLineWeight inc s ^ (3 : ℕ) := by
  classical
  refine Finset.induction_on s ?empty ?insert
  · rw [show productTaylorLineOn ψ base inc ∅ = fun _ : ℝ => 1 by
        funext u
        simp [productTaylorLineOn]]
    rw [show iteratedDeriv 3 (fun _ : ℝ => (1 : ℝ)) t = 0 by
        rw [iteratedDeriv_const]
        norm_num]
    simp [productLineWeight]
  · intro a s ha ih
    have hinsert_fun :
        productTaylorLineOn ψ base inc (insert a s) =
          fun u : ℝ =>
            scalarProductLine0 ψ base inc a u *
              productTaylorLineOn ψ base inc s u := by
      funext u
      simp [productTaylorLineOn, ha]
    rw [hinsert_fun]
    have hf : ContDiffAt ℝ 3
        (fun u : ℝ => scalarProductLine0 ψ base inc a u) t := by
      have hf3 : ContDiff ℝ 3
          (fun u : ℝ => scalarProductLine0 ψ base inc a u) := by
        unfold scalarProductLine0
        exact H.contDiff.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
      exact hf3.contDiffAt
    have hg : ContDiffAt ℝ 3 (productTaylorLineOn ψ base inc s) t := by
      exact (contDiff_productTaylorLineOn (base := base) (inc := inc) H s).contDiffAt
    have hf0 :
        |iteratedDeriv 0 (fun u : ℝ => scalarProductLine0 ψ base inc a u) t| ≤
          1 := by
      simpa [iteratedDeriv_zero] using abs_line0_le_one base inc t H a
    have hf1 :
        |iteratedDeriv 1 (fun u : ℝ => scalarProductLine0 ψ base inc a u) t| ≤
          D₁ * |inc a| :=
      abs_iteratedDeriv_one_scalarProductLine0_le base inc t H a
    have hf2 :
        |iteratedDeriv 2 (fun u : ℝ => scalarProductLine0 ψ base inc a u) t| ≤
          D₂ * |inc a| ^ (2 : ℕ) :=
      abs_iteratedDeriv_two_scalarProductLine0_le base inc t H a
    have hf3 :
        |iteratedDeriv 3 (fun u : ℝ => scalarProductLine0 ψ base inc a u) t| ≤
          D₃ * |inc a| ^ (3 : ℕ) :=
      abs_iteratedDeriv_three_scalarProductLine0_le base inc t H a
    have hg0 :
        |iteratedDeriv 0 (productTaylorLineOn ψ base inc s) t| ≤ 1 := by
      simpa [iteratedDeriv_zero] using abs_productTaylorLineOn_le_one base inc t H s
    have hg1 :
        |iteratedDeriv 1 (productTaylorLineOn ψ base inc s) t| ≤
          D₁ * productLineWeight inc s :=
      abs_iteratedDeriv_one_productTaylorLineOn_le base inc t H s
    have hg2 :
        |iteratedDeriv 2 (productTaylorLineOn ψ base inc s) t| ≤
          productLineSecondConstant D₁ D₂ *
            productLineWeight inc s ^ (2 : ℕ) :=
      abs_iteratedDeriv_two_productTaylorLineOn_le base inc t H s
    have hg3 :
        |iteratedDeriv 3 (productTaylorLineOn ψ base inc s) t| ≤
          productLineThirdConstant D₁ D₂ D₃ *
            productLineWeight inc s ^ (3 : ℕ) :=
      ih
    have hprod := abs_iteratedDeriv_three_mul_le
      (f := fun u : ℝ => scalarProductLine0 ψ base inc a u)
      (g := productTaylorLineOn ψ base inc s)
      (t := t) (A₀ := 1) (A₁ := D₁ * |inc a|)
      (A₂ := D₂ * |inc a| ^ (2 : ℕ))
      (A₃ := D₃ * |inc a| ^ (3 : ℕ))
      (B₀ := 1) (B₁ := D₁ * productLineWeight inc s)
      (B₂ := productLineSecondConstant D₁ D₂ *
        productLineWeight inc s ^ (2 : ℕ))
      (B₃ := productLineThirdConstant D₁ D₂ D₃ *
        productLineWeight inc s ^ (3 : ℕ))
      hf hg hf0 hf1 hf2 hf3 hg0 hg1 hg2 hg3 (by norm_num)
      (mul_nonneg H.deriv_nonneg (abs_nonneg _))
      (mul_nonneg H.deriv2_nonneg (by positivity))
      (mul_nonneg H.deriv3_nonneg (by positivity))
    have hS : 0 ≤ productLineWeight inc s := productLineWeight_nonneg inc s
    calc
      |iteratedDeriv 3
          (fun u : ℝ =>
            scalarProductLine0 ψ base inc a u *
              productTaylorLineOn ψ base inc s u) t|
          ≤ (D₃ * |inc a| ^ (3 : ℕ)) * 1 +
              3 * (D₂ * |inc a| ^ (2 : ℕ)) *
                (D₁ * productLineWeight inc s) +
              3 * (D₁ * |inc a|) *
                (productLineSecondConstant D₁ D₂ *
                  productLineWeight inc s ^ (2 : ℕ)) +
              1 * (productLineThirdConstant D₁ D₂ D₃ *
                productLineWeight inc s ^ (3 : ℕ)) := hprod
      _ ≤ productLineThirdConstant D₁ D₂ D₃ *
            (|inc a| + productLineWeight inc s) ^ (3 : ℕ) := by
          simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_comm, add_left_comm] using
            productLineThird_insert_bound
              H.deriv_nonneg H.deriv2_nonneg H.deriv3_nonneg
              (abs_nonneg (inc a)) hS
      _ = productLineThirdConstant D₁ D₂ D₃ *
            productLineWeight inc (insert a s) ^ (3 : ℕ) := by
          simp [productLineWeight, ha]

end ScalarProductC3Bounds

/-- The one-dimensional line through a product-smoother base point. -/
def productTaylorLine {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) (t : ℝ) : ℝ :=
  productSmooth ψ (fun j : Fin k => base j + t * inc j)

theorem productTaylorLine_eq_productTaylorLineOn_univ {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) :
    productTaylorLine ψ base inc =
      productTaylorLineOn ψ base inc Finset.univ := by
  funext t
  simp [productTaylorLine, productTaylorLineOn, productSmooth, scalarProductLine0]

/--
Uniform third-derivative bound for the coordinatewise smooth product line. This is the
product-side calculus input for the `truncProd` case of Theorem 4.2 of Mossel, once the scalar
smoother satisfies `ScalarProductC3Bounds`.
-/
theorem abs_iteratedDeriv_three_productTaylorLine_le
    {k : ℕ} {ψ : ℝ → ℝ} {D₁ D₂ D₃ : ℝ}
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (base inc : Fin k → ℝ) (t : ℝ) :
    |iteratedDeriv 3 (productTaylorLine ψ base inc) t|
      ≤ productLineThirdConstant D₁ D₂ D₃ * orderedTripleAbs inc := by
  rw [productTaylorLine_eq_productTaylorLineOn_univ]
  rw [orderedTripleAbs_eq_productLineWeight_univ_pow_three]
  exact ScalarProductC3Bounds.abs_iteratedDeriv_three_productTaylorLineOn_le
    base inc t H Finset.univ

/-- Derivative witness for a scalar affine line through `ψ`. -/
theorem hasDerivAt_scalarAffineLine_at {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (x u t : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (x + s * u))
      (deriv ψ (x + t * u) * u) t := by
  have haff : HasDerivAt (fun s : ℝ => x + s * u) u t := by
    simpa [mul_comm] using (hasDerivAt_const_mul u (x := t)).const_add x
  have hψd : HasDerivAt ψ (deriv ψ (x + t * u)) (x + t * u) := by
    exact (hψ.differentiable_one.differentiableAt).hasDerivAt
  have hraw : HasDerivAt (ψ ∘ fun s : ℝ => x + s * u)
      (deriv ψ (x + t * u) * u) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hψd.comp t haff
  rw [show (ψ ∘ fun s : ℝ => x + s * u) =
      (fun s : ℝ => ψ (x + s * u)) by rfl] at hraw
  exact hraw

/-- Derivative of a scalar affine line through `ψ`. -/
theorem deriv_scalarAffineLine_at {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (x u t : ℝ) :
    deriv (fun s : ℝ => ψ (x + s * u)) t =
      deriv ψ (x + t * u) * u :=
  (hasDerivAt_scalarAffineLine_at hψ x u t).deriv

/-- Derivative witness for the derivative of a scalar affine line through `ψ`. -/
theorem hasDerivAt_deriv_scalarAffineLine_at {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (x u t : ℝ) :
    HasDerivAt (fun s : ℝ => deriv ψ (x + s * u))
      (iteratedDeriv 2 ψ (x + t * u) * u) t := by
  have haff : HasDerivAt (fun s : ℝ => x + s * u) u t := by
    simpa [mul_comm] using (hasDerivAt_const_mul u (x := t)).const_add x
  have hderivψ : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ (x + t * u)) (x + t * u) := by
    have hdiff : DifferentiableAt ℝ (deriv ψ) (x + t * u) := by
      have hd : Differentiable ℝ (iteratedDeriv 1 ψ) :=
        hψ.differentiable_iteratedDeriv' 1
      simpa [iteratedDeriv_one] using hd.differentiableAt
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdiff.hasDerivAt
  have hraw : HasDerivAt (deriv ψ ∘ fun s : ℝ => x + s * u)
      (iteratedDeriv 2 ψ (x + t * u) * u) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hderivψ.comp t haff
  rw [show (deriv ψ ∘ fun s : ℝ => x + s * u) =
      (fun s : ℝ => deriv ψ (x + s * u)) by rfl] at hraw
  exact hraw

/-- Derivative witness for `t ↦ ψ'(x + t u) u`. -/
theorem hasDerivAt_deriv_scalarAffineLine_mul_const_at {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (x u t : ℝ) :
    HasDerivAt (fun s : ℝ => deriv ψ (x + s * u) * u)
      (iteratedDeriv 2 ψ (x + t * u) * u ^ (2 : ℕ)) t := by
  have h := (hasDerivAt_deriv_scalarAffineLine_at hψ x u t).mul_const u
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using h

/-- First derivative of the product line. -/
theorem deriv_productTaylorLine_at {k : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (base inc : Fin k → ℝ) (t : ℝ) :
    deriv (productTaylorLine ψ base inc) t =
      ∑ j : Fin k,
        deriv ψ (base j + t * inc j) * inc j *
          ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
            ψ (base r + t * inc r) := by
  let f : Fin k → ℝ → ℝ :=
    fun j s => ψ (base j + s * inc j)
  have hd : ∀ j ∈ (Finset.univ : Finset (Fin k)), DifferentiableAt ℝ (f j) t := by
    intro j _hj
    have haff : HasDerivAt (fun s : ℝ => base j + s * inc j) (inc j) t := by
      simpa [mul_comm] using (hasDerivAt_const_mul (inc j) (x := t)).const_add (base j)
    exact hψ.differentiable_one.differentiableAt.comp t haff.differentiableAt
  have hprod :=
    deriv_fun_finsetProd (u := (Finset.univ : Finset (Fin k))) (f := f) hd
  unfold productTaylorLine productSmooth
  change deriv (fun s : ℝ => ∏ i : Fin k, f i s) t =
    ∑ j : Fin k,
      deriv ψ (base j + t * inc j) * inc j *
        ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
          ψ (base r + t * inc r)
  rw [hprod]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  rw [deriv_scalarAffineLine_at hψ]
  simp [f]
  ring

/-- First derivative of the product line at the Taylor base point. -/
theorem deriv_productTaylorLine_zero {k : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (base inc : Fin k → ℝ) :
    deriv (productTaylorLine ψ base inc) 0 =
      ∑ j : Fin k,
        deriv ψ (base j) * inc j *
          ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r) := by
  simpa using deriv_productTaylorLine_at hψ base inc 0

/-- The diagonal part of the product-line second derivative at the Taylor base point. -/
def productTaylorLineSecondDiagonalAtZero {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k,
    iteratedDeriv 2 ψ (base j) * inc j ^ (2 : ℕ) *
      ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r)

/-- The mixed part of the product-line second derivative at the Taylor base point. -/
def productTaylorLineSecondMixedAtZero {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k,
    ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
      deriv ψ (base j) * inc j * deriv ψ (base l) * inc l *
        ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
          ψ (base r)

/-- The expected second derivative of the product line at the Taylor base point. -/
def productTaylorLineSecondAtZero {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) : ℝ :=
  productTaylorLineSecondDiagonalAtZero ψ base inc +
    productTaylorLineSecondMixedAtZero ψ base inc

/-- One summand in the first derivative of the product line. -/
def productTaylorFirstDerivativeTerm {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) (j : Fin k) (t : ℝ) : ℝ :=
  (∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
    ψ (base r + t * inc r)) *
      (deriv ψ (base j + t * inc j) * inc j)

/-- The derivative at zero of one first-derivative summand. -/
def productTaylorLineSecondTermAtZero {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) (j : Fin k) : ℝ :=
  iteratedDeriv 2 ψ (base j) * inc j ^ (2 : ℕ) *
    ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r) +
  ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
    deriv ψ (base j) * inc j * deriv ψ (base l) * inc l *
      ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
        ψ (base r)

/-- The derivative of one first-derivative summand at an arbitrary line point. -/
def productTaylorLineSecondTerm {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) (j : Fin k) (t : ℝ) : ℝ :=
  productTaylorLineSecondTermAtZero ψ
    (fun r : Fin k => base r + t * inc r) inc j

/-- The second derivative formula at an arbitrary line point. -/
def productTaylorLineSecond {k : ℕ}
    (ψ : ℝ → ℝ) (base inc : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin k, productTaylorLineSecondTerm ψ base inc j t

theorem hasDerivAt_productTaylorFirstDerivativeTerm_zero
    {k : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (base inc : Fin k → ℝ) (j : Fin k) :
    HasDerivAt (productTaylorFirstDerivativeTerm ψ base inc j)
      (productTaylorLineSecondTermAtZero ψ base inc j) 0 := by
  let pLine : ℝ → ℝ := fun t =>
    ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
      ψ (base r + t * inc r)
  let dLine : ℝ → ℝ := fun t =>
    deriv ψ (base j + t * inc j) * inc j
  let pDer : ℝ :=
    ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
      (∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
        ψ (base r)) * (deriv ψ (base l) * inc l)
  let dDer : ℝ := iteratedDeriv 2 ψ (base j) * inc j ^ (2 : ℕ)
  have hpLine : HasDerivAt (𝕜 := ℝ) pLine pDer (0 : ℝ) := by
    have hf : ∀ l ∈ (Finset.univ.erase j : Finset (Fin k)),
        HasDerivAt (𝕜 := ℝ) (fun t : ℝ => ψ (base l + t * inc l))
          (deriv ψ (base l) * inc l) (0 : ℝ) := by
      intro l _hl
      simpa using hasDerivAt_scalarAffineLine_at
        (hψ.of_le (Boolean.Lindeberg.withTopNatInf_le_of_nat_le (a := 1) (b := 2) (by omega)))
        (base l) (inc l) 0
    have hprod :=
      HasDerivAt.fun_finsetProd
        (u := (Finset.univ.erase j : Finset (Fin k)))
        (f := fun l t => ψ (base l + t * inc l))
        (f' := fun l => deriv ψ (base l) * inc l) hf
    simpa [pLine, pDer] using hprod
  have hdLine : HasDerivAt (𝕜 := ℝ) dLine dDer (0 : ℝ) := by
    simpa [dLine, dDer] using
      hasDerivAt_deriv_scalarAffineLine_mul_const_at hψ (base j) (inc j) 0
  have hmul := hpLine.mul hdLine
  let p0 : ℝ := ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r)
  let d0 : ℝ := deriv ψ (base j) * inc j
  have hpLine0 : pLine 0 = p0 := by
    simp [pLine, p0]
  have hdLine0 : dLine 0 = d0 := by
    simp [dLine, d0]
  have hval : pDer * d0 + p0 * dDer =
      productTaylorLineSecondTermAtZero ψ base inc j := by
    calc
      pDer * d0 + p0 * dDer
          =
        (∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
          ((∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
            ψ (base r)) * (deriv ψ (base l) * inc l)) *
            (deriv ψ (base j) * inc j)) +
          (∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r)) *
            (iteratedDeriv 2 ψ (base j) * inc j ^ (2 : ℕ)) := by
          dsimp [pDer, d0, p0, dDer]
          rw [Finset.sum_mul]
      _ =
        (∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
          deriv ψ (base j) * inc j * deriv ψ (base l) * inc l *
            ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
              ψ (base r)) +
          iteratedDeriv 2 ψ (base j) * inc j ^ (2 : ℕ) *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r) := by
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro l _hl
            ring
          · ring
      _ = productTaylorLineSecondTermAtZero ψ base inc j := by
          unfold productTaylorLineSecondTermAtZero
          ring
  have hval' :
      pDer * dLine 0 + pLine 0 * dDer =
        productTaylorLineSecondTermAtZero ψ base inc j := by
    rw [hpLine0, hdLine0]
    exact hval
  have hmul' : HasDerivAt (pLine * dLine)
      (productTaylorLineSecondTermAtZero ψ base inc j) 0 := by
    rw [← hval']
    exact hmul
  rw [show productTaylorFirstDerivativeTerm ψ base inc j = pLine * dLine by rfl]
  exact hmul'

theorem hasDerivAt_productTaylorFirstDerivativeTerm_at
    {k : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (base inc : Fin k → ℝ) (j : Fin k) (t : ℝ) :
    HasDerivAt (productTaylorFirstDerivativeTerm ψ base inc j)
      (productTaylorLineSecondTerm ψ base inc j t) t := by
  let pLine : ℝ → ℝ := fun s =>
    ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
      ψ (base r + s * inc r)
  let dLine : ℝ → ℝ := fun s =>
    deriv ψ (base j + s * inc j) * inc j
  let pDer : ℝ :=
    ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
      (∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
        ψ (base r + t * inc r)) *
          (deriv ψ (base l + t * inc l) * inc l)
  let dDer : ℝ := iteratedDeriv 2 ψ (base j + t * inc j) * inc j ^ (2 : ℕ)
  have hpLine : HasDerivAt (𝕜 := ℝ) pLine pDer t := by
    have hf : ∀ l ∈ (Finset.univ.erase j : Finset (Fin k)),
        HasDerivAt (𝕜 := ℝ) (fun s : ℝ => ψ (base l + s * inc l))
          (deriv ψ (base l + t * inc l) * inc l) t := by
      intro l _hl
      simpa using hasDerivAt_scalarAffineLine_at
        (hψ.of_le (Boolean.Lindeberg.withTopNatInf_le_of_nat_le (a := 1) (b := 2) (by omega)))
        (base l) (inc l) t
    have hprod :=
      HasDerivAt.fun_finsetProd
        (u := (Finset.univ.erase j : Finset (Fin k)))
        (f := fun l s => ψ (base l + s * inc l))
        (f' := fun l => deriv ψ (base l + t * inc l) * inc l) hf
    simpa [pLine, pDer] using hprod
  have hdLine : HasDerivAt (𝕜 := ℝ) dLine dDer t := by
    simpa [dLine, dDer] using
      hasDerivAt_deriv_scalarAffineLine_mul_const_at hψ (base j) (inc j) t
  have hmul := hpLine.mul hdLine
  let p0 : ℝ :=
    ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r + t * inc r)
  let d0 : ℝ := deriv ψ (base j + t * inc j) * inc j
  have hpLine0 : pLine t = p0 := by
    simp [pLine, p0]
  have hdLine0 : dLine t = d0 := by
    simp [dLine, d0]
  have hval : pDer * d0 + p0 * dDer =
      productTaylorLineSecondTerm ψ base inc j t := by
    calc
      pDer * d0 + p0 * dDer
          =
        (∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
          ((∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
            ψ (base r + t * inc r)) *
              (deriv ψ (base l + t * inc l) * inc l)) *
            (deriv ψ (base j + t * inc j) * inc j)) +
          (∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
            ψ (base r + t * inc r)) *
              (iteratedDeriv 2 ψ (base j + t * inc j) * inc j ^ (2 : ℕ)) := by
          dsimp [pDer, d0, p0, dDer]
          rw [Finset.sum_mul]
      _ =
        (∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
          deriv ψ (base j + t * inc j) * inc j *
            deriv ψ (base l + t * inc l) * inc l *
              ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                ψ (base r + t * inc r)) +
          iteratedDeriv 2 ψ (base j + t * inc j) * inc j ^ (2 : ℕ) *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)),
              ψ (base r + t * inc r) := by
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro l _hl
            ring
          · ring
      _ = productTaylorLineSecondTerm ψ base inc j t := by
          unfold productTaylorLineSecondTerm productTaylorLineSecondTermAtZero
          ring
  have hval' :
      pDer * dLine t + pLine t * dDer =
        productTaylorLineSecondTerm ψ base inc j t := by
    rw [hpLine0, hdLine0]
    exact hval
  have hmul' : HasDerivAt (pLine * dLine)
      (productTaylorLineSecondTerm ψ base inc j t) t := by
    rw [← hval']
    exact hmul
  rw [show productTaylorFirstDerivativeTerm ψ base inc j = pLine * dLine by rfl]
  exact hmul'

theorem iteratedDeriv_two_productTaylorLine_zero
    {k : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (base inc : Fin k → ℝ) :
    iteratedDeriv 2 (productTaylorLine ψ base inc) 0 =
      productTaylorLineSecondAtZero ψ base inc := by
  have hψ1 : ContDiff ℝ 1 ψ :=
    hψ.of_le (Boolean.Lindeberg.withTopNatInf_le_of_nat_le (a := 1) (b := 2) (by omega))
  have hderiv_fun :
      deriv (productTaylorLine ψ base inc) =
        fun t : ℝ =>
          ∑ j : Fin k, productTaylorFirstDerivativeTerm ψ base inc j t := by
    funext t
    rw [deriv_productTaylorLine_at hψ1 base inc t]
    unfold productTaylorFirstDerivativeTerm
    refine Finset.sum_congr rfl ?_
    intro j _hj
    ring
  rw [show iteratedDeriv 2 (productTaylorLine ψ base inc) =
      deriv (deriv (productTaylorLine ψ base inc)) by
        rw [show (2 : ℕ) = 1 + 1 by norm_num]
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
  rw [hderiv_fun]
  have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      DifferentiableAt ℝ (productTaylorFirstDerivativeTerm ψ base inc j) 0 := by
    intro j _hj
    exact (hasDerivAt_productTaylorFirstDerivativeTerm_zero hψ base inc j).differentiableAt
  calc
    deriv (fun t : ℝ =>
        ∑ j : Fin k, productTaylorFirstDerivativeTerm ψ base inc j t) 0
        =
      ∑ j : Fin k, deriv (productTaylorFirstDerivativeTerm ψ base inc j) 0 := by
        exact deriv_fun_sum (u := (Finset.univ : Finset (Fin k)))
          (A := fun j t => productTaylorFirstDerivativeTerm ψ base inc j t) hdiff
    _ =
      ∑ j : Fin k, productTaylorLineSecondTermAtZero ψ base inc j := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        exact (hasDerivAt_productTaylorFirstDerivativeTerm_zero hψ base inc j).deriv
    _ = productTaylorLineSecondAtZero ψ base inc := by
        unfold productTaylorLineSecondTermAtZero productTaylorLineSecondAtZero
          productTaylorLineSecondDiagonalAtZero productTaylorLineSecondMixedAtZero
        rw [Finset.sum_add_distrib]

theorem iteratedDeriv_two_productTaylorLine_at
    {k : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (base inc : Fin k → ℝ) (t : ℝ) :
    iteratedDeriv 2 (productTaylorLine ψ base inc) t =
      productTaylorLineSecond ψ base inc t := by
  have hψ1 : ContDiff ℝ 1 ψ :=
    hψ.of_le (Boolean.Lindeberg.withTopNatInf_le_of_nat_le (a := 1) (b := 2) (by omega))
  have hderiv_fun :
      deriv (productTaylorLine ψ base inc) =
        fun t : ℝ =>
          ∑ j : Fin k, productTaylorFirstDerivativeTerm ψ base inc j t := by
    funext u
    rw [deriv_productTaylorLine_at hψ1 base inc u]
    unfold productTaylorFirstDerivativeTerm
    refine Finset.sum_congr rfl ?_
    intro j _hj
    ring
  rw [show iteratedDeriv 2 (productTaylorLine ψ base inc) =
      deriv (deriv (productTaylorLine ψ base inc)) by
        rw [show (2 : ℕ) = 1 + 1 by norm_num]
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
  rw [hderiv_fun]
  have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      DifferentiableAt ℝ (productTaylorFirstDerivativeTerm ψ base inc j) t := by
    intro j _hj
    exact (hasDerivAt_productTaylorFirstDerivativeTerm_at hψ base inc j t).differentiableAt
  calc
    deriv (fun u : ℝ =>
        ∑ j : Fin k, productTaylorFirstDerivativeTerm ψ base inc j u) t
        =
      ∑ j : Fin k, deriv (productTaylorFirstDerivativeTerm ψ base inc j) t := by
        exact deriv_fun_sum (u := (Finset.univ : Finset (Fin k)))
          (A := fun j u => productTaylorFirstDerivativeTerm ψ base inc j u) hdiff
    _ =
      ∑ j : Fin k, productTaylorLineSecondTerm ψ base inc j t := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        exact (hasDerivAt_productTaylorFirstDerivativeTerm_at hψ base inc j t).deriv
    _ = productTaylorLineSecond ψ base inc t := by
        rfl

theorem productTaylorLowAlong_eq_line_taylor2_of_second_derivative
    {k : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (base inc : Fin k → ℝ)
    (hsecond :
      iteratedDeriv 2 (productTaylorLine ψ base inc) 0 =
        productTaylorLineSecondAtZero ψ base inc) :
    productTaylorLowAlong ψ base inc =
      productTaylorLine ψ base inc 0 +
        deriv (productTaylorLine ψ base inc) 0 +
          iteratedDeriv 2 (productTaylorLine ψ base inc) 0 / 2 := by
  let diag := productTaylorLineSecondDiagonalAtZero ψ base inc
  let mixed := productTaylorLineSecondMixedAtZero ψ base inc
  have hdiag :
      (∑ j : Fin k,
        (iteratedDeriv 2 ψ (base j) / 2) * inc j ^ (2 : ℕ) *
          ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r))
        = diag / 2 := by
    calc
      (∑ j : Fin k,
        (iteratedDeriv 2 ψ (base j) / 2) * inc j ^ (2 : ℕ) *
          ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r))
          =
        ∑ j : Fin k,
          (iteratedDeriv 2 ψ (base j) * inc j ^ (2 : ℕ) *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r)) / 2 := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        ring
      _ = diag / 2 := by
        rw [← Finset.sum_div]
        rfl
  have hmixed :
      (∑ j : Fin k,
        ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
          (deriv ψ (base j) * deriv ψ (base l) / 2) *
            inc j * inc l *
              ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                ψ (base r))
        = mixed / 2 := by
    calc
      (∑ j : Fin k,
        ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
          (deriv ψ (base j) * deriv ψ (base l) / 2) *
            inc j * inc l *
              ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                ψ (base r))
          =
        ∑ j : Fin k,
          ∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
            (deriv ψ (base j) * inc j * deriv ψ (base l) * inc l *
              ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                ψ (base r)) / 2 := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        refine Finset.sum_congr rfl ?_
        intro l _hl
        ring
      _ =
        ∑ j : Fin k,
          (∑ l ∈ (Finset.univ.erase j : Finset (Fin k)),
            deriv ψ (base j) * inc j * deriv ψ (base l) * inc l *
              ∏ r ∈ ((Finset.univ.erase j).erase l : Finset (Fin k)),
                ψ (base r)) / 2 := by
        refine Finset.sum_congr rfl ?_
        intro j _hj
        rw [← Finset.sum_div]
      _ = mixed / 2 := by
        rw [← Finset.sum_div]
        rfl
  rw [hsecond, deriv_productTaylorLine_zero hψ base inc]
  unfold productTaylorLowAlong productTaylorLine productSmooth
  simp only [zero_mul, add_zero]
  rw [hdiag, hmixed]
  change productSmooth ψ base +
        (∑ j : Fin k,
          deriv ψ (base j) * inc j *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r)) +
        diag / 2 + mixed / 2 =
      productSmooth ψ base +
        (∑ j : Fin k,
          deriv ψ (base j) * inc j *
            ∏ r ∈ (Finset.univ.erase j : Finset (Fin k)), ψ (base r)) +
        (diag + mixed) / 2
  ring

/-- Smoothness of the product line follows from scalar smoothness. -/
theorem contDiff_productTaylorLine {k : ℕ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (base inc : Fin k → ℝ) :
    ContDiff ℝ 3 (productTaylorLine ψ base inc) := by
  have hfactor : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      ContDiff ℝ 3 (fun t : ℝ => ψ (base j + t * inc j)) := by
    intro j _hj
    exact hψ.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  rw [productTaylorLine_eq_productTaylorLineOn_univ]
  have hline :
      productTaylorLineOn ψ base inc (Finset.univ : Finset (Fin k)) =
        (fun y : ℝ => ∏ i : Fin k, ψ (base i + y * inc i)) := by
    funext y
    simp [productTaylorLineOn, scalarProductLine0]
  rw [hline]
  simpa using contDiff_prod (t := (Finset.univ : Finset (Fin k))) hfactor

/--
Pointwise product Taylor remainder from a third-derivative bound along the
product line.

The hypothesis `hlow` is the calculus identity saying that the
degree-two Taylor polynomial of the line at `0` is exactly
`productTaylorLowAlong`.
-/
theorem abs_productSmooth_add_sub_productTaylorLowAlong_le_of_line
    {k : ℕ} {ψ : ℝ → ℝ} {B : ℝ}
    (base inc : Fin k → ℝ)
    (hline : ContDiff ℝ 3 (productTaylorLine ψ base inc))
    (hthird : ∀ t : ℝ,
      |iteratedDeriv 3 (productTaylorLine ψ base inc) t| ≤
        B * orderedTripleAbs inc)
    (hlow :
      productTaylorLowAlong ψ base inc =
        productTaylorLine ψ base inc 0 +
          deriv (productTaylorLine ψ base inc) 0 +
            iteratedDeriv 2 (productTaylorLine ψ base inc) 0 / 2) :
    |productSmooth ψ (fun j : Fin k => base j + inc j) -
        productTaylorLowAlong ψ base inc|
      ≤ B / 6 * orderedTripleAbs inc := by
  have hTaylor :=
    Boolean.Lindeberg.taylor_remainder_pointwise_bound
      hline (B * orderedTripleAbs inc) hthird 0 1 1
  have hline_one :
      productTaylorLine ψ base inc (0 + 1 * 1) =
        productSmooth ψ (fun j : Fin k => base j + inc j) := by
    unfold productTaylorLine
    congr
    funext j
    ring
  have hpoly :
      productTaylorLine ψ base inc 0 +
          deriv (productTaylorLine ψ base inc) 0 * (1 * 1) +
            iteratedDeriv 2 (productTaylorLine ψ base inc) 0 *
              (1 ^ (2 : ℕ) * 1 ^ (2 : ℕ)) / 2
        =
      productTaylorLowAlong ψ base inc := by
    rw [hlow]
    ring
  rw [hline_one, hpoly] at hTaylor
  calc
    |productSmooth ψ (fun j : Fin k => base j + inc j) -
        productTaylorLowAlong ψ base inc|
        ≤ (B * orderedTripleAbs inc) / 6 := by
        simpa using hTaylor
    _ = B / 6 * orderedTripleAbs inc := by
        ring

/--
Pointwise product Taylor remainder where the low-Taylor identification is
provided by the explicit second-derivative formula for the product line.
-/
theorem abs_productSmooth_add_sub_productTaylorLowAlong_le_of_second_derivative
    {k : ℕ} {ψ : ℝ → ℝ} {B : ℝ}
    (hψ : ContDiff ℝ 1 ψ) (base inc : Fin k → ℝ)
    (hline : ContDiff ℝ 3 (productTaylorLine ψ base inc))
    (hthird : ∀ t : ℝ,
      |iteratedDeriv 3 (productTaylorLine ψ base inc) t| ≤
        B * orderedTripleAbs inc)
    (hsecond :
      iteratedDeriv 2 (productTaylorLine ψ base inc) 0 =
        productTaylorLineSecondAtZero ψ base inc) :
    |productSmooth ψ (fun j : Fin k => base j + inc j) -
        productTaylorLowAlong ψ base inc|
      ≤ B / 6 * orderedTripleAbs inc :=
  abs_productSmooth_add_sub_productTaylorLowAlong_le_of_line
    base inc hline hthird
    (productTaylorLowAlong_eq_line_taylor2_of_second_derivative
      hψ base inc hsecond)

/--
Pointwise product Taylor remainder after the product-line second derivative is
computed internally.  The only remaining analytic hypothesis is the third
derivative bound along the product line.
-/
theorem abs_productSmooth_add_sub_productTaylorLowAlong_le_of_line_third
    {k : ℕ} {ψ : ℝ → ℝ} {B : ℝ}
    (hψ : ContDiff ℝ 3 ψ) (base inc : Fin k → ℝ)
    (hthird : ∀ t : ℝ,
      |iteratedDeriv 3 (productTaylorLine ψ base inc) t| ≤
        B * orderedTripleAbs inc) :
    |productSmooth ψ (fun j : Fin k => base j + inc j) -
        productTaylorLowAlong ψ base inc|
      ≤ B / 6 * orderedTripleAbs inc :=
  abs_productSmooth_add_sub_productTaylorLowAlong_le_of_second_derivative
    (hψ.of_le (Boolean.Lindeberg.withTopNatInf_le_of_nat_le (a := 1) (b := 3) (by omega)))
    base inc (contDiff_productTaylorLine hψ base inc) hthird
    (iteratedDeriv_two_productTaylorLine_zero
      (hψ.of_le (Boolean.Lindeberg.withTopNatInf_le_of_nat_le (a := 2) (b := 3) (by omega)))
      base inc)

/--
Pointwise product Taylor remainder from scalar derivative bounds. This is the product-side
Taylor estimate needed for the `truncProd` case of Theorem 4.2 of Mossel.
-/
theorem abs_productSmooth_add_sub_productTaylorLowAlong_le_of_scalarProductC3Bounds
    {k : ℕ} {ψ : ℝ → ℝ} {D₁ D₂ D₃ : ℝ}
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃) (base inc : Fin k → ℝ) :
    |productSmooth ψ (fun j : Fin k => base j + inc j) -
        productTaylorLowAlong ψ base inc|
      ≤ productLineThirdConstant D₁ D₂ D₃ / 6 * orderedTripleAbs inc :=
  abs_productSmooth_add_sub_productTaylorLowAlong_le_of_line_third
    H.contDiff base inc
    (fun t => abs_iteratedDeriv_three_productTaylorLine_le H base inc t)

namespace FiniteProbabilityMass

variable {Omega : Type*} [Fintype Omega]

/--
Expectation form of the product Taylor remainder: a pointwise bound
`B / 6 * orderedTripleAbs (inc ω)` integrates to `B / 6` times the sum of ordered third absolute
moments of the increments.
-/
theorem abs_avg_productSmooth_add_sub_avg_productTaylorLowAlong_le
    (mu : FiniteProbabilityMass Omega) {k : ℕ} {ψ : ℝ → ℝ} {B : ℝ}
    (base inc : Omega → Fin k → ℝ)
    (hpoint : ∀ ω : Omega,
      |productSmooth ψ (fun j : Fin k => base ω j + inc ω j) -
          productTaylorLowAlong ψ (base ω) (inc ω)|
        ≤ B / 6 * orderedTripleAbs (inc ω)) :
    |mu.avg (fun ω : Omega =>
          productSmooth ψ (fun j : Fin k => base ω j + inc ω j)) -
        mu.avg (fun ω : Omega =>
          productTaylorLowAlong ψ (base ω) (inc ω))|
      ≤ B / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          mu.avg (fun ω : Omega => |inc ω a * inc ω b * inc ω c|)) := by
  calc
    |mu.avg (fun ω : Omega =>
          productSmooth ψ (fun j : Fin k => base ω j + inc ω j)) -
        mu.avg (fun ω : Omega =>
          productTaylorLowAlong ψ (base ω) (inc ω))|
        =
      |mu.avg (fun ω : Omega =>
        productSmooth ψ (fun j : Fin k => base ω j + inc ω j) -
          productTaylorLowAlong ψ (base ω) (inc ω))| := by
        rw [avg_sub]
    _ ≤ mu.avg (fun ω : Omega =>
          |productSmooth ψ (fun j : Fin k => base ω j + inc ω j) -
            productTaylorLowAlong ψ (base ω) (inc ω)|) :=
        abs_avg_le_avg_abs mu _
    _ ≤ mu.avg (fun ω : Omega => B / 6 * orderedTripleAbs (inc ω)) :=
        mu.avg_le_of_pointwise hpoint
    _ = B / 6 * mu.avg (fun ω : Omega => orderedTripleAbs (inc ω)) := by
        rw [avg_const_mul]
    _ = B / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          mu.avg (fun ω : Omega => |inc ω a * inc ω b * inc ω c|)) := by
        congr 1
        unfold orderedTripleAbs
        calc
          mu.avg (fun ω : Omega =>
              ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
                |inc ω a * inc ω b * inc ω c|)
              =
            ∑ a : Fin k,
              mu.avg (fun ω : Omega =>
                ∑ b : Fin k, ∑ c : Fin k,
                  |inc ω a * inc ω b * inc ω c|) := by
            exact Invariance.Mossel.FiniteProbabilityMass.avg_sum mu
              (fun a : Fin k => fun ω : Omega =>
                ∑ b : Fin k, ∑ c : Fin k,
                  |inc ω a * inc ω b * inc ω c|)
          _ =
            ∑ a : Fin k, ∑ b : Fin k,
              mu.avg (fun ω : Omega =>
                ∑ c : Fin k, |inc ω a * inc ω b * inc ω c|) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            exact Invariance.Mossel.FiniteProbabilityMass.avg_sum mu
              (fun b : Fin k => fun ω : Omega =>
                ∑ c : Fin k, |inc ω a * inc ω b * inc ω c|)
          _ =
            ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
              mu.avg (fun ω : Omega => |inc ω a * inc ω b * inc ω c|) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            refine Finset.sum_congr rfl ?_
            intro b _hb
            exact Invariance.Mossel.FiniteProbabilityMass.avg_sum mu
              (fun c : Fin k => fun ω : Omega =>
                |inc ω a * inc ω b * inc ω c|)

/--
Expectation-level product Taylor remainder with the second-derivative formula proved
internally. This is the form used in the one-coordinate replacement step for a scalar smoother
whose product-line third derivative is bounded.
-/
theorem abs_avg_productSmooth_add_sub_avg_productTaylorLowAlong_le_of_line_third
    (mu : FiniteProbabilityMass Omega) {k : ℕ} {ψ : ℝ → ℝ} {B : ℝ}
    (hψ : ContDiff ℝ 3 ψ)
    (base inc : Omega → Fin k → ℝ)
    (hthird : ∀ ω : Omega, ∀ t : ℝ,
      |iteratedDeriv 3 (productTaylorLine ψ (base ω) (inc ω)) t| ≤
        B * orderedTripleAbs (inc ω)) :
    |mu.avg (fun ω : Omega =>
          productSmooth ψ (fun j : Fin k => base ω j + inc ω j)) -
        mu.avg (fun ω : Omega =>
          productTaylorLowAlong ψ (base ω) (inc ω))|
      ≤ B / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          mu.avg (fun ω : Omega => |inc ω a * inc ω b * inc ω c|)) :=
  abs_avg_productSmooth_add_sub_avg_productTaylorLowAlong_le
    mu base inc
    (fun ω =>
      abs_productSmooth_add_sub_productTaylorLowAlong_le_of_line_third
        hψ (base ω) (inc ω) (hthird ω))

/--
Expectation-level product Taylor remainder from scalar derivative bounds. This is the
product-side replacement estimate for the smooth clamp used in Theorem 4.2 of Mossel.
-/
theorem abs_avg_productSmooth_add_sub_avg_productTaylorLowAlong_le_of_scalarProductC3Bounds
    (mu : FiniteProbabilityMass Omega) {k : ℕ} {ψ : ℝ → ℝ} {D₁ D₂ D₃ : ℝ}
    (H : ScalarProductC3Bounds ψ D₁ D₂ D₃)
    (base inc : Omega → Fin k → ℝ) :
    |mu.avg (fun ω : Omega =>
          productSmooth ψ (fun j : Fin k => base ω j + inc ω j)) -
        mu.avg (fun ω : Omega =>
          productTaylorLowAlong ψ (base ω) (inc ω))|
      ≤ productLineThirdConstant D₁ D₂ D₃ / 6 *
        (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          mu.avg (fun ω : Omega => |inc ω a * inc ω b * inc ω c|)) :=
  abs_avg_productSmooth_add_sub_avg_productTaylorLowAlong_le_of_line_third
    mu H.contDiff base inc
    (fun ω t => abs_iteratedDeriv_three_productTaylorLine_le H (base ω) (inc ω) t)

end FiniteProbabilityMass

end

end Invariance.Mossel
