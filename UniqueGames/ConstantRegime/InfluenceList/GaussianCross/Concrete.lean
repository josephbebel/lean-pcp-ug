import UniqueGames.InfluenceList.Benchmark
import Gaussian.Borell.Nonrobust
import Gaussian.Borell.CrossReduction
import Gaussian.Hermite.Expansion.CorrelatedParseval
import Gaussian.Hermite.LowDegree.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Concrete Gaussian cross-Borell data

This file instantiates the abstract `CrossBorellReductionData` contract for
measurable `[0,1]`-valued Gaussian functions.

The non-diagonal input is the genuine Hilbert-space positivity of the
Ornstein-Uhlenbeck form: the expanded quadratic form

`Stab(f) - 2 Cross(f,g) + Stab(g)`

is a nonnegative Hermite series.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (Gaussian.gaussianPi n)

lemma memLp_two_of_measurable_range01
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    MemLp f 2 μg := by
  refine MemLp.of_bound (μ := μg) (p := (2 : ENNReal))
    hf_meas.aestronglyMeasurable 1 ?_
  filter_upwards with x
  have hx := hf_range x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

/-- Measurable `[0,1]`-valued functions on finite-dimensional Gaussian space. -/
structure GaussianBounded01 (n : ℕ) where
  toFun : (Fin n → ℝ) → ℝ
  measurable_toFun : Measurable toFun
  range01 : ∀ x, 0 ≤ toFun x ∧ toFun x ≤ 1

instance : CoeFun (GaussianBounded01 n) (fun _ => (Fin n → ℝ) → ℝ) where
  coe F := F.toFun

namespace GaussianBounded01

lemma memLp_two (F : GaussianBounded01 n) :
    MemLp F 2 μg :=
  memLp_two_of_measurable_range01 F F.measurable_toFun F.range01

end GaussianBounded01

lemma summable_rho_mul_hermiteCoeff_mul
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f g : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 μg) (hg : MemLp g 2 μg) :
    Summable (fun α : Fin n → ℕ =>
      ρ ^ (multiDegree (n := n) α) *
        hermiteCoeff (n := n) f α *
          hermiteCoeff (n := n) g α) := by
  let A : (Fin n → ℕ) → ℝ := fun α =>
    ρ ^ (multiDegree (n := n) α) *
      (hermiteCoeff (n := n) f α) ^ 2
  let B : (Fin n → ℕ) → ℝ := fun α =>
    ρ ^ (multiDegree (n := n) α) *
      (hermiteCoeff (n := n) g α) ^ 2
  let C : (Fin n → ℕ) → ℝ := fun α =>
    ρ ^ (multiDegree (n := n) α) *
      hermiteCoeff (n := n) f α *
        hermiteCoeff (n := n) g α
  have hA : Summable A := by
    simpa [A] using
      Gaussian.Hermite.summable_rho_mul_hermiteCoeff_sq
        (n := n) ρ hρ0 hρ1 f hf
  have hB : Summable B := by
    simpa [B] using
      Gaussian.Hermite.summable_rho_mul_hermiteCoeff_sq
        (n := n) ρ hρ0 hρ1 g hg
  have hAB : Summable (fun α => (1 / 2 : ℝ) * (A α + B α)) :=
    (hA.add hB).mul_left (1 / 2 : ℝ)
  have hC : Summable C := by
    refine hAB.of_norm_bounded ?_
    intro α
    set w := ρ ^ (multiDegree (n := n) α) with hw
    set a := hermiteCoeff (n := n) f α with ha
    set b := hermiteCoeff (n := n) g α with hb
    have hw_nonneg : 0 ≤ w := by
      rw [hw]
      exact pow_nonneg hρ0 _
    have hprod : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    have hmain : w * (|a| * |b|) ≤ w * ((a ^ 2 + b ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hprod hw_nonneg
    rw [Real.norm_eq_abs]
    calc
      |C α|
          = w * (|a| * |b|) := by
            dsimp [C]
            rw [← hw, ← ha, ← hb]
            rw [abs_mul, abs_mul, abs_of_nonneg hw_nonneg]
            ring
      _ ≤ w * ((a ^ 2 + b ^ 2) / 2) := hmain
      _ = (1 / 2 : ℝ) * (A α + B α) := by
            dsimp [A, B]
            rw [← hw, ← ha, ← hb]
            ring
  simpa [C] using hC

/--
Expanded positivity of the Gaussian cross quadratic form.

This is the concrete non-diagonal positivity needed to instantiate
`Gaussian.CrossBorellReductionData`: after correlated Parseval, the left-hand side is
`∑ ρ^|α| (f̂_α - ĝ_α)^2`.
-/
theorem gaussianCrossQuadratic_nonneg_of_memLp
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 μg) (hg : MemLp g 2 μg) :
    0 ≤
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * f y) -
        2 * Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * g y) +
          Gaussian.gaussianExpectation (n := n) ρ (fun x y => g x * g y) := by
  let A : (Fin n → ℕ) → ℝ := fun α =>
    ρ ^ (multiDegree (n := n) α) *
      (hermiteCoeff (n := n) f α) ^ 2
  let B : (Fin n → ℕ) → ℝ := fun α =>
    ρ ^ (multiDegree (n := n) α) *
      (hermiteCoeff (n := n) g α) ^ 2
  let C : (Fin n → ℕ) → ℝ := fun α =>
    ρ ^ (multiDegree (n := n) α) *
      hermiteCoeff (n := n) f α *
        hermiteCoeff (n := n) g α
  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hρ1 : ρ ≤ 1 := le_of_lt hρ.2
  have hA : Summable A := by
    simpa [A] using
      Gaussian.Hermite.summable_rho_mul_hermiteCoeff_sq
        (n := n) ρ hρ0 hρ1 f hf
  have hB : Summable B := by
    simpa [B] using
      Gaussian.Hermite.summable_rho_mul_hermiteCoeff_sq
        (n := n) ρ hρ0 hρ1 g hg
  have hC : Summable C := by
    simpa [C] using
      summable_rho_mul_hermiteCoeff_mul
        (n := n) ρ hρ0 hρ1 f g hf hg
  have h2C : Summable (fun α => (2 : ℝ) * C α) :=
    hC.mul_left 2
  have hA_sub_2C : Summable (fun α => A α - 2 * C α) := by
    simpa [sub_eq_add_neg] using hA.sub h2C
  have hQ_nonneg : ∀ α : Fin n → ℕ, 0 ≤ A α - 2 * C α + B α := by
    intro α
    set w := ρ ^ (multiDegree (n := n) α) with hw
    set a := hermiteCoeff (n := n) f α with ha
    set b := hermiteCoeff (n := n) g α with hb
    have hw_nonneg : 0 ≤ w := by
      rw [hw]
      exact pow_nonneg hρ0 _
    have hsquare : 0 ≤ w * (a - b) ^ 2 :=
      mul_nonneg hw_nonneg (sq_nonneg _)
    dsimp [A, B, C]
    rw [← hw, ← ha, ← hb]
    nlinarith
  have hsum_eq :
      (∑' α : Fin n → ℕ, A α) - 2 * (∑' α : Fin n → ℕ, C α) +
          (∑' α : Fin n → ℕ, B α)
        =
      ∑' α : Fin n → ℕ, (A α - 2 * C α + B α) := by
    have hC_tsum :
        (∑' α : Fin n → ℕ, (2 : ℝ) * C α) =
          2 * (∑' α : Fin n → ℕ, C α) :=
      hC.tsum_mul_left 2
    have hsub :
        (∑' α : Fin n → ℕ, A α) -
            (∑' α : Fin n → ℕ, (2 : ℝ) * C α)
          =
        ∑' α : Fin n → ℕ, (A α - 2 * C α) := by
      simpa using (hA.tsum_sub h2C).symm
    have hadd :
        (∑' α : Fin n → ℕ, (A α - 2 * C α)) +
            (∑' α : Fin n → ℕ, B α)
          =
        ∑' α : Fin n → ℕ, (A α - 2 * C α + B α) := by
      simpa using (hA_sub_2C.tsum_add hB).symm
    calc
      (∑' α : Fin n → ℕ, A α) - 2 * (∑' α : Fin n → ℕ, C α) +
          (∑' α : Fin n → ℕ, B α)
          =
        (∑' α : Fin n → ℕ, A α) -
            (∑' α : Fin n → ℕ, (2 : ℝ) * C α) +
          (∑' α : Fin n → ℕ, B α) := by
            rw [hC_tsum]
      _ = (∑' α : Fin n → ℕ, (A α - 2 * C α)) +
            (∑' α : Fin n → ℕ, B α) := by
            rw [hsub]
      _ = ∑' α : Fin n → ℕ, (A α - 2 * C α + B α) := hadd
  have hparse_ff :=
    Gaussian.Hermite.correlatedParseval_coeff (n := n) ρ hρ f hf
  have hparse_fg :=
    Gaussian.Hermite.correlatedParseval (n := n) ρ hρ f g hf hg
  have hparse_gg :=
    Gaussian.Hermite.correlatedParseval_coeff (n := n) ρ hρ g hg
  have htarget :
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * f y) -
          2 * Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * g y) +
            Gaussian.gaussianExpectation (n := n) ρ (fun x y => g x * g y)
        =
      ∑' α : Fin n → ℕ, (A α - 2 * C α + B α) := by
    calc
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * f y) -
          2 * Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * g y) +
            Gaussian.gaussianExpectation (n := n) ρ (fun x y => g x * g y)
          =
        (∑' α : Fin n → ℕ, A α) - 2 * (∑' α : Fin n → ℕ, C α) +
            (∑' α : Fin n → ℕ, B α) := by
            simp [hparse_ff, hparse_fg, hparse_gg, A, B, C]
      _ = ∑' α : Fin n → ℕ, (A α - 2 * C α + B α) := hsum_eq
  rw [htarget]
  exact tsum_nonneg hQ_nonneg

theorem gaussianCrossQuadratic_nonneg
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (F G : GaussianBounded01 n) :
    0 ≤
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => F x * F y) -
        2 * Gaussian.gaussianExpectation (n := n) ρ (fun x y => F x * G y) +
          Gaussian.gaussianExpectation (n := n) ρ (fun x y => G x * G y) :=
  gaussianCrossQuadratic_nonneg_of_memLp hρ F G F.memLp_two G.memLp_two

/--
Concrete two-function Gaussian cross-Borell inequality for measurable
`[0,1]`-valued functions.

This is the direct Block-A endpoint: diagonal Borell plus Hermite positivity of
the expanded cross quadratic form gives the off-diagonal bound.
-/
theorem gaussian_cross_borell_bound_measurable_range01
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * g y)
      ≤
    (borelGamma ρ (_root_.gaussianMean n f) +
        borelGamma ρ (_root_.gaussianMean n g)) / 2 := by
  have hf_l2 : MemLp f 2 μg :=
    memLp_two_of_measurable_range01 f hf_meas hf_range
  have hg_l2 : MemLp g 2 μg :=
    memLp_two_of_measurable_range01 g hg_meas hg_range
  have hquad :
      0 ≤
        Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * f y) -
          2 * Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * g y) +
            Gaussian.gaussianExpectation (n := n) ρ (fun x y => g x * g y) :=
    gaussianCrossQuadratic_nonneg_of_memLp hρ f g hf_l2 hg_l2
  have hff :
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => f x * f y)
        ≤ borelGamma ρ (_root_.gaussianMean n f) := by
    have hdiag :=
      Gaussian.borell_gaussian_stability_bound_measurable
        n f ρ hρ hf_meas hf_range (_root_.gaussianMean n f) rfl
    simpa [Gaussian.gaussianNoiseStability, Gaussian.gaussianExpectation] using hdiag
  have hgg :
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => g x * g y)
        ≤ borelGamma ρ (_root_.gaussianMean n g) := by
    have hdiag :=
      Gaussian.borell_gaussian_stability_bound_measurable
        n g ρ hρ hg_meas hg_range (_root_.gaussianMean n g) rfl
    simpa [Gaussian.gaussianNoiseStability, Gaussian.gaussianExpectation] using hdiag
  exact Gaussian.crossTerm_le_average_of_quadratic_nonneg hquad hff hgg

/--
Balanced q-ary partition form of the concrete Gaussian cross-Borell inequality.
-/
theorem gaussian_partition_cross_borell_bound_measurable_range01
    (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (F G : LongCodeValue q → (Fin n → ℝ) → ℝ)
    (hF_meas : ∀ a : LongCodeValue q, Measurable (F a))
    (hG_meas : ∀ a : LongCodeValue q, Measurable (G a))
    (hF_range : ∀ a x, 0 ≤ F a x ∧ F a x ≤ 1)
    (hG_range : ∀ a x, 0 ≤ G a x ∧ G a x ≤ 1)
    (hF_mean : ∀ a : LongCodeValue q, _root_.gaussianMean n (F a) = 1 / q)
    (hG_mean : ∀ a : LongCodeValue q, _root_.gaussianMean n (G a) = 1 / q) :
    (∑ a : LongCodeValue q,
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => F a x * G a y))
      ≤
    (q : ℝ) * borelGamma ρ (1 / q) := by
  have hpoint :
      ∀ a : LongCodeValue q,
        Gaussian.gaussianExpectation (n := n) ρ (fun x y => F a x * G a y)
          ≤ borelGamma ρ (1 / q) := by
    intro a
    have hcross :=
      gaussian_cross_borell_bound_measurable_range01
        (n := n) hρ (F a) (G a)
        (hF_meas a) (hG_meas a) (hF_range a) (hG_range a)
    calc
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => F a x * G a y)
          ≤
        (borelGamma ρ (_root_.gaussianMean n (F a)) +
            borelGamma ρ (_root_.gaussianMean n (G a))) / 2 := hcross
      _ = borelGamma ρ (1 / q) := by
            rw [hF_mean a, hG_mean a]
            ring
  calc
    (∑ a : LongCodeValue q,
      Gaussian.gaussianExpectation (n := n) ρ (fun x y => F a x * G a y))
        ≤ ∑ _a : LongCodeValue q, borelGamma ρ (1 / q) := by
          exact Finset.sum_le_sum fun a _ha => hpoint a
    _ = (q : ℝ) * borelGamma ρ (1 / q) := by
          simp [LongCodeValue, ZMod.card, Finset.sum_const, nsmul_eq_mul]

/--
Concrete Gaussian cross-Borell reduction datum for measurable `[0,1]` functions.

The diagonal bound is the existing nonrobust Borell theorem; the off-diagonal
quadratic positivity is the Hermite-series theorem above.
-/
def gaussianBounded01CrossBorellData
    (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    Gaussian.CrossBorellReductionData (GaussianBounded01 n) ρ where
  cross F G := Gaussian.gaussianExpectation (n := n) ρ (fun x y => F x * G y)
  mean F := _root_.gaussianMean n F
  diagonal_bound F := by
    have hdiag :=
      Gaussian.borell_gaussian_stability_bound_measurable
        n F ρ hρ F.measurable_toFun F.range01 (_root_.gaussianMean n F) rfl
    simpa [Gaussian.gaussianNoiseStability, Gaussian.gaussianExpectation] using hdiag
  quadratic_nonneg F G :=
    gaussianCrossQuadratic_nonneg (n := n) hρ F G

end

end UniqueGames.ConstantRegime
