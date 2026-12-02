import UniqueGames.LongCodeMOO.RealChain.Ensemble.Coordinates
import UniqueGames.LongCodeMOO.RealChain.Ensemble.Basic
import UniqueGames.LongCodeMOO.RealChain.Ensemble.CommonApprox
import UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalAlgebra
import UniqueGames.LongCodeMOO.Coordinates.Join23
import Gaussian.Linear.Integrability
import Gaussian.Linear.Moment
import Gaussian.Hypercontractivity.LinearFunctional
import UniqueGames.LongCodeMOO.Gaussian.FiniteHermiteConcrete
import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.L2Reduction
import Gaussian.Hermite.Expansion.LinearApproxCoeff

/-!
# One-coordinate `(2, 3, η)`-hypercontractivity in the real ensemble

A random variable `X` is `(2, 3, η)`-hypercontractive when `‖a + η X‖₃ ≤ ‖a + X‖₂` for
every constant `a`. This file proves the one-coordinate instances used to tensorize the third-moment
bound along the replacement chain, for linear combinations `∑_u c_u e_u` of the real basis
functions of `LongCodeValue q` and for the matching Gaussian combinations `∑_u c_u g_u`:

* `mooUniformQaryPaperRealCoordLocalHypercontractive_wolff` and its affine form
  `mooUniformQaryPaperRealCoordLocalAffineHypercontractive_wolff`: the discrete bound at
  `η = 1 / (2 q^{1/6})`, a bound of Wolff type valid for every `q`;
* `mooGaussianPaperRealCoordLocalHypercontractive_of_le_inv_sqrt_two` and
  `mooGaussianPaperRealCoordLocalAffineHypercontractive_of_le_inv_sqrt_two`: the Gaussian bound
  for every `0 ≤ η ≤ 1/√2`.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Gaussian Gaussian

noncomputable section

/-- The linear combination `a ↦ ∑_u c_u e_u(a)` of the real basis functions of one coordinate. -/
def longCodePaperRealCoordLinearCombo
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ) :
    LongCodeValue q → ℝ :=
  fun a => ∑ u : LongCodePaperRealCoord q, c u * longCodePaperRealCoordEval u a

/-- The number of real basis functions of one coordinate, used as the dimension of the local
Gaussian vector. -/
def localPaperRealActiveGaussianDim (q : ℕ) [NeZero q] : ℕ :=
  Fintype.card (LongCodePaperRealCoord q)

/-- An enumeration of `LongCodePaperRealCoord q` by `Fin (localPaperRealActiveGaussianDim q)`. -/
noncomputable def localPaperRealActiveGaussianEquiv
    (q : ℕ) [NeZero q] :
    LongCodePaperRealCoord q ≃ Fin (localPaperRealActiveGaussianDim q) :=
  Fintype.equivFin (LongCodePaperRealCoord q)

/-- The Gaussian linear combination `y ↦ ∑_u c_u y_u` on the local Gaussian vector. -/
def longCodePaperRealGaussianLinearCombo
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ) :
    (Fin (localPaperRealActiveGaussianDim q) → ℝ) → ℝ :=
  fun y =>
    ∑ u : LongCodePaperRealCoord q,
      c u * y ((localPaperRealActiveGaussianEquiv q) u)

/-- The affine function `a ↦ a0 + ∑_u c_u e_u(a)` on one coordinate. -/
def longCodePaperRealCoordAffineCombo
    {q : ℕ} [NeZero q]
    (a0 : ℝ)
    (c : LongCodePaperRealCoord q → ℝ) :
    LongCodeValue q → ℝ :=
  fun a => a0 + longCodePaperRealCoordLinearCombo (q := q) c a

/-- The Gaussian affine function `y ↦ a0 + ∑_u c_u y_u`. -/
def longCodePaperRealGaussianAffineCombo
    {q : ℕ} [NeZero q]
    (a0 : ℝ)
    (c : LongCodePaperRealCoord q → ℝ) :
    (Fin (localPaperRealActiveGaussianDim q) → ℝ) → ℝ :=
  fun y => a0 + longCodePaperRealGaussianLinearCombo (q := q) c y

lemma longCodePaperRealCoordLinearCombo_smul
    {q : ℕ} [NeZero q] (η : ℝ) (c : LongCodePaperRealCoord q → ℝ)
    (a : LongCodeValue q) :
    longCodePaperRealCoordLinearCombo (q := q) (fun u => η * c u) a =
      η * longCodePaperRealCoordLinearCombo (q := q) c a := by
  unfold longCodePaperRealCoordLinearCombo
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u hu
  ring

lemma longCodePaperRealCoordAffineCombo_smul
    {q : ℕ} [NeZero q] (a0 η : ℝ) (c : LongCodePaperRealCoord q → ℝ)
    (a : LongCodeValue q) :
    longCodePaperRealCoordAffineCombo (q := q) a0 (fun u => η * c u) a =
      a0 + η * longCodePaperRealCoordLinearCombo (q := q) c a := by
  simp [longCodePaperRealCoordAffineCombo, longCodePaperRealCoordLinearCombo_smul]

/-- The linear discrete `(2, 3, η)` bound on one coordinate: for all real coefficients `c`,
`E_a |∑_u η c_u e_u(a)|³ ≤ (∑_u c_u²)^{3/2}`, where `e_u` are the real basis functions. -/
def MooUniformQaryPaperRealCoordLocalHypercontractive
    (q : ℕ) [NeZero q] (η : ℝ) : Prop :=
  ∀ c : LongCodePaperRealCoord q → ℝ,
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealCoordLinearCombo (q := q)
        (fun u => η * c u) a| ^ (3 : ℕ))
      ≤
    (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)

/-- The linear Gaussian `(2, 3, η)` bound on one coordinate: for all real coefficients `c`,
`E |∑_u η c_u g_u|³ ≤ (∑_u c_u²)^{3/2}` for independent standard Gaussians `g_u`. -/
def MooGaussianPaperRealCoordLocalHypercontractive
    (q : ℕ) [NeZero q] (η : ℝ) : Prop :=
  ∀ c : LongCodePaperRealCoord q → ℝ,
    Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
      (fun y =>
        |longCodePaperRealGaussianLinearCombo (q := q)
          (fun u => η * c u) y| ^ (3 : ℕ))
      ≤
    (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)

/-- The affine discrete `(2, 3, η)` bound on one coordinate: for every constant `a0` and real
coefficients `c`, `E_a |a0 + ∑_u η c_u e_u(a)|³ ≤ (a0² + ∑_u c_u²)^{3/2}`. -/
def MooUniformQaryPaperRealCoordLocalAffineHypercontractive
    (q : ℕ) [NeZero q] (η : ℝ) : Prop :=
  ∀ a0 : ℝ, ∀ c : LongCodePaperRealCoord q → ℝ,
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealCoordAffineCombo (q := q) a0
        (fun u => η * c u) a| ^ (3 : ℕ))
      ≤
    (a0 ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)

/-- The affine Gaussian `(2, 3, η)` bound on one coordinate: for every constant `a0` and real
coefficients `c`, `E |a0 + ∑_u η c_u g_u|³ ≤ (a0² + ∑_u c_u²)^{3/2}`. -/
def MooGaussianPaperRealCoordLocalAffineHypercontractive
    (q : ℕ) [NeZero q] (η : ℝ) : Prop :=
  ∀ a0 : ℝ, ∀ c : LongCodePaperRealCoord q → ℝ,
    Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
      (fun y =>
        |longCodePaperRealGaussianAffineCombo (q := q) a0
          (fun u => η * c u) y| ^ (3 : ℕ))
      ≤
    (a0 ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)

lemma longCodePaperRealGaussianLinearCombo_eq_linearFunctional
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ)
    (y : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    longCodePaperRealGaussianLinearCombo (q := q) c y
      =
    Gaussian.linearFunctional (fun j => c ((localPaperRealActiveGaussianEquiv q).symm j)) y := by
  unfold longCodePaperRealGaussianLinearCombo Gaussian.linearFunctional
  exact Fintype.sum_equiv (localPaperRealActiveGaussianEquiv q)
    (fun u : LongCodePaperRealCoord q =>
      c u * y ((localPaperRealActiveGaussianEquiv q) u))
    (fun j : Fin (localPaperRealActiveGaussianDim q) =>
      c ((localPaperRealActiveGaussianEquiv q).symm j) * y j)
    (by
      intro u
      simp)

theorem avg_mul_longCodePaperRealCoordEval_eq_ite_via_cases
    {q : ℕ} [NeZero q]
    (u v : LongCodePaperRealCoord q) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodePaperRealCoordEval u a * longCodePaperRealCoordEval v a)
      =
    if u = v then 1 else 0 := by
  simpa using (avg_mul_longCodePaperRealCoordEval_eq_ite (q := q) u v)

lemma avg_sq_longCodePaperRealCoordLinearCombo_eq_sum_sq
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperRealCoordLinearCombo (q := q) c a) ^ (2 : ℕ))
      =
    ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
  classical
  unfold longCodePaperRealCoordLinearCombo
  calc
    Probability.avg (fun a : LongCodeValue q =>
      (∑ u : LongCodePaperRealCoord q, c u * longCodePaperRealCoordEval u a) ^ (2 : ℕ))
      =
    Probability.avg (fun a : LongCodeValue q =>
      ∑ u : LongCodePaperRealCoord q,
        ∑ v : LongCodePaperRealCoord q,
          (c u * longCodePaperRealCoordEval u a) *
            (c v * longCodePaperRealCoordEval v a)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [pow_two, Finset.sum_mul_sum]
    _ =
    ∑ u : LongCodePaperRealCoord q,
      ∑ v : LongCodePaperRealCoord q,
        Probability.avg (fun a : LongCodeValue q =>
          (c u * longCodePaperRealCoordEval u a) *
            (c v * longCodePaperRealCoordEval v a)) := by
          rw [← sum_avg_eq_avg_sum
            (f := fun u (a : LongCodeValue q) =>
              ∑ v : LongCodePaperRealCoord q,
                (c u * longCodePaperRealCoordEval u a) *
                  (c v * longCodePaperRealCoordEval v a))]
          refine Finset.sum_congr rfl ?_
          intro u hu
          rw [← sum_avg_eq_avg_sum
            (f := fun v (a : LongCodeValue q) =>
              (c u * longCodePaperRealCoordEval u a) *
                (c v * longCodePaperRealCoordEval v a))]
    _ =
    ∑ u : LongCodePaperRealCoord q,
      ∑ v : LongCodePaperRealCoord q,
        if u = v then (c u) ^ (2 : ℕ) else 0 := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          refine Finset.sum_congr rfl ?_
          intro v hv
          have hmul :
              (fun a : LongCodeValue q =>
                (c u * longCodePaperRealCoordEval u a) *
                  (c v * longCodePaperRealCoordEval v a))
                =
              (fun a : LongCodeValue q =>
                (c u * c v) *
                  (longCodePaperRealCoordEval u a * longCodePaperRealCoordEval v a)) := by
            funext a
            ring
          rw [hmul]
          have havg :
              Probability.avg (fun a : LongCodeValue q =>
                (c u * c v) *
                  (longCodePaperRealCoordEval u a * longCodePaperRealCoordEval v a))
                =
              (c u * c v) *
                Probability.avg (fun a : LongCodeValue q =>
                  longCodePaperRealCoordEval u a * longCodePaperRealCoordEval v a) := by
            simpa using
              (Probability.avg_mul_left
                (c u * c v)
                (fun a : LongCodeValue q =>
                  longCodePaperRealCoordEval u a * longCodePaperRealCoordEval v a))
          rw [havg]
          rw [avg_mul_longCodePaperRealCoordEval_eq_ite (q := q) u v]
          split_ifs with huv
          · subst huv
            ring
          · simp
    _ =
    ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          simp

/-- The linear Gaussian `(2, 3, η)` bound on one coordinate holds for every `0 ≤ η ≤ 1/√2`. -/
theorem mooGaussianPaperRealCoordLocalHypercontractive_of_le_inv_sqrt_two
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη0 : 0 ≤ η)
    (hηle : η ≤ 1 / Real.sqrt 2) :
    MooGaussianPaperRealCoordLocalHypercontractive q η := by
  intro c
  let a : Fin (localPaperRealActiveGaussianDim q) → ℝ :=
    fun j => c ((localPaperRealActiveGaussianEquiv q).symm j)
  have hpoint :
      ∀ y : Fin (localPaperRealActiveGaussianDim q) → ℝ,
        longCodePaperRealGaussianLinearCombo (q := q) (fun u => η * c u) y
          =
        η * Gaussian.linearFunctional a y := by
    intro y
    rw [longCodePaperRealGaussianLinearCombo_eq_linearFunctional (q := q) (fun u => η * c u) y]
    unfold a Gaussian.linearFunctional
    calc
      ∑ i : Fin (localPaperRealActiveGaussianDim q), (η * c ((localPaperRealActiveGaussianEquiv q).symm i)) * y i
          = ∑ i : Fin (localPaperRealActiveGaussianDim q), η * (c ((localPaperRealActiveGaussianEquiv q).symm i) * y i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
      _ = η * ∑ i : Fin (localPaperRealActiveGaussianDim q), c ((localPaperRealActiveGaussianEquiv q).symm i) * y i := by
            rw [← Finset.mul_sum]
  have hthird_sqrtTwo :=
    gaussianOUHypercontractiveSqrtTwo_linearFunctional
      (n := localPaperRealActiveGaussianDim q) a
  have hthird_sqrtTwo' :
      Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
        (fun y =>
          |(1 / Real.sqrt 2 : ℝ) * Gaussian.linearFunctional a y| ^ (3 : ℕ))
        ≤
      (Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
        (fun y =>
          (Gaussian.linearFunctional a y) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
    simpa [gaussianNoiseOp_linearFunctional]
      using hthird_sqrtTwo
  have hpoint_le :
      ∀ y : Fin (localPaperRealActiveGaussianDim q) → ℝ,
        |longCodePaperRealGaussianLinearCombo (q := q) (fun u => η * c u) y| ^ (3 : ℕ)
          ≤
        |(1 / Real.sqrt 2 : ℝ) * Gaussian.linearFunctional a y| ^ (3 : ℕ) := by
    intro y
    rw [hpoint y]
    have habs_le :
        |η * Gaussian.linearFunctional a y|
          ≤
        |(1 / Real.sqrt 2 : ℝ) * Gaussian.linearFunctional a y| := by
      have hsqrt_nonneg : 0 ≤ (1 / Real.sqrt 2 : ℝ) := by positivity
      rw [abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg hsqrt_nonneg]
      exact mul_le_mul_of_nonneg_right hηle (abs_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 3
  have hmono :
      Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
        (fun y =>
          |longCodePaperRealGaussianLinearCombo (q := q) (fun u => η * c u) y| ^ (3 : ℕ))
      ≤
      Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
        (fun y =>
          |(1 / Real.sqrt 2 : ℝ) * Gaussian.linearFunctional a y| ^ (3 : ℕ)) := by
    have hleft_int :
        Integrable
          (fun y : Fin (localPaperRealActiveGaussianDim q) → ℝ =>
            |longCodePaperRealGaussianLinearCombo (q := q) (fun u => η * c u) y| ^ (3 : ℕ))
          (Gaussian.gaussianPi (localPaperRealActiveGaussianDim q)) := by
      refine (Gaussian.integrable_abs_linearFunctional_pow_three (η • a)).congr ?_
      filter_upwards with y
      have hsmul :
          Gaussian.linearFunctional (η • a) y = η * Gaussian.linearFunctional a y := by
        change (∑ i : Fin (localPaperRealActiveGaussianDim q), (η • a) i * y i) =
          η * (∑ i : Fin (localPaperRealActiveGaussianDim q), a i * y i)
        simp [Pi.smul_apply, Finset.mul_sum]
        ring_nf
      rw [hsmul]
      rw [hpoint y]
    have hright_int :
        Integrable
          (fun y : Fin (localPaperRealActiveGaussianDim q) → ℝ =>
            |(1 / Real.sqrt 2 : ℝ) * Gaussian.linearFunctional a y| ^ (3 : ℕ))
          (Gaussian.gaussianPi (localPaperRealActiveGaussianDim q)) := by
      refine (Gaussian.integrable_abs_linearFunctional_pow_three
        (((1 / Real.sqrt 2 : ℝ)) • a)).congr ?_
      filter_upwards with y
      have hsmul :
          Gaussian.linearFunctional (((1 / Real.sqrt 2 : ℝ)) • a) y =
            (1 / Real.sqrt 2 : ℝ) * Gaussian.linearFunctional a y := by
        change (∑ i : Fin (localPaperRealActiveGaussianDim q), (((1 / Real.sqrt 2 : ℝ)) • a) i * y i) =
          (1 / Real.sqrt 2 : ℝ) * (∑ i : Fin (localPaperRealActiveGaussianDim q), a i * y i)
        simp [Pi.smul_apply, Finset.mul_sum]
        ring_nf
      rw [hsmul]
    exact gaussianMean_mono_of_integrable
      (localPaperRealActiveGaussianDim q) hleft_int hright_int hpoint_le
  have hmain :
      Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
        (fun y =>
          |longCodePaperRealGaussianLinearCombo (q := q) (fun u => η * c u) y| ^ (3 : ℕ))
        ≤
      (Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
        (fun y =>
          (Gaussian.linearFunctional a y) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
    calc
      Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
        (fun y =>
          |longCodePaperRealGaussianLinearCombo (q := q) (fun u => η * c u) y| ^ (3 : ℕ))
        ≤
      Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
        (fun y =>
          |(1 / Real.sqrt 2 : ℝ) * Gaussian.linearFunctional a y| ^ (3 : ℕ)) := hmono
      _ ≤
      (Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
        (fun y =>
          (Gaussian.linearFunctional a y) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := hthird_sqrtTwo'
  calc
    Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
      (fun y =>
        |longCodePaperRealGaussianLinearCombo (q := q)
          (fun u => η * c u) y| ^ (3 : ℕ))
        ≤
    (Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
      (fun y =>
        (Gaussian.linearFunctional a y) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := hmain
    _ =
    (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
      congr 1
      rw [gaussianMean_sq_linearFunctional (n := localPaperRealActiveGaussianDim q) a]
      unfold a
      exact (Fintype.sum_equiv (localPaperRealActiveGaussianEquiv q)
        (fun u : LongCodePaperRealCoord q => (c u) ^ (2 : ℕ))
        (fun j : Fin (localPaperRealActiveGaussianDim q) =>
          (c ((localPaperRealActiveGaussianEquiv q).symm j)) ^ (2 : ℕ))
        (by
          intro u
          simp)).symm

/-- The linear discrete `(2, 3, η)` bound on one coordinate holds at `η = 1 / (2 q^{1/6})`. -/
theorem mooUniformQaryPaperRealCoordLocalHypercontractive_wolff
    (q : ℕ) [NeZero q] :
    MooUniformQaryPaperRealCoordLocalHypercontractive q (1 / (2 * q ^ (1 / 6 : ℝ))) := by
  intro c
  let η : ℝ := 1 / (2 * q ^ (1 / 6 : ℝ))
  let combo : LongCodeValue q → ℝ := longCodePaperRealCoordLinearCombo (q := q) c
  let B : ℝ := ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast Nat.zero_le q
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hBavg :
      Probability.avg (fun a : LongCodeValue q => (combo a) ^ (2 : ℕ)) = B := by
    simpa [combo, B] using avg_sq_longCodePaperRealCoordLinearCombo_eq_sum_sq (q := q) c
  have hB0 : 0 ≤ B := by
    refine Finset.sum_nonneg ?_
    intro u hu
    positivity
  have hcard :
      (Fintype.card (LongCodeValue q) : ℝ) = q := by
    simp [LongCodeValue]
  have hpoint_sq :
      ∀ a : LongCodeValue q, (combo a) ^ (2 : ℕ) ≤ q * B := by
    intro a
    have hsum_nonneg : ∀ b : LongCodeValue q, 0 ≤ (combo b) ^ (2 : ℕ) := by
      intro b
      positivity
    have hsingle :
        (combo a) ^ (2 : ℕ) ≤ ∑ b : LongCodeValue q, (combo b) ^ (2 : ℕ) := by
      simpa using Finset.single_le_sum (fun b _ => hsum_nonneg b) (Finset.mem_univ a)
    have hcard_ne : (Fintype.card (LongCodeValue q) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hsum_eq :
        (∑ b : LongCodeValue q, (combo b) ^ (2 : ℕ)) = q * B := by
      rw [← hcard, ← hBavg]
      unfold Probability.avg
      field_simp [hcard_ne]
    calc
      (combo a) ^ (2 : ℕ) ≤ ∑ b : LongCodeValue q, (combo b) ^ (2 : ℕ) := hsingle
      _ = q * B := hsum_eq
  have hη0 : 0 ≤ η := by
    unfold η
    positivity
  have hηconst :
      η ^ (3 : ℕ) * Real.sqrt q = 1 / 8 := by
    have hqpow :
        ((q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) = Real.sqrt q := by
      calc
        ((q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ)
            = (q : ℝ) ^ ((1 / 6 : ℝ) * (3 : ℝ)) := by
                simpa [mul_comm] using (Real.rpow_mul_natCast hq0 (1 / 6 : ℝ) 3).symm
        _ = (q : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        _ = Real.sqrt q := by rw [Real.sqrt_eq_rpow]
    unfold η
    rw [← hqpow]
    have hqpow_ne : (q : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := by
      exact (Real.rpow_pos_of_pos hqpos _).ne'
    field_simp [hqpow_ne]
    ring
  have hpoint_cube :
      ∀ a : LongCodeValue q,
        |η * combo a| ^ (3 : ℕ) ≤ η ^ (3 : ℕ) * Real.sqrt (q * B) * (combo a) ^ (2 : ℕ) := by
    intro a
    have hsq_le :
        (combo a) ^ (2 : ℕ) ≤ (Real.sqrt (q * B)) ^ (2 : ℕ) := by
      have hsqrt_sq : (Real.sqrt (q * B)) ^ (2 : ℕ) = q * B := by
        calc
          (Real.sqrt (q * B)) ^ (2 : ℕ) = Real.sqrt (q * B) * Real.sqrt (q * B) := by ring
          _ = q * B := by
                rw [← pow_two, Real.sq_sqrt (show 0 ≤ q * B by positivity)]
      rw [hsqrt_sq]
      exact hpoint_sq a
    have habs_le :
        |combo a| ≤ Real.sqrt (q * B) := by
      have := sq_le_sq.mp hsq_le
      simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using this
    calc
      |η * combo a| ^ (3 : ℕ)
          = η ^ (3 : ℕ) * |combo a| ^ (3 : ℕ) := by
              rw [abs_mul, abs_of_nonneg hη0, mul_pow]
      _ = η ^ (3 : ℕ) * (|combo a| * (combo a) ^ (2 : ℕ)) := by
            rw [show |combo a| ^ (3 : ℕ) = |combo a| * |combo a| ^ (2 : ℕ) by ring]
            rw [sq_abs]
      _ ≤ η ^ (3 : ℕ) * (Real.sqrt (q * B) * (combo a) ^ (2 : ℕ)) := by
            gcongr
      _ = η ^ (3 : ℕ) * Real.sqrt (q * B) * (combo a) ^ (2 : ℕ) := by ring
  calc
    Probability.avg (fun a : LongCodeValue q => |longCodePaperRealCoordLinearCombo (q := q) (fun u => η * c u) a| ^ (3 : ℕ))
        =
    Probability.avg (fun a : LongCodeValue q => |η * combo a| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [longCodePaperRealCoordLinearCombo_smul]
    _ ≤
    Probability.avg (fun a : LongCodeValue q =>
      η ^ (3 : ℕ) * Real.sqrt (q * B) * (combo a) ^ (2 : ℕ)) := by
          exact Slice.avg_le_avg_of_mono fun a _ => hpoint_cube a
    _ =
    η ^ (3 : ℕ) * Real.sqrt (q * B) *
      Probability.avg (fun a : LongCodeValue q => (combo a) ^ (2 : ℕ)) := by
          simpa using
            (Probability.avg_mul_left
              (η ^ (3 : ℕ) * Real.sqrt (q * B))
              (fun a : LongCodeValue q => (combo a) ^ (2 : ℕ)))
    _ = η ^ (3 : ℕ) * Real.sqrt (q * B) * B := by rw [hBavg]
    _ ≤ B ^ (3 / 2 : ℝ) := by
          have hsqrt_mul : Real.sqrt (q * B) = Real.sqrt q * Real.sqrt B := by
            rw [Real.sqrt_mul hq0 B]
          have hBrpow : B ^ (3 / 2 : ℝ) = Real.sqrt B * B := by
            calc
              B ^ (3 / 2 : ℝ) = B ^ ((1 / 2 : ℝ) + 1) := by norm_num
              _ = B ^ (1 / 2 : ℝ) * B ^ (1 : ℝ) := by
                    rw [Real.rpow_add_of_nonneg hB0 (by positivity) (by positivity)]
              _ = Real.sqrt B * B := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
          calc
            η ^ (3 : ℕ) * Real.sqrt (q * B) * B
                = (η ^ (3 : ℕ) * Real.sqrt q) * (Real.sqrt B * B) := by
                    rw [hsqrt_mul]
                    ring
            _ = (1 / 8 : ℝ) * (Real.sqrt B * B) := by rw [hηconst]
            _ ≤ Real.sqrt B * B := by
                    have hnonneg : 0 ≤ Real.sqrt B * B := by positivity
                    nlinarith
            _ = B ^ (3 / 2 : ℝ) := by rw [← hBrpow]
    _ = (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
          simp [B]

lemma avg_longCodePaperRealCoordLinearCombo_eq_zero
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodePaperRealCoordLinearCombo (q := q) c a) = 0 := by
  unfold longCodePaperRealCoordLinearCombo
  rw [← sum_avg_eq_avg_sum
    (f := fun u (a : LongCodeValue q) => c u * longCodePaperRealCoordEval u a)]
  refine Finset.sum_eq_zero ?_
  intro u hu
  rw [Probability.avg_mul_left]
  simp [avg_longCodePaperRealCoordEval_eq_zero (q := q) u]

lemma mooUniformQaryPaperRealCoordLocalHypercontractive_wolff_eighth
    (q : ℕ) [NeZero q]
    (c : LongCodePaperRealCoord q → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealCoordLinearCombo (q := q)
        (fun u => (1 / (2 * q ^ (1 / 6 : ℝ))) * c u) a| ^ (3 : ℕ))
      ≤
    (1 / 8 : ℝ) * (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
  let η : ℝ := 1 / (2 * q ^ (1 / 6 : ℝ))
  let combo : LongCodeValue q → ℝ := longCodePaperRealCoordLinearCombo (q := q) c
  let B : ℝ := ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast Nat.zero_le q
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hBavg :
      Probability.avg (fun a : LongCodeValue q => (combo a) ^ (2 : ℕ)) = B := by
    simpa [combo, B] using avg_sq_longCodePaperRealCoordLinearCombo_eq_sum_sq (q := q) c
  have hB0 : 0 ≤ B := by
    refine Finset.sum_nonneg ?_
    intro u hu
    positivity
  have hcard :
      (Fintype.card (LongCodeValue q) : ℝ) = q := by
    simp [LongCodeValue]
  have hpoint_sq :
      ∀ a : LongCodeValue q, (combo a) ^ (2 : ℕ) ≤ q * B := by
    intro a
    have hsum_nonneg : ∀ b : LongCodeValue q, 0 ≤ (combo b) ^ (2 : ℕ) := by
      intro b
      positivity
    have hsingle :
        (combo a) ^ (2 : ℕ) ≤ ∑ b : LongCodeValue q, (combo b) ^ (2 : ℕ) := by
      simpa using Finset.single_le_sum (fun b _ => hsum_nonneg b) (Finset.mem_univ a)
    have hcard_ne : (Fintype.card (LongCodeValue q) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hsum_eq :
        (∑ b : LongCodeValue q, (combo b) ^ (2 : ℕ)) = q * B := by
      rw [← hcard, ← hBavg]
      unfold Probability.avg
      field_simp [hcard_ne]
    calc
      (combo a) ^ (2 : ℕ) ≤ ∑ b : LongCodeValue q, (combo b) ^ (2 : ℕ) := hsingle
      _ = q * B := hsum_eq
  have hη0 : 0 ≤ η := by
    unfold η
    positivity
  have hηconst :
      η ^ (3 : ℕ) * Real.sqrt q = 1 / 8 := by
    have hqpow :
        ((q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) = Real.sqrt q := by
      calc
        ((q : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ)
            = (q : ℝ) ^ ((1 / 6 : ℝ) * (3 : ℝ)) := by
                simpa [mul_comm] using (Real.rpow_mul_natCast hq0 (1 / 6 : ℝ) 3).symm
        _ = (q : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        _ = Real.sqrt q := by rw [Real.sqrt_eq_rpow]
    unfold η
    rw [← hqpow]
    have hqpow_ne : (q : ℝ) ^ (1 / 6 : ℝ) ≠ 0 := by
      exact (Real.rpow_pos_of_pos hqpos _).ne'
    field_simp [hqpow_ne]
    ring
  have hpoint_cube :
      ∀ a : LongCodeValue q,
        |η * combo a| ^ (3 : ℕ) ≤ η ^ (3 : ℕ) * Real.sqrt (q * B) * (combo a) ^ (2 : ℕ) := by
    intro a
    have hsq_le :
        (combo a) ^ (2 : ℕ) ≤ (Real.sqrt (q * B)) ^ (2 : ℕ) := by
      have hsqrt_sq : (Real.sqrt (q * B)) ^ (2 : ℕ) = q * B := by
        calc
          (Real.sqrt (q * B)) ^ (2 : ℕ) = Real.sqrt (q * B) * Real.sqrt (q * B) := by ring
          _ = q * B := by
                rw [← pow_two, Real.sq_sqrt (show 0 ≤ q * B by positivity)]
      rw [hsqrt_sq]
      exact hpoint_sq a
    have habs_le :
        |combo a| ≤ Real.sqrt (q * B) := by
      have := sq_le_sq.mp hsq_le
      simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using this
    calc
      |η * combo a| ^ (3 : ℕ)
          = η ^ (3 : ℕ) * |combo a| ^ (3 : ℕ) := by
              rw [abs_mul, abs_of_nonneg hη0, mul_pow]
      _ = η ^ (3 : ℕ) * (|combo a| * (combo a) ^ (2 : ℕ)) := by
            rw [show |combo a| ^ (3 : ℕ) = |combo a| * |combo a| ^ (2 : ℕ) by ring]
            rw [sq_abs]
      _ ≤ η ^ (3 : ℕ) * (Real.sqrt (q * B) * (combo a) ^ (2 : ℕ)) := by
            gcongr
      _ = η ^ (3 : ℕ) * Real.sqrt (q * B) * (combo a) ^ (2 : ℕ) := by ring
  have hBrpow : B ^ (3 / 2 : ℝ) = Real.sqrt B * B := by
    calc
      B ^ (3 / 2 : ℝ) = B ^ ((1 / 2 : ℝ) + 1) := by norm_num
      _ = B ^ (1 / 2 : ℝ) * B ^ (1 : ℝ) := by
            rw [Real.rpow_add_of_nonneg hB0 (by positivity) (by positivity)]
      _ = Real.sqrt B * B := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
  calc
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealCoordLinearCombo (q := q) (fun u => η * c u) a| ^ (3 : ℕ))
        =
    Probability.avg (fun a : LongCodeValue q => |η * combo a| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [longCodePaperRealCoordLinearCombo_smul]
    _ ≤
    Probability.avg (fun a : LongCodeValue q =>
      η ^ (3 : ℕ) * Real.sqrt (q * B) * (combo a) ^ (2 : ℕ)) := by
          exact Slice.avg_le_avg_of_mono fun a _ => hpoint_cube a
    _ =
    η ^ (3 : ℕ) * Real.sqrt (q * B) *
      Probability.avg (fun a : LongCodeValue q => (combo a) ^ (2 : ℕ)) := by
          simpa using
            (Probability.avg_mul_left
              (η ^ (3 : ℕ) * Real.sqrt (q * B))
              (fun a : LongCodeValue q => (combo a) ^ (2 : ℕ)))
    _ = η ^ (3 : ℕ) * Real.sqrt (q * B) * B := by rw [hBavg]
    _ = (1 / 8 : ℝ) * B ^ (3 / 2 : ℝ) := by
          calc
            η ^ (3 : ℕ) * Real.sqrt (q * B) * B
                = (η ^ (3 : ℕ) * Real.sqrt q) * (Real.sqrt B * B) := by
                    rw [Real.sqrt_mul hq0 B]
                    ring
            _ = (1 / 8 : ℝ) * (Real.sqrt B * B) := by rw [hηconst]
            _ = (1 / 8 : ℝ) * B ^ (3 / 2 : ℝ) := by rw [← hBrpow]

lemma hermiteNormalizedMulti_zero_eq_one
    {n : ℕ} (z : Fin n → ℝ) :
    hermiteNormalizedMulti (n := n) (0 : Fin n → ℕ) z = 1 := by
  simp [hermiteNormalizedMulti, hermiteMulti_zero]

lemma hermiteNormalizedMulti_unitMultiIndex_eq_apply
    {n : ℕ} (j : Fin n) (z : Fin n → ℝ) :
    hermiteNormalizedMulti (n := n) (unitMultiIndex (n := n) j) z = z j := by
  have hden :
      ∏ i : Fin n, Real.sqrt (((unitMultiIndex (n := n) j) i).factorial : ℝ) = 1 := by
    have hsqrt :
        ∀ i : Fin n, Real.sqrt (((unitMultiIndex (n := n) j) i).factorial : ℝ) = 1 := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp [unitMultiIndex]
      · simp [unitMultiIndex, Ne.symm hij]
    simp [hsqrt]
  rw [hermiteNormalizedMulti, hermiteMulti_unitMultiIndex, hden]
  simp

/-- The affine Gaussian `(2, 3, η)` bound on one coordinate holds for every `0 ≤ η ≤ 1/√2`. -/
theorem mooGaussianPaperRealCoordLocalAffineHypercontractive_of_le_inv_sqrt_two
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη0 : 0 ≤ η)
    (hηle : η ≤ 1 / Real.sqrt 2) :
    MooGaussianPaperRealCoordLocalAffineHypercontractive q η := by
  intro a0 c
  let n := localPaperRealActiveGaussianDim q
  let a : Fin n → ℝ := fun j => c ((localPaperRealActiveGaussianEquiv q).symm j)
  let α : Option (Fin n) → Fin n → ℕ := fun
    | none => 0
    | some j => unitMultiIndex (n := n) j
  let coeff : Option (Fin n) → ℝ := fun
    | none => a0
    | some j => Real.sqrt 2 * η * a j
  have hρ :
      0 ≤ (1 / Real.sqrt 2 : ℝ) ∧ (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
    constructor
    · positivity
    · have hsqrt2_pos : 0 < Real.sqrt 2 := by
        exact Real.sqrt_pos.2 (by positivity)
      have hsqrt2_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
      field_simp [hsqrt2_pos.ne']
      nlinarith
  have hnoise_repr :
      ∀ y : Fin n → ℝ,
        gaussianNoiseOp n (1 / Real.sqrt 2)
          (mooFiniteHermiteSum (n := n) (Finset.univ : Finset (Option (Fin n))) α coeff) y
          =
        longCodePaperRealGaussianAffineCombo (q := q) a0 (fun u => η * c u) y := by
    intro y
    rw [← noiseOp_eq_gaussianNoiseOp (n := n) (ρ := (1 / Real.sqrt 2 : ℝ))
      (f := mooFiniteHermiteSum (n := n) (Finset.univ : Finset (Option (Fin n))) α coeff)]
    rw [noiseOp_mooFiniteHermiteSum (n := n) (ι := Option (Fin n))
      (ρ := (1 / Real.sqrt 2 : ℝ)) hρ (Finset.univ : Finset (Option (Fin n))) α coeff y]
    have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    simp [mooFiniteHermiteSum, α, coeff, longCodePaperRealGaussianAffineCombo,
      hermiteNormalizedMulti_zero_eq_one, hermiteNormalizedMulti_unitMultiIndex_eq_apply,
      multiDegree_zero, multiDegree_unitMultiIndex, a, hsqrt2_ne, mul_assoc, mul_left_comm,
      mul_comm]
    calc
      ∑ x : Fin n, η * (y x * c ((localPaperRealActiveGaussianEquiv q).symm x))
          =
      ∑ u : LongCodePaperRealCoord q, η * (y ((localPaperRealActiveGaussianEquiv q) u) * c u) := by
            exact (Fintype.sum_equiv (localPaperRealActiveGaussianEquiv q)
              (fun u : LongCodePaperRealCoord q =>
                η * (y ((localPaperRealActiveGaussianEquiv q) u) * c u))
              (fun x : Fin n =>
                η * (y x * c ((localPaperRealActiveGaussianEquiv q).symm x)))
              (by
                intro u
                simp)).symm
      _ = ∑ u : LongCodePaperRealCoord q, η * c u * y ((localPaperRealActiveGaussianEquiv q) u) := by
            refine Fintype.sum_congr _ _ ?_
            intro u
            ring
  have hmain :=
    mooGaussianOUHypercontractiveSqrtTwo_mooFiniteHermiteSum
      (n := n) (s := (Finset.univ : Finset (Option (Fin n)))) α coeff
  have hsq_hinj :
      Set.InjOn α (↑(Finset.univ : Finset (Option (Fin n))) : Set (Option (Fin n))) := by
    intro i _ j _ hij
    cases i with
    | none =>
        cases j with
        | none =>
            rfl
        | some j =>
            exfalso
            have h := congrArg (fun f : Fin n → ℕ => f j) hij
            simp [α, unitMultiIndex] at h
    | some i =>
        cases j with
        | none =>
            exfalso
            have h := congrArg (fun f : Fin n → ℕ => f i) hij
            simp [α, unitMultiIndex] at h
        | some j =>
            exact congrArg some ((Gaussian.Hermite.unitMultiIndex_injective n) hij)
  have hsq :
      Gaussian.gaussianMean n
        (fun y =>
          (mooFiniteHermiteSum (n := n) (Finset.univ : Finset (Option (Fin n))) α coeff y) ^ (2 : ℕ))
        =
      a0 ^ (2 : ℕ) + ∑ j : Fin n, (Real.sqrt 2 * η * a j) ^ (2 : ℕ) := by
    rw [gaussianMean_sq_mooFiniteHermiteSum
      (n := n) (s := (Finset.univ : Finset (Option (Fin n)))) α coeff hsq_hinj]
    simp [coeff]
  have hsumsq_eq :
      ∑ j : Fin n, (a j) ^ (2 : ℕ) =
      ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
    symm
    exact Fintype.sum_equiv (localPaperRealActiveGaussianEquiv q)
      (fun u : LongCodePaperRealCoord q => (c u) ^ (2 : ℕ))
      (fun j : Fin n => (a j) ^ (2 : ℕ))
      (by
        intro u
        simp [a, n])
  have hscale_sq : (Real.sqrt 2 * η) ^ (2 : ℕ) ≤ 1 := by
    have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := by
      positivity
    have hsqrt2_pos : 0 < Real.sqrt 2 := by
      positivity
    have hscale_le : Real.sqrt 2 * η ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hηle hsqrt2_nonneg
      have hright : Real.sqrt 2 * (1 / Real.sqrt 2 : ℝ) = 1 := by
        field_simp [hsqrt2_pos.ne']
      simpa [hright] using hm
    have hscale_nonneg : 0 ≤ Real.sqrt 2 * η := by
      positivity
    nlinarith
  have hsum_le :
      ∑ j : Fin n, (Real.sqrt 2 * η * a j) ^ (2 : ℕ)
        ≤
      ∑ j : Fin n, (a j) ^ (2 : ℕ) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    calc
      (Real.sqrt 2 * η * a j) ^ (2 : ℕ)
          = (Real.sqrt 2 * η) ^ (2 : ℕ) * (a j) ^ (2 : ℕ) := by ring
      _ ≤ 1 * (a j) ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_right hscale_sq (by positivity)
      _ = (a j) ^ (2 : ℕ) := by ring
  have hrpow_le :
      (a0 ^ (2 : ℕ) + ∑ j : Fin n, (Real.sqrt 2 * η * a j) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)
        ≤
      (a0 ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
    refine Real.rpow_le_rpow ?_ ?_ (by positivity)
    · positivity
    · rw [← hsumsq_eq]
      gcongr
  calc
    Gaussian.gaussianMean n
      (fun y =>
        |longCodePaperRealGaussianAffineCombo (q := q) a0 (fun u => η * c u) y| ^ (3 : ℕ))
        =
    Gaussian.gaussianMean n
      (fun y =>
        |gaussianNoiseOp n (1 / Real.sqrt 2)
          (mooFiniteHermiteSum (n := n) (Finset.univ : Finset (Option (Fin n))) α coeff) y| ^
            (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro y
          rw [hnoise_repr y]
    _ ≤
    (Gaussian.gaussianMean n
      (fun y =>
        (mooFiniteHermiteSum (n := n) (Finset.univ : Finset (Option (Fin n))) α coeff y) ^ (2 : ℕ)))
        ^ (3 / 2 : ℝ) := hmain
    _ =
    (a0 ^ (2 : ℕ) + ∑ j : Fin n, (Real.sqrt 2 * η * a j) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
          rw [hsq]
    _ ≤
    (a0 ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := hrpow_le

/-- The affine discrete `(2, 3, η)` bound on one coordinate holds at `η = 1 / (2 q^{1/6})`. -/
theorem mooUniformQaryPaperRealCoordLocalAffineHypercontractive_wolff
    (q : ℕ) [NeZero q] :
    MooUniformQaryPaperRealCoordLocalAffineHypercontractive q (1 / (2 * q ^ (1 / 6 : ℝ))) := by
  intro a0 c
  let η : ℝ := 1 / (2 * q ^ (1 / 6 : ℝ))
  have hηsq_quarter : η ^ (2 : ℕ) ≤ 1 / 4 := by
    have hq1 : (1 : ℝ) ≤ q := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
    have hpow : 1 ≤ (q : ℝ) ^ (1 / 6 : ℝ) := by
      exact Real.one_le_rpow hq1 (by positivity)
    unfold η
    have hhalf : 1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ)) ≤ (1 / 2 : ℝ) := by
      have hden : 2 ≤ 2 * (q : ℝ) ^ (1 / 6 : ℝ) := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hden
    have hη0 : 0 ≤ 1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ)) := by
      positivity
    have hsq :
        (1 / (2 * (q : ℝ) ^ (1 / 6 : ℝ))) ^ (2 : ℕ) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) := by
      nlinarith [hη0, hhalf]
    nlinarith [hsq]
  have hnonneg_case :
      ∀ c0 : LongCodePaperRealCoord q → ℝ, ∀ a : ℝ, 0 ≤ a →
        Probability.avg (fun x : LongCodeValue q =>
          |longCodePaperRealCoordAffineCombo (q := q) a (fun u => η * c0 u) x| ^ (3 : ℕ))
          ≤
        (a ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (c0 u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
    intro c0 a ha
    let combo : LongCodeValue q → ℝ := longCodePaperRealCoordLinearCombo (q := q) c0
    let B : ℝ := ∑ u : LongCodePaperRealCoord q, (c0 u) ^ (2 : ℕ)
    have hB0 : 0 ≤ B := by
      refine Finset.sum_nonneg ?_
      intro u hu
      positivity
    have hmean0 :
        Probability.avg (fun x : LongCodeValue q => η * combo x) = 0 := by
      rw [Probability.avg_mul_left, avg_longCodePaperRealCoordLinearCombo_eq_zero (q := q) c0]
      simp
    have hsq :
        Probability.avg (fun x : LongCodeValue q => (η * combo x) ^ (2 : ℕ)) = η ^ (2 : ℕ) * B := by
      calc
        Probability.avg (fun x : LongCodeValue q => (η * combo x) ^ (2 : ℕ))
            =
        Probability.avg (fun x : LongCodeValue q => η ^ (2 : ℕ) * (combo x) ^ (2 : ℕ)) := by
              refine Probability.avg_eq_of_const ?_
              intro x
              ring
        _ = η ^ (2 : ℕ) * B := by
              simpa [B] using
                (Probability.avg_mul_left (f := fun x : LongCodeValue q => (combo x) ^ (2 : ℕ))
                  (c := η ^ (2 : ℕ))).trans
                (by
                  rw [avg_sq_longCodePaperRealCoordLinearCombo_eq_sum_sq (q := q) c0])
    have hcubic :
        Probability.avg (fun x : LongCodeValue q => |η * combo x| ^ (3 : ℕ))
          ≤
        (1 / 8 : ℝ) * B ^ (3 / 2 : ℝ) := by
      have hrew :
          Probability.avg (fun x : LongCodeValue q =>
            |longCodePaperRealCoordLinearCombo (q := q) (fun u => η * c0 u) x| ^ (3 : ℕ))
            =
          Probability.avg (fun x : LongCodeValue q => |η * combo x| ^ (3 : ℕ)) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        rw [longCodePaperRealCoordLinearCombo_smul]
      have hcubic' := mooUniformQaryPaperRealCoordLocalHypercontractive_wolff_eighth (q := q) c0
      rw [hrew] at hcubic'
      simpa [η, combo, B] using hcubic'
    have hpoint :
        ∀ x : LongCodeValue q,
          |longCodePaperRealCoordAffineCombo (q := q) a (fun u => η * c0 u) x| ^ (3 : ℕ)
            ≤
          a ^ (3 : ℕ) + 3 * a ^ (2 : ℕ) * (η * combo x) +
            3 * a * (η * combo x) ^ (2 : ℕ) + |η * combo x| ^ (3 : ℕ) := by
      intro x
      simpa [longCodePaperRealCoordAffineCombo_smul, combo] using
        abs_add_cube_le_nonneg (a := a) (z := η * combo x) ha
    calc
      Probability.avg (fun x : LongCodeValue q =>
        |longCodePaperRealCoordAffineCombo (q := q) a (fun u => η * c0 u) x| ^ (3 : ℕ))
          ≤
      Probability.avg (fun x : LongCodeValue q =>
        a ^ (3 : ℕ) + 3 * a ^ (2 : ℕ) * (η * combo x) +
          3 * a * (η * combo x) ^ (2 : ℕ) + |η * combo x| ^ (3 : ℕ)) := by
            exact Slice.avg_le_avg_of_mono fun x _ => hpoint x
      _ =
      a ^ (3 : ℕ) + 3 * a * (η ^ (2 : ℕ) * B) +
        Probability.avg (fun x : LongCodeValue q => |η * combo x| ^ (3 : ℕ)) := by
            rw [Probability.avg_add, Probability.avg_add, Probability.avg_add]
            rw [Probability.avg_const]
            rw [Probability.avg_mul_left, hmean0]
            rw [Probability.avg_mul_left, hsq]
            ring_nf
      _ ≤ a ^ (3 : ℕ) + (3 / 4 : ℝ) * a * B + (1 / 8 : ℝ) * B ^ (3 / 2 : ℝ) := by
            have hsquare_term : 3 * a * (η ^ (2 : ℕ) * B) ≤ (3 / 4 : ℝ) * a * B := by
              have hηsqB : η ^ (2 : ℕ) * B ≤ (1 / 4 : ℝ) * B := by
                gcongr
              nlinarith [ha, hηsqB]
            nlinarith [hsquare_term, hcubic]
      _ ≤ (a ^ (2 : ℕ) + B) ^ (3 / 2 : ℝ) := affine_local_target_of_quarter_and_eighth ha hB0
  by_cases ha0 : 0 ≤ a0
  · simpa [η] using hnonneg_case c a0 ha0
  · have hna0 : 0 ≤ -a0 := by linarith
    have hneg_eq :
        Probability.avg (fun x : LongCodeValue q =>
          |longCodePaperRealCoordAffineCombo (q := q) a0 (fun u => η * c u) x| ^ (3 : ℕ))
          =
        Probability.avg (fun x : LongCodeValue q =>
          |longCodePaperRealCoordAffineCombo (q := q) (-a0) (fun u => η * (-c u)) x| ^ (3 : ℕ)) := by
            refine Probability.avg_eq_of_const ?_
            intro x
            have hpoint_neg :
                longCodePaperRealCoordAffineCombo (q := q) (-a0) (fun u => η * (-c u)) x
                  =
                -longCodePaperRealCoordAffineCombo (q := q) a0 (fun u => η * c u) x := by
                  simp [longCodePaperRealCoordAffineCombo, longCodePaperRealCoordLinearCombo,
                    Finset.sum_neg_distrib, mul_comm, mul_left_comm]
                  ring
            rw [hpoint_neg, abs_neg]
    rw [hneg_eq]
    simpa [η] using hnonneg_case (fun u => -c u) (-a0) hna0

end

end
end UniqueGames
