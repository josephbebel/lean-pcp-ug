import UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.ComplexSqMass
import ForMathlib.MeasureTheory.NormSqLpThreeHalves
import UniqueGames.LongCodeMOO.Coordinates.Active.ComplexSqMass

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.ComplexAffine

Exact local reduction of the sharp complex cubic surface to a complex affine theorem on the
corrected real basis.

The active character sum is rewritten as a complex affine function on the corrected real
orthonormal basis.  Its exact square mass agrees with the complex active square mass from
`LongCodeFiniteSupportNoisyCubeLocalComplexSqMassReduction`, avoiding the false split-budget
moment premise.

This file performs that reduction:

* define the complex affine model on `LongCodePaperRealCoord q`;
* prove the exact discrete square identities needed for the sharp mass;
* derive the active cubic bound from complex affine hypercontractivity and prove its Wolff
  specialization.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

lemma memLp_three_of_fintype_bound
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → ℂ)
    (hf : Measurable f) :
    MeasureTheory.MemLp f 3 μ := by
  refine MeasureTheory.MemLp.of_bound hf.aestronglyMeasurable (∑ a, ‖f a‖) ?_
  filter_upwards with a
  have hle :
      ‖f a‖ ≤ ∑ b : α, ‖f b‖ := by
    simpa using
      (Finset.single_le_sum
        (fun b _ => norm_nonneg (f b))
        (Finset.mem_univ a) :
        ‖f a‖ ≤ ∑ b ∈ (Finset.univ : Finset α), ‖f b‖)
  exact hle

/-- Complex linear combination on the corrected real basis. -/
def longCodePaperRealCoordComplexLinearCombo
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℂ) :
    LongCodeValue q → ℂ :=
  fun a =>
    ∑ u : LongCodePaperRealCoord q, c u * (longCodePaperRealCoordEval u a : ℂ)

/-- Complex affine combination on the corrected real basis. -/
def longCodePaperRealCoordComplexAffineCombo
    {q : ℕ} [NeZero q]
    (a0 : ℂ)
    (c : LongCodePaperRealCoord q → ℂ) :
    LongCodeValue q → ℂ :=
  fun a => a0 + longCodePaperRealCoordComplexLinearCombo (q := q) c a

lemma longCodePaperRealCoordComplexLinearCombo_re
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℂ)
    (a : LongCodeValue q) :
    Complex.re (longCodePaperRealCoordComplexLinearCombo (q := q) c a) =
      longCodePaperRealCoordLinearCombo (q := q) (fun u => Complex.re (c u)) a := by
  unfold longCodePaperRealCoordComplexLinearCombo longCodePaperRealCoordLinearCombo
  rw [Complex.map_sum]
  refine Finset.sum_congr rfl ?_
  intro u hu
  simp [Complex.mul_re]

lemma longCodePaperRealCoordComplexLinearCombo_im
    {q : ℕ} [NeZero q]
    (c : LongCodePaperRealCoord q → ℂ)
    (a : LongCodeValue q) :
    Complex.im (longCodePaperRealCoordComplexLinearCombo (q := q) c a) =
      longCodePaperRealCoordLinearCombo (q := q) (fun u => Complex.im (c u)) a := by
  simp [longCodePaperRealCoordComplexLinearCombo, longCodePaperRealCoordLinearCombo,
    Complex.mul_im]

lemma longCodePaperRealCoordComplexAffineCombo_re
    {q : ℕ} [NeZero q]
    (a0 : ℂ)
    (c : LongCodePaperRealCoord q → ℂ)
    (a : LongCodeValue q) :
    Complex.re (longCodePaperRealCoordComplexAffineCombo (q := q) a0 c a) =
      longCodePaperRealCoordAffineCombo (q := q) (Complex.re a0) (fun u => Complex.re (c u)) a := by
  simp [longCodePaperRealCoordComplexAffineCombo, longCodePaperRealCoordAffineCombo,
    longCodePaperRealCoordComplexLinearCombo_re]

lemma longCodePaperRealCoordComplexAffineCombo_im
    {q : ℕ} [NeZero q]
    (a0 : ℂ)
    (c : LongCodePaperRealCoord q → ℂ)
    (a : LongCodeValue q) :
    Complex.im (longCodePaperRealCoordComplexAffineCombo (q := q) a0 c a) =
      longCodePaperRealCoordAffineCombo (q := q) (Complex.im a0) (fun u => Complex.im (c u)) a := by
  simp [longCodePaperRealCoordComplexAffineCombo, longCodePaperRealCoordAffineCombo,
    longCodePaperRealCoordComplexLinearCombo_im]

lemma longCodePaperRealCoordComplexLinearCombo_smul
    {q : ℕ} [NeZero q]
    (η : ℂ)
    (c : LongCodePaperRealCoord q → ℂ)
    (a : LongCodeValue q) :
    longCodePaperRealCoordComplexLinearCombo (q := q) (fun u => η * c u) a =
      η * longCodePaperRealCoordComplexLinearCombo (q := q) c a := by
  unfold longCodePaperRealCoordComplexLinearCombo
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro u hu
  ring

/-- Exact complex coefficient family on the corrected real basis coming from the real-part
expansion of `A` and of its `(-I)`-twist. -/
def longCodePaperRealActiveScaledComplexCoeff
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    LongCodePaperRealCoord q → ℂ :=
  fun u =>
    ((longCodePaperRealActiveScaledCoeff (q := q) η A u : ℝ) : ℂ) +
      Complex.I *
        ((longCodePaperRealActiveScaledCoeff (q := q) η
          (longCodeActiveCoeffImTwist (q := q) A) u : ℝ) : ℂ)

lemma longCodePaperRealActiveScaledComplexCoeff_re
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ)
    (u : LongCodePaperRealCoord q) :
    Complex.re (longCodePaperRealActiveScaledComplexCoeff (q := q) η A u) =
      longCodePaperRealActiveScaledCoeff (q := q) η A u := by
  simp [longCodePaperRealActiveScaledComplexCoeff]

lemma longCodePaperRealActiveScaledComplexCoeff_im
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ)
    (u : LongCodePaperRealCoord q) :
    Complex.im (longCodePaperRealActiveScaledComplexCoeff (q := q) η A u) =
      longCodePaperRealActiveScaledCoeff (q := q) η
        (longCodeActiveCoeffImTwist (q := q) A) u := by
  simp [longCodePaperRealActiveScaledComplexCoeff]

lemma longCodePaperRealActiveComplexBase_eq
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ) :
    ((longCodePaperRealActiveBase (q := q) A : ℝ) : ℂ) +
        Complex.I * ((longCodePaperRealActiveBase (q := q)
          (longCodeActiveCoeffImTwist (q := q) A) : ℝ) : ℂ)
      =
    A 0 := by
  apply Complex.ext
  · simp [longCodePaperRealActiveBase]
  · simp [longCodePaperRealActiveBase, longCodeActiveCoeffImTwist]

lemma longCodeActiveCoeffImTwist_unscaled
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    longCodeActiveCoeffImTwist (q := q) (longCodePaperRealActiveUnscaled (q := q) η A)
      =
    longCodePaperRealActiveUnscaled (q := q) η
      (longCodeActiveCoeffImTwist (q := q) A) := by
  funext b
  by_cases hb : b = 0
  · simp [longCodeActiveCoeffImTwist, longCodePaperRealActiveUnscaled, hb]
  · simp [longCodeActiveCoeffImTwist, longCodePaperRealActiveUnscaled, hb,
      mul_assoc, mul_comm]

theorem re_sum_mul_longCodeValueChar_unscaled_eq_scaledAffine
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ)
    (a : LongCodeValue q) :
    Complex.re
      (∑ b : LongCodeValue q,
        longCodePaperRealActiveUnscaled (q := q) η A b * ZMod.stdAddChar (N := q) (b * a))
      =
    longCodePaperRealCoordAffineCombo (q := q)
      (longCodePaperRealActiveBase (q := q) A)
      (longCodePaperRealActiveScaledCoeff (q := q) η A)
      a := by
  simpa [longCodePaperRealActiveBase_unscaled, longCodePaperRealActiveCoeff_unscaled] using
    re_sum_mul_longCodeValueChar_eq_affine
      (q := q) (longCodePaperRealActiveUnscaled (q := q) η A) a

lemma avg_sq_longCodePaperRealCoordAffineCombo_eq_sq_add_sum_sq
    {q : ℕ} [NeZero q]
    (a0 : ℝ)
    (c : LongCodePaperRealCoord q → ℝ) :
    Probability.avg
      (fun a : LongCodeValue q =>
        (longCodePaperRealCoordAffineCombo (q := q) a0 c a) ^ (2 : ℕ))
      =
    a0 ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
  let lin : LongCodeValue q → ℝ := longCodePaperRealCoordLinearCombo (q := q) c
  have hlin0 : Probability.avg lin = 0 := by
    simpa [lin] using avg_longCodePaperRealCoordLinearCombo_eq_zero (q := q) c
  have hsq :
      Probability.avg (fun a : LongCodeValue q => (lin a) ^ (2 : ℕ))
        =
      ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
    simpa [lin] using avg_sq_longCodePaperRealCoordLinearCombo_eq_sum_sq (q := q) c
  calc
    Probability.avg
      (fun a : LongCodeValue q =>
        (longCodePaperRealCoordAffineCombo (q := q) a0 c a) ^ (2 : ℕ))
      =
    Probability.avg
      (fun a : LongCodeValue q =>
        a0 ^ (2 : ℕ) + lin a * (2 * a0) + (lin a) ^ (2 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          simp [longCodePaperRealCoordAffineCombo, lin, pow_two]
          ring
    _ =
    Probability.avg (fun _ : LongCodeValue q => a0 ^ (2 : ℕ)) +
      (Probability.avg (fun a : LongCodeValue q => lin a * (2 * a0)) +
        Probability.avg (fun a : LongCodeValue q => (lin a) ^ (2 : ℕ))) := by
          rw [Probability.avg_add, Probability.avg_add]
          ring
    _ =
    a0 ^ (2 : ℕ) + 0 + ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
          have hmul :
              Probability.avg (fun a : LongCodeValue q => lin a * (2 * a0)) = 0 := by
            calc
              Probability.avg (fun a : LongCodeValue q => lin a * (2 * a0))
                =
              Probability.avg (fun a : LongCodeValue q => (2 * a0) * lin a) := by
                  refine Probability.avg_eq_of_const ?_
                  intro a
                  ring
              _ = (2 * a0) * Probability.avg lin := by
                  rw [Probability.avg_mul_left]
              _ = 0 := by
                  rw [hlin0]
                  ring
          rw [Probability.avg_const, hmul, hsq]
          ring
    _ = a0 ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
          ring

theorem avg_sq_re_sum_mul_longCodeValueChar_unscaled_eq_scaledSqMass
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    Probability.avg
      (fun a : LongCodeValue q =>
        (Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
      =
    longCodePaperRealActiveScaledSqMass (q := q) η A := by
  calc
    Probability.avg
      (fun a : LongCodeValue q =>
        (Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
      =
    Probability.avg
      (fun a : LongCodeValue q =>
        (longCodePaperRealCoordAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A)
          a) ^ (2 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [re_sum_mul_longCodeValueChar_unscaled_eq_scaledAffine (q := q) η A a]
    _ =
    (longCodePaperRealActiveBase (q := q) A) ^ (2 : ℕ) +
      ∑ u : LongCodePaperRealCoord q,
        (longCodePaperRealActiveScaledCoeff (q := q) η A u) ^ (2 : ℕ) := by
          exact avg_sq_longCodePaperRealCoordAffineCombo_eq_sq_add_sum_sq (q := q) _ _
    _ = longCodePaperRealActiveScaledSqMass (q := q) η A := by
          rfl

theorem avg_sq_im_sum_mul_longCodeValueChar_unscaled_eq_scaledSqMass_twist
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    Probability.avg
      (fun a : LongCodeValue q =>
        (Complex.im
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
      =
    longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodeActiveCoeffImTwist (q := q) A) := by
  calc
    Probability.avg
      (fun a : LongCodeValue q =>
        (Complex.im
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
      =
    Probability.avg
      (fun a : LongCodeValue q =>
        (Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η
              (longCodeActiveCoeffImTwist (q := q) A) b *
                ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [← complex_re_negI_mul]
          rw [← sum_mul_longCodeValueChar_imTwist_eq_negI_mul
            (q := q) (longCodePaperRealActiveUnscaled (q := q) η A) a]
          simp [longCodeActiveCoeffImTwist_unscaled]
    _ =
    longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodeActiveCoeffImTwist (q := q) A) := by
          exact avg_sq_re_sum_mul_longCodeValueChar_unscaled_eq_scaledSqMass
            (q := q) η (longCodeActiveCoeffImTwist (q := q) A)

theorem sum_normSq_longCodePaperRealActiveUnscaled_eq_complexScaledSqMass
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    ∑ b : LongCodeValue q,
      Complex.normSq (longCodePaperRealActiveUnscaled (q := q) η A b)
      =
    longCodeActiveComplexScaledSqMass (q := q) η A := by
  classical
  calc
    ∑ b : LongCodeValue q,
      Complex.normSq (longCodePaperRealActiveUnscaled (q := q) η A b)
      =
    Complex.normSq (longCodePaperRealActiveUnscaled (q := q) η A 0) +
      ∑ b : {b : LongCodeValue q // b ≠ 0},
        Complex.normSq (longCodePaperRealActiveUnscaled (q := q) η A b) := by
          rw [Fintype.sum_eq_add_sum_subtype_ne
            (f := fun b : LongCodeValue q =>
              Complex.normSq (longCodePaperRealActiveUnscaled (q := q) η A b))
            (a := (0 : LongCodeValue q))]
    _ =
    Complex.normSq (A 0) +
      ∑ b : {b : LongCodeValue q // b ≠ 0},
        ((η⁻¹ : ℝ) ^ (2 : ℕ)) * Complex.normSq (A b) := by
          congr 1
          · simp [longCodePaperRealActiveUnscaled]
          refine Finset.sum_congr rfl ?_
          intro b hb
          simp [longCodePaperRealActiveUnscaled, b.2, Complex.normSq, pow_two]
          ring
    _ = longCodeActiveComplexScaledSqMass (q := q) η A := by
          rfl

theorem longCodePaperRealActiveScaledSqMass_add_twist_eq_complexScaledSqMass
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    longCodePaperRealActiveScaledSqMass (q := q) η A +
        longCodePaperRealActiveScaledSqMass (q := q) η
          (longCodeActiveCoeffImTwist (q := q) A)
      =
    longCodeActiveComplexScaledSqMass (q := q) η A := by
  let Aη : LongCodeValue q → ℂ := longCodePaperRealActiveUnscaled (q := q) η A
  have hre :
      longCodePaperRealActiveScaledSqMass (q := q) η A
        =
      Probability.avg
        (fun a : LongCodeValue q =>
          (Complex.re
            (∑ b : LongCodeValue q, Aη b * ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ)) := by
    simpa [Aη] using
      (avg_sq_re_sum_mul_longCodeValueChar_unscaled_eq_scaledSqMass (q := q) η A).symm
  have him :
      longCodePaperRealActiveScaledSqMass (q := q) η
        (longCodeActiveCoeffImTwist (q := q) A)
        =
      Probability.avg
        (fun a : LongCodeValue q =>
          (Complex.im
            (∑ b : LongCodeValue q, Aη b * ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ)) := by
    simpa [Aη] using
      (avg_sq_im_sum_mul_longCodeValueChar_unscaled_eq_scaledSqMass_twist
        (q := q) η A).symm
  rw [hre, him, ← Probability.avg_add]
  calc
    Probability.avg
      (fun a : LongCodeValue q =>
        (Complex.re
          (∑ b : LongCodeValue q, Aη b * ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ) +
          (Complex.im
            (∑ b : LongCodeValue q, Aη b * ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
      =
    Probability.avg
      (fun a : LongCodeValue q =>
        Complex.normSq
          (∑ b : LongCodeValue q, Aη b * ZMod.stdAddChar (N := q) (b * a))) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          simp [Complex.normSq, pow_two]
    _ = ∑ b : LongCodeValue q, Complex.normSq (Aη b) := by
          exact avg_normSq_sum_mul_longCodeValueChar_eq_sum_normSq (q := q) Aη
    _ = longCodeActiveComplexScaledSqMass (q := q) η A := by
          exact sum_normSq_longCodePaperRealActiveUnscaled_eq_complexScaledSqMass
            (q := q) η A

/-- Local complex affine `(2,3,η)` inequality on the corrected real basis. -/
def MooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ a0 : ℂ,
    ∀ c : LongCodePaperRealCoord q → ℂ,
      Probability.avg
        (fun a : LongCodeValue q =>
          Complex.abs
            (longCodePaperRealCoordComplexAffineCombo (q := q) a0
              (fun u => ((η : ℂ) * c u)) a) ^ (3 : ℕ))
      ≤
      (Complex.normSq a0 + ∑ u : LongCodePaperRealCoord q, Complex.normSq (c u)) ^ (3 / 2 : ℝ)

theorem
    mooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive_of_realCoordLocalAffineHypercontractive
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η) :
    MooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive q η := by
  intro a0 c
  let μ : Measure (LongCodeValue q) :=
    Measure.uniformOfFinset (Finset.univ : Finset (LongCodeValue q))
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hIntegralAvg :
      ∀ f : LongCodeValue q → ℝ, ∫ x, f x ∂μ = Probability.avg f := by
    intro f
    have hf : Integrable f μ := by
      exact MeasureTheory.Integrable.of_finite (μ := μ) (f := f)
    rw [show μ = Measure.uniformOfFinset (Finset.univ : Finset (LongCodeValue q)) by rfl]
    rw [MeasureTheory.integral_fintype (μ := μ) hf]
    unfold Probability.avg
    rw [Finset.sum_div]
    congr 1
    funext x
    simp only [smul_eq_mul, MeasureTheory.Measure.real]
    simp [μ, div_eq_mul_inv, mul_comm]
  let F : LongCodeValue q → ℂ :=
    fun a =>
      longCodePaperRealCoordComplexAffineCombo (q := q) a0
        (fun u => ((η : ℂ) * c u)) a
  let cParts : Fin 2 → LongCodeValue q → ℂ
    | 0 => fun a =>
        ((longCodePaperRealCoordAffineCombo (q := q) (Complex.re a0)
          (fun u => η * Complex.re (c u)) a : ℝ) : ℂ)
    | 1 => fun a =>
        ((longCodePaperRealCoordAffineCombo (q := q) (Complex.im a0)
          (fun u => η * Complex.im (c u)) a : ℝ) : ℂ)
  let m2 : Fin 2 → ℝ
    | 0 => (Complex.re a0) ^ (2 : ℕ) +
        ∑ u : LongCodePaperRealCoord q, (Complex.re (c u)) ^ (2 : ℕ)
    | 1 => (Complex.im a0) ^ (2 : ℕ) +
        ∑ u : LongCodePaperRealCoord q, (Complex.im (c u)) ^ (2 : ℕ)
  have hc_meas : ∀ i, Measurable (cParts i) := by
    intro i
    fin_cases i
    · fun_prop
    · fun_prop
  have hc_mem : ∀ i, MeasureTheory.MemLp (cParts i) 3 μ := by
    intro i
    exact memLp_three_of_fintype_bound (μ := μ) (cParts i) (hc_meas i)
  have hm2_nonneg : ∀ i, 0 ≤ m2 i := by
    intro i
    fin_cases i
    · exact add_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)
    · exact add_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)
  have hcube : ∀ i,
      ∫ x, ‖cParts i x‖ ^ (3 : ℝ) ∂μ ≤ (m2 i) ^ (3 / 2 : ℝ) := by
    intro i
    fin_cases i
    · rw [hIntegralAvg]
      simpa [cParts, m2, Real.norm_eq_abs] using
        hdisc (Complex.re a0) (fun u => Complex.re (c u))
    · rw [hIntegralAvg]
      simpa [cParts, m2, Real.norm_eq_abs] using
        hdisc (Complex.im a0) (fun u => Complex.im (c u))
  have hsum :=
    integral_sum_normSq_rpow_threeHalves_le_of_cube_bounds
      (μ := μ)
      (c := cParts)
      hc_mem
      1
      m2
      (by positivity)
      hm2_nonneg
      (by
        intro i
        simpa using hcube i)
  have hpoint :
      ∀ a : LongCodeValue q,
        (∑ i : Fin 2, Complex.normSq (cParts i a)) ^ (3 / 2 : ℝ)
          =
        Complex.abs (F a) ^ (3 : ℕ) := by
    intro a
    have hc0 :
        cParts 0 a = ((Complex.re (F a) : ℝ) : ℂ) := by
      simp [cParts, F, longCodePaperRealCoordComplexAffineCombo_re, Complex.mul_re]
    have hc1 :
        cParts 1 a = ((Complex.im (F a) : ℝ) : ℂ) := by
      simp [cParts, F, longCodePaperRealCoordComplexAffineCombo_im, Complex.mul_im]
    calc
      (∑ i : Fin 2, Complex.normSq (cParts i a)) ^ (3 / 2 : ℝ)
          =
      (Complex.normSq ((Complex.re (F a) : ℝ) : ℂ) +
          Complex.normSq ((Complex.im (F a) : ℝ) : ℂ)) ^ (3 / 2 : ℝ) := by
            rw [Fin.sum_univ_two]
            simp [hc0, hc1]
      _ = (Complex.normSq (F a)) ^ (3 / 2 : ℝ) := by
            congr 1
            simp [Complex.normSq]
      _ = Complex.abs (F a) ^ (3 : ℕ) := by
            simpa [Complex.abs] using complex_normSq_rpow_threeHalves (F a)
  have hm2_total :
      ∑ i : Fin 2, m2 i = Complex.normSq a0 + ∑ u : LongCodePaperRealCoord q, Complex.normSq (c u) := by
    rw [Fin.sum_univ_two]
    have hsum :
        (∑ u : LongCodePaperRealCoord q, (c u).re ^ (2 : ℕ)) +
            ∑ u : LongCodePaperRealCoord q, (c u).im ^ (2 : ℕ)
          =
        ∑ u : LongCodePaperRealCoord q, ((c u).re ^ (2 : ℕ) + (c u).im ^ (2 : ℕ)) := by
      rw [← Finset.sum_add_distrib]
    calc
      m2 0 + m2 1
          =
      a0.re ^ (2 : ℕ) + a0.im ^ (2 : ℕ) +
        ∑ u : LongCodePaperRealCoord q, (c u).re ^ (2 : ℕ) +
          ∑ u : LongCodePaperRealCoord q, (c u).im ^ (2 : ℕ) := by
            simp [m2]
            ring
      _ =
      a0.re ^ (2 : ℕ) + a0.im ^ (2 : ℕ) +
        ∑ u : LongCodePaperRealCoord q, ((c u).re ^ (2 : ℕ) + (c u).im ^ (2 : ℕ)) := by
            rw [show
              a0.re ^ (2 : ℕ) + a0.im ^ (2 : ℕ) +
                  ∑ u : LongCodePaperRealCoord q, (c u).re ^ (2 : ℕ) +
                    ∑ u : LongCodePaperRealCoord q, (c u).im ^ (2 : ℕ)
                =
              a0.re ^ (2 : ℕ) + a0.im ^ (2 : ℕ) +
                ((∑ u : LongCodePaperRealCoord q, (c u).re ^ (2 : ℕ)) +
                  ∑ u : LongCodePaperRealCoord q, (c u).im ^ (2 : ℕ)) by ring]
            rw [hsum]
      _ = Complex.normSq a0 + ∑ u : LongCodePaperRealCoord q, Complex.normSq (c u) := by
            simp [Complex.normSq, pow_two]
  calc
    Probability.avg
      (fun a : LongCodeValue q =>
        Complex.abs
          (longCodePaperRealCoordComplexAffineCombo (q := q) a0
            (fun u => ((η : ℂ) * c u)) a) ^ (3 : ℕ))
      =
    ∫ a, Complex.abs (F a) ^ (3 : ℕ) ∂μ := by
          simpa [F] using
            (hIntegralAvg (fun a : LongCodeValue q => Complex.abs (F a) ^ (3 : ℕ))).symm
    _ =
    ∫ a, (∑ i : Fin 2, Complex.normSq (cParts i a)) ^ (3 / 2 : ℝ) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards with a
          exact (hpoint a).symm
    _ ≤ (1 : ℝ) * (∑ i : Fin 2, m2 i) ^ (3 / 2 : ℝ) := hsum
    _ = (Complex.normSq a0 + ∑ u : LongCodePaperRealCoord q, Complex.normSq (c u)) ^ (3 / 2 : ℝ) := by
          rw [hm2_total]
          ring

theorem mooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive_wolff
    (q : ℕ) [NeZero q] :
    MooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive q
      (1 / (2 * q ^ (1 / 6 : ℝ))) := by
  exact
    mooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive_of_realCoordLocalAffineHypercontractive
      (q := q)
      (η := 1 / (2 * q ^ (1 / 6 : ℝ)))
      (mooUniformQaryPaperRealCoordLocalAffineHypercontractive_wolff q)

theorem sum_mul_longCodeValueChar_eq_complexAffine_scaled
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη : η ≠ 0)
    (A : LongCodeValue q → ℂ)
    (a : LongCodeValue q) :
    ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)
      =
    longCodePaperRealCoordComplexAffineCombo (q := q) (A 0)
      (fun u => ((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))
      a := by
  have hrecoeff :
      ∀ u : LongCodePaperRealCoord q,
        Complex.re (((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))
          =
        longCodePaperRealActiveCoeff (q := q) A u := by
    intro u
    unfold longCodePaperRealActiveScaledComplexCoeff longCodePaperRealActiveScaledCoeff
    simp
    field_simp [hη]
  have himcoeff :
      ∀ u : LongCodePaperRealCoord q,
        Complex.im (((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))
          =
        longCodePaperRealActiveCoeff (q := q) (longCodeActiveCoeffImTwist (q := q) A) u := by
    intro u
    unfold longCodePaperRealActiveScaledComplexCoeff longCodePaperRealActiveScaledCoeff
    simp
    field_simp [hη]
  have hrecoeff_fun :
      (fun u =>
        Complex.re (((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u)))
        =
      longCodePaperRealActiveCoeff (q := q) A := by
    funext u
    exact hrecoeff u
  have himcoeff_fun :
      (fun u =>
        Complex.im (((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u)))
        =
      longCodePaperRealActiveCoeff (q := q) (longCodeActiveCoeffImTwist (q := q) A) := by
    funext u
    exact himcoeff u
  apply Complex.ext
  · calc
      Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))
        =
      longCodePaperRealCoordAffineCombo (q := q)
        (Complex.re (A 0))
        (longCodePaperRealActiveCoeff (q := q) A) a := by
          simpa [longCodePaperRealActiveBase] using
            re_sum_mul_longCodeValueChar_eq_affine (q := q) A a
    _ =
      longCodePaperRealCoordAffineCombo (q := q)
        (Complex.re (A 0))
        (fun u =>
          Complex.re (((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))) a := by
          rw [hrecoeff_fun]
    _ =
      Complex.re
        (longCodePaperRealCoordComplexAffineCombo (q := q) (A 0)
          (fun u => ((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))
          a) := by
            symm
            exact longCodePaperRealCoordComplexAffineCombo_re
              (q := q) (A 0)
              (fun u => ((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))
              a
  · calc
      Complex.im (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))
        =
      Complex.re ((-Complex.I) * ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)) := by
          rw [complex_re_negI_mul]
    _ =
      Complex.re
        (∑ b : LongCodeValue q,
          longCodeActiveCoeffImTwist (q := q) A b * ZMod.stdAddChar (N := q) (b * a)) := by
            rw [← sum_mul_longCodeValueChar_imTwist_eq_negI_mul (q := q) A a]
    _ =
      longCodePaperRealCoordAffineCombo (q := q)
        (Complex.im (A 0))
        (longCodePaperRealActiveCoeff (q := q) (longCodeActiveCoeffImTwist (q := q) A)) a := by
          simpa [longCodePaperRealActiveBase, longCodeActiveCoeffImTwist] using
            re_sum_mul_longCodeValueChar_eq_affine
              (q := q) (longCodeActiveCoeffImTwist (q := q) A) a
    _ =
      longCodePaperRealCoordAffineCombo (q := q)
        (Complex.im (A 0))
        (fun u =>
          Complex.im (((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))) a := by
          rw [himcoeff_fun]
    _ =
      Complex.im
        (longCodePaperRealCoordComplexAffineCombo (q := q) (A 0)
          (fun u => ((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))
          a) := by
            symm
            exact longCodePaperRealCoordComplexAffineCombo_im
              (q := q) (A 0)
              (fun u => ((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))
              a

lemma normSq_longCodePaperRealActiveScaledComplexCoeff
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ)
    (u : LongCodePaperRealCoord q) :
    Complex.normSq (longCodePaperRealActiveScaledComplexCoeff (q := q) η A u)
      =
    (longCodePaperRealActiveScaledCoeff (q := q) η A u) ^ (2 : ℕ) +
      (longCodePaperRealActiveScaledCoeff (q := q) η
        (longCodeActiveCoeffImTwist (q := q) A) u) ^ (2 : ℕ) := by
  simp [longCodePaperRealActiveScaledComplexCoeff, Complex.normSq, pow_two]

theorem normSq_base_add_sum_normSq_scaledComplexCoeff_eq_complexScaledSqMass
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    Complex.normSq (A 0) +
        ∑ u : LongCodePaperRealCoord q,
          Complex.normSq (longCodePaperRealActiveScaledComplexCoeff (q := q) η A u)
      =
    longCodeActiveComplexScaledSqMass (q := q) η A := by
  calc
    Complex.normSq (A 0) +
        ∑ u : LongCodePaperRealCoord q,
          Complex.normSq (longCodePaperRealActiveScaledComplexCoeff (q := q) η A u)
      =
    Complex.normSq (A 0) +
        ∑ u : LongCodePaperRealCoord q,
          ((longCodePaperRealActiveScaledCoeff (q := q) η A u) ^ (2 : ℕ) +
            (longCodePaperRealActiveScaledCoeff (q := q) η
              (longCodeActiveCoeffImTwist (q := q) A) u) ^ (2 : ℕ)) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro u hu
          exact normSq_longCodePaperRealActiveScaledComplexCoeff (q := q) η A u
    _ =
      Complex.normSq (A 0) +
        ∑ u : LongCodePaperRealCoord q,
          (longCodePaperRealActiveScaledCoeff (q := q) η A u) ^ (2 : ℕ) +
        ∑ u : LongCodePaperRealCoord q,
          (longCodePaperRealActiveScaledCoeff (q := q) η
            (longCodeActiveCoeffImTwist (q := q) A) u) ^ (2 : ℕ) := by
          rw [Finset.sum_add_distrib]
          ring
    _ =
      longCodePaperRealActiveScaledSqMass (q := q) η A +
        longCodePaperRealActiveScaledSqMass (q := q) η
          (longCodeActiveCoeffImTwist (q := q) A) := by
          simp [Complex.normSq, longCodePaperRealActiveScaledSqMass, longCodePaperRealActiveBase,
            longCodeActiveCoeffImTwist, pow_two]
          ring
    _ = longCodeActiveComplexScaledSqMass (q := q) η A := by
          exact longCodePaperRealActiveScaledSqMass_add_twist_eq_complexScaledSqMass
            (q := q) η A

theorem mooUniformQaryLongCodeActiveCoeffComplexSqMassCubeAt_of_realCoordLocalComplexAffineHypercontractive
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive q η) :
    MooUniformQaryLongCodeActiveCoeffComplexSqMassCubeAt q η := by
  intro A
  have hlocal :=
    hdisc (A 0) (longCodePaperRealActiveScaledComplexCoeff (q := q) η A)
  calc
    Probability.avg
      (fun a : LongCodeValue q =>
        Complex.abs (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)) ^ (3 : ℕ))
      =
    Probability.avg
      (fun a : LongCodeValue q =>
        Complex.abs
          (longCodePaperRealCoordComplexAffineCombo (q := q) (A 0)
            (fun u => ((η : ℂ) * longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))
            a) ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [sum_mul_longCodeValueChar_eq_complexAffine_scaled (q := q) hη A a]
    _ ≤
      (Complex.normSq (A 0) +
        ∑ u : LongCodePaperRealCoord q,
          Complex.normSq (longCodePaperRealActiveScaledComplexCoeff (q := q) η A u))
        ^ (3 / 2 : ℝ) := by
          simpa using hlocal
    _ = (longCodeActiveComplexScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := by
          rw [normSq_base_add_sum_normSq_scaledComplexCoeff_eq_complexScaledSqMass
            (q := q) η A]

theorem
    mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_realCoordLocalComplexAffineHypercontractive_and_activeComplexSqMassMomentAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive q η)
    (hmass : MooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAt q η) :
    MooUniformQaryLongCodeFiniteSupportNoisyCubeAt q η := by
  exact
    mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_activeCoeffComplexSqMassCubeAt_and_activeComplexSqMassMomentAt
      (q := q)
      (η := η)
      (mooUniformQaryLongCodeActiveCoeffComplexSqMassCubeAt_of_realCoordLocalComplexAffineHypercontractive
        (q := q) hη hdisc)
      hmass

end

end UniqueGames.ConstantRegime
