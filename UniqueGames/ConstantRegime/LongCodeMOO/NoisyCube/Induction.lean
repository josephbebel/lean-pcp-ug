import UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.ComplexAffine

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.Induction

Dimension recursion for the finite-support noisy cube theorem.

The exact complex square-mass moment theorem follows from the lower-dimensional noisy cube
theorem:

* slice the support by one active label;
* identify the normalized tail coefficient on each slice with a lower-dimensional noisy sum;
* apply the lower-dimensional noisy cube theorem on every slice;
* combine the slice moments by the `L^(3/2)` sum-of-squares inequality.

This recursion yields the noisy cube theorem from the complex affine hypercontractive bound
when `η ≠ 0`, and specializes to the Wolff noise parameter.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Dimension-specific finite-support noisy cube theorem. -/
def MooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim
    (q : ℕ) [NeZero q]
    (η : ℝ)
    (R : ℕ) : Prop :=
  ∀ s : Finset (LongCodePoint q R),
    ∀ c : LongCodePoint q R → ℂ,
      Probability.avg
        (fun x : LongCodePoint q R =>
          ‖longCodeFiniteSupportSumC
              (q := q) (R := R) s
              (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
              x‖ ^ (3 : ℝ))
      ≤
    (Finset.sum s fun γ => Complex.normSq (c γ)) ^ (3 / 2 : ℝ)

/-- Dimension-specific exact complex square-mass moment theorem. -/
def MooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAtDim
    (q : ℕ) [NeZero q]
    (η : ℝ)
    (R : ℕ) : Prop :=
  ∀ k : Fin (R + 1),
    ∀ s : Finset (LongCodePoint q (R + 1)),
    ∀ c : LongCodePoint q (R + 1) → ℂ,
      Probability.avg
        (fun xt : LongCodePoint q R =>
          (longCodeActiveComplexScaledSqMass (q := q) η
            (longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := R) η k s c xt))
            ^ (3 / 2 : ℝ))
      ≤
    (Finset.sum s fun α => Complex.normSq (c α)) ^ (3 / 2 : ℝ)

lemma integral_uniformOfFintype_eq_avg_noisyCube
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → ℝ) :
    ∫ x, f x ∂(Measure.uniformOfFinset (Finset.univ : Finset α)) = Probability.avg f := by
  let μ : Measure α := Measure.uniformOfFinset (Finset.univ : Finset α)
  have : IsFiniteMeasure μ := by
    infer_instance
  have hf : Integrable f μ := by
    exact MeasureTheory.Integrable.of_finite (μ := μ) (f := f)
  rw [show Measure.uniformOfFinset (Finset.univ : Finset α) = μ by rfl]
  rw [MeasureTheory.integral_fintype (μ := μ) hf]
  unfold Probability.avg
  rw [Finset.sum_div]
  congr 1
  funext x
  simp only [smul_eq_mul, MeasureTheory.Measure.real]
  simp [μ, div_eq_mul_inv, mul_comm]

/-- Slice support at one active label. -/
def longCodeFiniteSupportActiveSliceSupport
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (b : LongCodeValue q) : Finset (LongCodePoint q R) :=
  Finset.univ.filter (fun β => longCodePointInsertAt (q := q) k b β ∈ s)

/-- Raw coefficient family on one active slice. -/
def longCodeFiniteSupportActiveSliceCoeff
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (c : LongCodePoint q (R + 1) → ℂ)
    (b : LongCodeValue q) :
    LongCodePoint q R → ℂ :=
  fun β => c (longCodePointInsertAt (q := q) k b β)

/-- Tail noisy coefficient with the active `η`-factor removed. -/
def longCodeFiniteSupportActiveSliceNoisyCoeffC
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R)
    (b : LongCodeValue q) : ℂ :=
  ∑ β : LongCodePoint q R,
    if longCodePointInsertAt (q := q) k b β ∈ s then
      ((((η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k b β)) *
        longCodeChar (q := q) (R := R) β xt)
    else
      0

theorem longCodeFiniteSupportActiveSliceNoisyCoeffC_eq_sum
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R)
    (b : LongCodeValue q) :
    longCodeFiniteSupportActiveSliceNoisyCoeffC (q := q) (R := R) η k s c xt b
      =
    longCodeFiniteSupportSumC
      (q := q) (R := R)
      (longCodeFiniteSupportActiveSliceSupport (q := q) (R := R) k s b)
      (fun β =>
        (((η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
          longCodeFiniteSupportActiveSliceCoeff (q := q) (R := R) k c b β))
      xt := by
  simp [longCodeFiniteSupportActiveSliceNoisyCoeffC, longCodeFiniteSupportSumC,
    longCodeFiniteSupportActiveSliceSupport, longCodeFiniteSupportActiveSliceCoeff,
    Finset.sum_filter]

theorem longCodeFiniteSupportNoisyTailCoeffC_eq_activeFactor_mul_sliceNoisyCoeff
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R)
    (b : LongCodeValue q) :
    longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := R) η k s c xt b
      =
    (((if b = 0 then 1 else η : ℝ) : ℂ) *
      longCodeFiniteSupportActiveSliceNoisyCoeffC (q := q) (R := R) η k s c xt b) := by
  by_cases hb : b = 0
  · subst hb
    simp [longCodeFiniteSupportNoisyTailCoeffC, longCodeFiniteSupportActiveSliceNoisyCoeffC]
  · unfold longCodeFiniteSupportNoisyTailCoeffC
    unfold longCodeFiniteSupportActiveSliceNoisyCoeffC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro β hβ
    by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
    · simp [hb, hmem]; ring
    · simp [hmem]

theorem longCodeActiveComplexScaledSqMass_eq_sum_normSq_activeSliceNoisyCoeff
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R) :
    longCodeActiveComplexScaledSqMass (q := q) η
      (longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := R) η k s c xt)
      =
    ∑ b : LongCodeValue q,
      Complex.normSq
        (longCodeFiniteSupportActiveSliceNoisyCoeffC (q := q) (R := R) η k s c xt b) := by
  let A : LongCodeValue q → ℂ :=
    longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := R) η k s c xt
  let D : LongCodeValue q → ℂ :=
    longCodeFiniteSupportActiveSliceNoisyCoeffC (q := q) (R := R) η k s c xt
  calc
    longCodeActiveComplexScaledSqMass (q := q) η A
      =
    Complex.normSq (A 0) +
      ∑ b : {b : LongCodeValue q // b ≠ 0},
        ((η⁻¹ : ℝ) ^ (2 : ℕ)) * Complex.normSq (A b.1) := by
          unfold longCodeActiveComplexScaledSqMass A
          rfl
    _ =
    Complex.normSq (D 0) +
      ∑ b : {b : LongCodeValue q // b ≠ 0},
        Complex.normSq (D b.1) := by
          have hsum :
              ∑ b : {b : LongCodeValue q // b ≠ 0},
                ((η⁻¹ : ℝ) ^ (2 : ℕ)) * Complex.normSq (A b.1)
                =
              ∑ b : {b : LongCodeValue q // b ≠ 0},
                Complex.normSq (D b.1) := by
                  refine Finset.sum_congr rfl ?_
                  intro b hb
                  have hb0 : (b : LongCodeValue q) ≠ 0 := b.2
                  have htail :
                      A b.1 = (((if (b : LongCodeValue q) = 0 then 1 else η : ℝ) : ℂ) * D b.1) := by
                    simpa [A, D] using
                      longCodeFiniteSupportNoisyTailCoeffC_eq_activeFactor_mul_sliceNoisyCoeff
                        (q := q) (R := R) η k s c xt (b : LongCodeValue q)
                  have hnorm :
                      Complex.normSq (A b.1)
                        =
                      (η ^ (2 : ℕ)) * Complex.normSq (D b.1) := by
                    rw [htail]
                    simp [hb0, Complex.normSq_mul, pow_two]
                  rw [hnorm]
                  have hηsq : η ^ (2 : ℕ) ≠ 0 := by
                    exact pow_ne_zero 2 hη
                  field_simp [hηsq]
          rw [hsum]
          congr 1
          have hzero :
              A 0 = (((if (0 : LongCodeValue q) = 0 then 1 else η : ℝ) : ℂ) * D 0) := by
            simpa [A, D] using
              longCodeFiniteSupportNoisyTailCoeffC_eq_activeFactor_mul_sliceNoisyCoeff
                (q := q) (R := R) η k s c xt 0
          rw [hzero]
          simp
    _ =
    ∑ b : LongCodeValue q, Complex.normSq (D b) := by
          symm
          exact Fintype.sum_eq_add_sum_subtype_ne
            (f := fun b : LongCodeValue q => Complex.normSq (D b))
            (a := (0 : LongCodeValue q))

theorem sum_longCodeFiniteSupportActiveSliceCoeff_normSq_eq
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ) :
    (∑ b : LongCodeValue q,
      Finset.sum
        (longCodeFiniteSupportActiveSliceSupport (q := q) (R := R) k s b)
        (fun β =>
          Complex.normSq (longCodeFiniteSupportActiveSliceCoeff (q := q) (R := R) k c b β)))
      =
    Finset.sum s (fun α => Complex.normSq (c α)) := by
  have hfilter :
      (∑ b : LongCodeValue q,
        Finset.sum
          (longCodeFiniteSupportActiveSliceSupport (q := q) (R := R) k s b)
          (fun β =>
            Complex.normSq (longCodeFiniteSupportActiveSliceCoeff (q := q) (R := R) k c b β)))
        =
      ∑ b : LongCodeValue q,
        ∑ β : LongCodePoint q R,
          if longCodePointInsertAt (q := q) k b β ∈ s then
            Complex.normSq (c (longCodePointInsertAt (q := q) k b β))
          else
            0 := by
        refine Finset.sum_congr rfl ?_
        intro b hb
        simp [longCodeFiniteSupportActiveSliceSupport, longCodeFiniteSupportActiveSliceCoeff,
          Finset.sum_filter]
  have hprod :
      (∑ b : LongCodeValue q,
        ∑ β : LongCodePoint q R,
          if longCodePointInsertAt (q := q) k b β ∈ s then
            Complex.normSq (c (longCodePointInsertAt (q := q) k b β))
          else
            0)
        =
      ∑ p : LongCodeValue q × LongCodePoint q R,
        if longCodePointInsertAt (q := q) k p.1 p.2 ∈ s then
          Complex.normSq (c (longCodePointInsertAt (q := q) k p.1 p.2))
        else
          0 := by
        rw [Fintype.sum_prod_type]
  have hsplit :
      (∑ p : LongCodeValue q × LongCodePoint q R,
        if longCodePointInsertAt (q := q) k p.1 p.2 ∈ s then
          Complex.normSq (c (longCodePointInsertAt (q := q) k p.1 p.2))
        else
          0)
        =
      ∑ α : LongCodePoint q (R + 1), if α ∈ s then Complex.normSq (c α) else 0 := by
        simpa using
          (sum_longCodePoint_eq_sum_split_active
            (q := q) (R := R) k
            (F := fun α : LongCodePoint q (R + 1) =>
              if α ∈ s then Complex.normSq (c α) else 0)).symm
  calc
    (∑ b : LongCodeValue q,
      Finset.sum
        (longCodeFiniteSupportActiveSliceSupport (q := q) (R := R) k s b)
        (fun β =>
          Complex.normSq (longCodeFiniteSupportActiveSliceCoeff (q := q) (R := R) k c b β)))
      =
    (∑ b : LongCodeValue q,
      ∑ β : LongCodePoint q R,
        if longCodePointInsertAt (q := q) k b β ∈ s then
          Complex.normSq (c (longCodePointInsertAt (q := q) k b β))
        else
          0) := hfilter
    _ =
    (∑ p : LongCodeValue q × LongCodePoint q R,
      if longCodePointInsertAt (q := q) k p.1 p.2 ∈ s then
        Complex.normSq (c (longCodePointInsertAt (q := q) k p.1 p.2))
      else
        0) := hprod
    _ =
    (∑ α : LongCodePoint q (R + 1), if α ∈ s then Complex.normSq (c α) else 0) := hsplit
    _ = Finset.sum s (fun α => Complex.normSq (c α)) := by
          simp

theorem
    mooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAtDim_of_noisyCubeAtDim
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη : η ≠ 0)
    {R : ℕ}
    (hCube : MooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim q η R) :
    MooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAtDim q η R := by
  intro k s c
  let μx : Measure (LongCodePoint q R) :=
    Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q R))
  let cPart : LongCodeValue q → LongCodePoint q R → ℂ :=
    fun b xt => longCodeFiniteSupportActiveSliceNoisyCoeffC (q := q) (R := R) η k s c xt b
  let m2 : LongCodeValue q → ℝ :=
    fun b =>
      Finset.sum
        (longCodeFiniteSupportActiveSliceSupport (q := q) (R := R) k s b)
        (fun β =>
          Complex.normSq (longCodeFiniteSupportActiveSliceCoeff (q := q) (R := R) k c b β))
  have hc_meas : ∀ b, Measurable (cPart b) := by
    intro b
    fun_prop
  have hc_mem : ∀ b, MeasureTheory.MemLp (cPart b) 3 μx := by
    intro b
    exact memLp_three_of_fintype_bound (μ := μx) (cPart b) (hc_meas b)
  have hm2_nonneg : ∀ b, 0 ≤ m2 b := by
    intro b
    exact Finset.sum_nonneg fun β hβ => Complex.normSq_nonneg _
  have hcube :
      ∀ b,
        ∫ xt, ‖cPart b xt‖ ^ (3 : ℝ) ∂μx
          ≤
        (1 : ℝ) * (m2 b) ^ (3 / 2 : ℝ) := by
          intro b
          rw [integral_uniformOfFintype_eq_avg_noisyCube]
          have hslice :=
            hCube
              (longCodeFiniteSupportActiveSliceSupport (q := q) (R := R) k s b)
              (longCodeFiniteSupportActiveSliceCoeff (q := q) (R := R) k c b)
          calc
            Probability.avg (fun xt : LongCodePoint q R => ‖cPart b xt‖ ^ (3 : ℝ))
              =
            Probability.avg
              (fun xt : LongCodePoint q R =>
                ‖longCodeFiniteSupportSumC
                    (q := q) (R := R)
                    (longCodeFiniteSupportActiveSliceSupport (q := q) (R := R) k s b)
                    (fun β =>
                      (((η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
                        longCodeFiniteSupportActiveSliceCoeff (q := q) (R := R) k c b β))
                    xt‖ ^ (3 : ℝ)) := by
                    refine Probability.avg_eq_of_const ?_
                    intro xt
                    simpa [cPart] using
                      congrArg
                        (fun z : ℂ => ‖z‖ ^ (3 : ℝ))
                        (longCodeFiniteSupportActiveSliceNoisyCoeffC_eq_sum
                          (q := q) (R := R) η k s c xt b)
            _ ≤ (m2 b) ^ (3 / 2 : ℝ) := by
                    simpa [MooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim, m2] using hslice
            _ = (1 : ℝ) * (m2 b) ^ (3 / 2 : ℝ) := by ring
  have hmoment :
      ∫ xt, (∑ b : LongCodeValue q, Complex.normSq (cPart b xt)) ^ (3 / 2 : ℝ) ∂μx
        ≤
      (1 : ℝ) * (∑ b : LongCodeValue q, m2 b) ^ (3 / 2 : ℝ) := by
        exact
          integral_sum_normSq_rpow_threeHalves_le_of_cube_bounds
            (μ := μx)
            cPart
            hc_mem
            1
            m2
            (by positivity)
            hm2_nonneg
            hcube
  calc
    Probability.avg
      (fun xt : LongCodePoint q R =>
        (longCodeActiveComplexScaledSqMass (q := q) η
          (longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := R) η k s c xt))
          ^ (3 / 2 : ℝ))
      =
    ∫ xt,
      (∑ b : LongCodeValue q, Complex.normSq (cPart b xt)) ^ (3 / 2 : ℝ) ∂μx := by
        rw [integral_uniformOfFintype_eq_avg_noisyCube]
        refine Probability.avg_eq_of_const ?_
        intro xt
        rw [← longCodeActiveComplexScaledSqMass_eq_sum_normSq_activeSliceNoisyCoeff
          (q := q) (R := R) hη k s c xt]
    _ ≤ (1 : ℝ) * (∑ b : LongCodeValue q, m2 b) ^ (3 / 2 : ℝ) := hmoment
    _ = (Finset.sum s fun α => Complex.normSq (c α)) ^ (3 / 2 : ℝ) := by
        rw [one_mul]
        congr 1
        exact sum_longCodeFiniteSupportActiveSliceCoeff_normSq_eq (q := q) (R := R) k s c

theorem mooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim_zero
    {q : ℕ} [NeZero q]
    (η : ℝ) :
    MooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim q η 0 := by
  intro s c
  by_cases hmem : (default : LongCodePoint q 0) ∈ s
  · have hs : s = {(default : LongCodePoint q 0)} := by
      exact Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hmem, fun γ hγ => longCodePoint_zero_eq_default (q := q) γ⟩
    subst hs
    refine le_of_eq ?_
    have hconst :
        Probability.avg
          (fun x : LongCodePoint q 0 =>
            ‖longCodeFiniteSupportSumC
                (q := q) (R := 0)
                ({default} : Finset (LongCodePoint q 0))
                (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
                x‖ ^ (3 : ℝ))
          =
        Probability.avg (fun _ : LongCodePoint q 0 => ‖c default‖ ^ (3 : ℝ)) := by
      refine Probability.avg_eq_of_const ?_
      intro x
      simp [longCodeFiniteSupportSumC]
    calc
      Probability.avg
        (fun x : LongCodePoint q 0 =>
          ‖longCodeFiniteSupportSumC
              (q := q) (R := 0)
              ({default} : Finset (LongCodePoint q 0))
              (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
              x‖ ^ (3 : ℝ))
        = Probability.avg (fun _ : LongCodePoint q 0 => ‖c default‖ ^ (3 : ℝ)) := hconst
      _ = ‖c default‖ ^ (3 : ℝ) := by
          simpa using Probability.avg_const (α := LongCodePoint q 0) (c := ‖c default‖ ^ (3 : ℝ))
      _ = (Complex.normSq (c default)) ^ (3 / 2 : ℝ) := by
          symm
          exact complex_normSq_rpow_threeHalves (c default)
      _ =
        (Finset.sum ({default} : Finset (LongCodePoint q 0))
          fun α => Complex.normSq (c α)) ^ (3 / 2 : ℝ) := by
          simp
  · have hs : s = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.2
        (fun γ => by simpa [longCodePoint_zero_eq_default (q := q) γ] using hmem)
    simp [hs, longCodeFiniteSupportSumC, Probability.avg]

theorem
    mooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim_succ_of_realCoordLocalComplexAffineHypercontractive_and_activeComplexSqMassMomentAtDim
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive q η)
    {R : ℕ}
    (hmass :
      MooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAtDim q η R) :
    MooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim q η (R + 1) := by
  let hactive :=
    mooUniformQaryLongCodeActiveCoeffComplexSqMassCubeAt_of_realCoordLocalComplexAffineHypercontractive
      (q := q) hη hdisc
  intro s c
  let k : Fin (R + 1) := 0
  calc
    Probability.avg
      (fun x : LongCodePoint q (R + 1) =>
        ‖longCodeFiniteSupportSumC
            (q := q) (R := R + 1)
            s
            (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
            x‖ ^ (3 : ℝ))
      =
    Probability.avg
      (fun p : LongCodeValue q × LongCodePoint q R =>
        ‖longCodeFiniteSupportSumC
            (q := q) (R := R + 1)
            s
            (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
            (longCodePointInsertAt (q := q) k p.1 p.2)‖ ^ (3 : ℝ)) := by
          exact
            avg_longCodePoint_eq_avg_split_active (q := q) (R := R) k
              (fun x : LongCodePoint q (R + 1) =>
                ‖longCodeFiniteSupportSumC
                    (q := q) (R := R + 1)
                    s
                    (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
                    x‖ ^ (3 : ℝ))
    _ =
    Probability.avg
      (fun p : LongCodePoint q R × LongCodeValue q =>
        ‖longCodeFiniteSupportSumC
            (q := q) (R := R + 1)
            s
            (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
            (longCodePointInsertAt (q := q) k p.2 p.1)‖ ^ (3 : ℝ)) := by
          exact
            UniqueGames.avg_equiv
              (e := Equiv.prodComm (LongCodeValue q) (LongCodePoint q R))
              (f := fun p : LongCodeValue q × LongCodePoint q R =>
                ‖longCodeFiniteSupportSumC
                    (q := q) (R := R + 1)
                    s
                    (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
                    (longCodePointInsertAt (q := q) k p.1 p.2)‖ ^ (3 : ℝ))
              (g := fun p : LongCodePoint q R × LongCodeValue q =>
                ‖longCodeFiniteSupportSumC
                    (q := q) (R := R + 1)
                    s
                    (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
                    (longCodePointInsertAt (q := q) k p.2 p.1)‖ ^ (3 : ℝ))
              (fun p => rfl)
    _ =
    Probability.avg
      (fun xt : LongCodePoint q R =>
        Probability.avg
          (fun a : LongCodeValue q =>
            ‖longCodeFiniteSupportSumC
                (q := q) (R := R + 1)
                s
                (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
                (longCodePointInsertAt (q := q) k a xt)‖ ^ (3 : ℝ))) := by
          symm
          simpa using
            (avg_avg_eq_avg_prod
              (f := fun xt : LongCodePoint q R =>
                fun a : LongCodeValue q =>
                  ‖longCodeFiniteSupportSumC
                      (q := q) (R := R + 1)
                      s
                      (fun γ => (((η ^ longCodeDegree (q := q) γ : ℝ) : ℂ) * c γ))
                      (longCodePointInsertAt (q := q) k a xt)‖ ^ (3 : ℝ)))
    _ ≤
    Probability.avg
      (fun xt : LongCodePoint q R =>
        (longCodeActiveComplexScaledSqMass (q := q) η
          (longCodeFiniteSupportNoisyTailCoeffC
            (q := q) (R := R) η k s c xt))
          ^ (3 / 2 : ℝ)) := by
          refine Probability.avg_le_avg ?_
          intro xt
          have hupdate :
              ∀ a : LongCodeValue q,
                Function.update
                    (longCodePointInsertAt (q := q) k 0 xt) k a
                  =
                longCodePointInsertAt (q := q) k a xt := by
            intro a
            ext i
            rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
            · simp [longCodePointInsertAt, Function.update]
            · simp [longCodePointInsertAt, Function.update]
          simpa [hupdate] using
            avg_abs_longCodeFiniteSupportSumC_update_le_of_activeCoeffComplexSqMassCube
              (q := q) (R := R) hactive k s c
              (longCodePointInsertAt (q := q) k 0 xt)
    _ ≤
    (Finset.sum s fun α => Complex.normSq (c α)) ^ (3 / 2 : ℝ) := by
          exact hmass k s c

theorem mooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim_of_realCoordLocalComplexAffineHypercontractive
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive q η) :
    ∀ R : ℕ, MooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim q η R
  | 0 => mooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim_zero (q := q) η
  | R + 1 =>
      let hCubeR :=
        mooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim_of_realCoordLocalComplexAffineHypercontractive
          (q := q) hη hdisc R
      let hmassR :=
        mooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAtDim_of_noisyCubeAtDim
          (q := q) (η := η) hη hCubeR
      mooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim_succ_of_realCoordLocalComplexAffineHypercontractive_and_activeComplexSqMassMomentAtDim
        (q := q) hη hdisc hmassR

theorem mooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAt_of_noisyCubeAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη : η ≠ 0)
    (hCube : MooUniformQaryLongCodeFiniteSupportNoisyCubeAt q η) :
    MooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAt q η := by
  intro R k s c
  exact
    mooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAtDim_of_noisyCubeAtDim
      (q := q) (η := η) hη
      (R := R)
      (fun s c => hCube s c)
      k s c

theorem mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_realCoordLocalComplexAffineHypercontractive_recursive
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive q η) :
    MooUniformQaryLongCodeFiniteSupportNoisyCubeAt q η := by
  intro R s c
  exact
    mooUniformQaryLongCodeFiniteSupportNoisyCubeAtDim_of_realCoordLocalComplexAffineHypercontractive
      (q := q) hη hdisc R s c

theorem mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_wolff_recursive
    (q : ℕ) [NeZero q] :
    MooUniformQaryLongCodeFiniteSupportNoisyCubeAt q (mooPaperWolffEta q) := by
  refine
    mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_realCoordLocalComplexAffineHypercontractive_recursive
      (q := q)
      ?_
      ?_
  · exact ne_of_gt (mooPaperWolffEta_pos q)
  · exact mooUniformQaryPaperRealCoordLocalComplexAffineHypercontractive_wolff (q := q)

end

end UniqueGames.ConstantRegime
