import UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.LocalReduction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.TailOneSidedWolff
import UniqueGames.ConstantRegime.RealChain.Basis.TensorizedWolff

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.ComplexReduction

Complex local cube bound and conditional finite-support reduction through a split budget.

The local cube premise in `LongCodeFiniteSupportNoisyCubeLocalReduction` uses the real-only mass
`longCodePaperRealActiveScaledSqMass`.  That surface is not rotation-stable, so it is not the
right statement for an arbitrary complex active character sum.

This file:

* proves the local complex cube theorem from the existing real-part affine theorem by applying it
  to `A` and to the `(-I)`-twist of `A`;
* packages the matching averaged tail-moment theorem against the resulting complex cube budget;
* derives the finite-support noisy cube theorem conditionally on that averaged moment premise.

The split-budget averaged moment premise is false for every `q` with `[NeZero q]` and every `η`,
as proved in `LongCodeFiniteSupportNoisyCubeLocalComplexMomentObstruction`.  Thus the local
complex cube bound is valid, but this conditional reduction cannot supply the finite-support
theorem through that premise.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Twist turning imaginary parts into real parts. -/
def longCodeActiveCoeffImTwist
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ) : LongCodeValue q → ℂ :=
  fun b => (-Complex.I) * A b

/-- Complex one-coordinate cube budget obtained from the real-part local theorem applied
to `A` and its `(-I)`-twist. -/
def longCodeActiveComplexScaledCubeBudget
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) : ℝ :=
  Real.sqrt 2 *
    ((longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) +
      (longCodePaperRealActiveScaledSqMass (q := q) η
        (longCodeActiveCoeffImTwist (q := q) A)) ^ (3 / 2 : ℝ))

lemma complex_re_negI_mul
    (z : ℂ) :
    Complex.re ((-Complex.I) * z) = Complex.im z := by
  simp

lemma complex_im_negI_mul
    (z : ℂ) :
    Complex.im ((-Complex.I) * z) = -Complex.re z := by
  simp

lemma sum_mul_longCodeValueChar_imTwist_eq_negI_mul
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ)
    (a : LongCodeValue q) :
    (∑ b : LongCodeValue q,
      longCodeActiveCoeffImTwist (q := q) A b * ZMod.stdAddChar (N := q) (b * a))
      =
    (-Complex.I) *
      ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a) := by
  calc
    (∑ b : LongCodeValue q,
      longCodeActiveCoeffImTwist (q := q) A b * ZMod.stdAddChar (N := q) (b * a))
        =
    ∑ b : LongCodeValue q,
      (-Complex.I) * (A b * ZMod.stdAddChar (N := q) (b * a)) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          simp [longCodeActiveCoeffImTwist, mul_assoc]
    _ =
    (-Complex.I) *
      ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a) := by
          rw [Finset.mul_sum]

theorem avg_abs_im_sum_mul_longCodeValueChar_le_scaledSqMass_twist
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (A : LongCodeValue q → ℂ) :
    Probability.avg
      (fun a : LongCodeValue q =>
        |Complex.im (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))| ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodeActiveCoeffImTwist (q := q) A)) ^ (3 / 2 : ℝ) := by
  calc
    Probability.avg
      (fun a : LongCodeValue q =>
        |Complex.im (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))| ^ (3 : ℕ))
      =
    Probability.avg
      (fun a : LongCodeValue q =>
        |Complex.re
          (∑ b : LongCodeValue q,
            longCodeActiveCoeffImTwist (q := q) A b * ZMod.stdAddChar (N := q) (b * a))| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [sum_mul_longCodeValueChar_imTwist_eq_negI_mul (q := q) A a]
          simp
    _ ≤
      (longCodePaperRealActiveScaledSqMass (q := q) η
        (longCodeActiveCoeffImTwist (q := q) A)) ^ (3 / 2 : ℝ) := by
          exact avg_abs_re_sum_mul_longCodeValueChar_le_scaledSqMass
            (q := q) hη hdisc (longCodeActiveCoeffImTwist (q := q) A)

/-- Local complex active cube inequality with the split budget. -/
def MooUniformQaryLongCodeActiveCoeffComplexCubeAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ A : LongCodeValue q → ℂ,
    Probability.avg
      (fun a : LongCodeValue q =>
        Complex.abs (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)) ^ (3 : ℕ))
      ≤
    longCodeActiveComplexScaledCubeBudget (q := q) η A

theorem mooUniformQaryLongCodeActiveCoeffComplexCubeAt_of_localAffineHypercontractive
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η) :
    MooUniformQaryLongCodeActiveCoeffComplexCubeAt q η := by
  intro A
  let reFn : LongCodeValue q → ℝ := fun a =>
    |Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))| ^ (3 : ℕ)
  let imFn : LongCodeValue q → ℝ := fun a =>
    |Complex.im (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))| ^ (3 : ℕ)
  have hre :
      Probability.avg reFn
        ≤
      (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := by
    simpa [reFn] using
      avg_abs_re_sum_mul_longCodeValueChar_le_scaledSqMass (q := q) hη hdisc A
  have him :
      Probability.avg imFn
        ≤
      (longCodePaperRealActiveScaledSqMass (q := q) η
        (longCodeActiveCoeffImTwist (q := q) A)) ^ (3 / 2 : ℝ) := by
    simpa [imFn] using
      avg_abs_im_sum_mul_longCodeValueChar_le_scaledSqMass_twist (q := q) hη hdisc A
  calc
    Probability.avg
      (fun a : LongCodeValue q =>
        Complex.abs (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)) ^ (3 : ℕ))
      ≤
    Probability.avg
      (fun a : LongCodeValue q => Real.sqrt 2 * (reFn a + imFn a)) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro a ha
          simpa [reFn, imFn] using
            complex_abs_cube_le_sqrt_two_mul_re_cube_add_im_cube
              (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))
    _ = Real.sqrt 2 * (Probability.avg reFn + Probability.avg imFn) := by
          rw [Probability.avg_mul_left, Probability.avg_add]
    _ ≤
    Real.sqrt 2 *
      ((longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) +
        (longCodePaperRealActiveScaledSqMass (q := q) η
          (longCodeActiveCoeffImTwist (q := q) A)) ^ (3 / 2 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (add_le_add hre him) (by positivity)
    _ = longCodeActiveComplexScaledCubeBudget (q := q) η A := by
          rfl

theorem mooUniformQaryLongCodeActiveCoeffComplexCubeAt_wolff
    (q : ℕ) [NeZero q] :
    MooUniformQaryLongCodeActiveCoeffComplexCubeAt q (mooPaperWolffEta q) := by
  refine mooUniformQaryLongCodeActiveCoeffComplexCubeAt_of_localAffineHypercontractive
    (q := q) ?_ ?_
  · exact ne_of_gt (mooPaperWolffEta_pos q)
  · simpa [mooPaperWolffEta] using
      mooUniformQaryPaperRealCoordLocalAffineHypercontractive_wolff q

lemma longCodeFiniteSupportNoisyTailCoeffC_const_mul
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R)
    (b : LongCodeValue q)
    (z : ℂ) :
    longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := R) η k s (fun α => z * c α) xt b
      =
    z * longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := R) η k s c xt b := by
  unfold longCodeFiniteSupportNoisyTailCoeffC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro β hβ
  by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
  · simp [hmem]
    ring
  · simp [hmem]

/-- Split-budget tail-moment premise, refuted by
`not_MooUniformQaryLongCodeFiniteSupportActiveComplexMassMomentAt`. -/
def MooUniformQaryLongCodeFiniteSupportActiveComplexMassMomentAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
    ∀ k : Fin (R + 1),
    ∀ s : Finset (LongCodePoint q (R + 1)),
    ∀ c : LongCodePoint q (R + 1) → ℂ,
      Probability.avg
        (fun xt : LongCodePoint q R =>
          longCodeActiveComplexScaledCubeBudget (q := q) η
            (longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := R) η k s c xt))
      ≤
    (Finset.sum s fun α => Complex.normSq (c α)) ^ (3 / 2 : ℝ)

theorem avg_abs_longCodeFiniteSupportSumC_update_le_of_activeCoeffComplexCube
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (hactive : MooUniformQaryLongCodeActiveCoeffComplexCubeAt q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1)) :
    Probability.avg
      (fun a : LongCodeValue q =>
        ‖longCodeFiniteSupportSumC
            (q := q) (R := R + 1)
            s
            (fun α => (((η ^ longCodeDegree (q := q) α : ℝ) : ℂ) * c α))
            (Function.update x k a)‖ ^ (3 : ℝ))
      ≤
    longCodeActiveComplexScaledCubeBudget (q := q) η
      (longCodeFiniteSupportNoisyTailCoeffC
        (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x)) := by
  let A : LongCodeValue q → ℂ :=
    longCodeFiniteSupportNoisyTailCoeffC
      (q := q) (R := R) η k s c
      (longCodePointTail (q := q) k x)
  calc
    Probability.avg
      (fun a : LongCodeValue q =>
        ‖longCodeFiniteSupportSumC
            (q := q) (R := R + 1)
            s
            (fun α => (((η ^ longCodeDegree (q := q) α : ℝ) : ℂ) * c α))
            (Function.update x k a)‖ ^ (3 : ℝ))
      =
    Probability.avg
      (fun a : LongCodeValue q =>
        Complex.abs (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)) ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          have htail :
              longCodePointTail (q := q) k (Function.update x k a)
                =
              longCodePointTail (q := q) k x := by
            funext j
            simp [longCodePointTail, Function.update, Fin.succAbove_ne]
          have hsum :
              longCodeFiniteSupportSumC
                  (q := q) (R := R + 1)
                  s
                  (fun α => (((η ^ longCodeDegree (q := q) α : ℝ) : ℂ) * c α))
                  (Function.update x k a)
                =
              ∑ b : LongCodeValue q,
                A b * ZMod.stdAddChar (N := q) (b * a) := by
            rw [longCodeFiniteSupportNoisySumC_eq_sum_tailCoeff_mul_active
              (q := q) (R := R) η k s c (Function.update x k a)]
            simp [A, htail, Function.update]
          rw [hsum]
          rw [complex_norm_rpow_three_eq_abs_pow_three]
    _ ≤ longCodeActiveComplexScaledCubeBudget (q := q) η A := hactive A

theorem mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_activeCoeffComplexCubeAt_and_activeComplexMassMomentAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hactive : MooUniformQaryLongCodeActiveCoeffComplexCubeAt q η)
    (hmass : MooUniformQaryLongCodeFiniteSupportActiveComplexMassMomentAt q η) :
    MooUniformQaryLongCodeFiniteSupportNoisyCubeAt q η := by
  intro R
  cases R with
  | zero =>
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
  | succ R =>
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
            longCodeActiveComplexScaledCubeBudget (q := q) η
              (longCodeFiniteSupportNoisyTailCoeffC
                (q := q) (R := R) η k s c xt)) := by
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
                avg_abs_longCodeFiniteSupportSumC_update_le_of_activeCoeffComplexCube
                  (q := q) (R := R) hactive k s c
                  (longCodePointInsertAt (q := q) k 0 xt)
        _ ≤
        (Finset.sum s fun α => Complex.normSq (c α)) ^ (3 / 2 : ℝ) := by
              exact hmass k s c

theorem mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_localAffine_and_activeComplexMassMomentAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (hmass : MooUniformQaryLongCodeFiniteSupportActiveComplexMassMomentAt q η) :
    MooUniformQaryLongCodeFiniteSupportNoisyCubeAt q η := by
  exact
    mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_activeCoeffComplexCubeAt_and_activeComplexMassMomentAt
      (q := q)
      (η := η)
      (mooUniformQaryLongCodeActiveCoeffComplexCubeAt_of_localAffineHypercontractive
        (q := q) hη hdisc)
      hmass

theorem mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_activeComplexMassMomentAt_wolff
    (q : ℕ) [NeZero q]
    (hmass : MooUniformQaryLongCodeFiniteSupportActiveComplexMassMomentAt q (mooPaperWolffEta q)) :
    MooUniformQaryLongCodeFiniteSupportNoisyCubeAt q (mooPaperWolffEta q) := by
  refine
    mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_localAffine_and_activeComplexMassMomentAt
      (q := q)
      (η := mooPaperWolffEta q)
      ?_
      ?_
      hmass
  · exact ne_of_gt (mooPaperWolffEta_pos q)
  · simpa [mooPaperWolffEta] using
      mooUniformQaryPaperRealCoordLocalAffineHypercontractive_wolff q

end

end UniqueGames.ConstantRegime
