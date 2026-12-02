import UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.ComplexReduction

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.ComplexSqMass

Reduction through the exact complex square mass.

`LongCodeFiniteSupportNoisyCubeLocalComplexReduction` proved the one-coordinate complex cube bound
through the lossy `Re/Im` split budget `longCodeActiveComplexScaledCubeBudget`.  The corresponding
moment premise is false, as proved in `LongCodeFiniteSupportNoisyCubeLocalComplexMomentObstruction`.

This file gives a conditional reduction using two exact-mass bounds:

* the local active cube is bounded by the exact rotationally invariant complex active square mass;
* the tail recursion bounds the average of that exact complex mass;
* from those two inputs, the ordinary finite-support noisy cube theorem follows.

These premises avoid the refuted split-budget moment statement.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Exact rotationally invariant active square mass for a one-coordinate complex character sum. -/
def longCodeActiveComplexScaledSqMass
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) : ℝ :=
  Complex.normSq (A 0) +
    ∑ b : LongCodePaperGaussianLabel q,
      ((η⁻¹ : ℝ) ^ (2 : ℕ)) * Complex.normSq (A b.1)

lemma longCodeActiveComplexScaledSqMass_nonneg
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    0 ≤ longCodeActiveComplexScaledSqMass (q := q) η A := by
  unfold longCodeActiveComplexScaledSqMass
  refine add_nonneg (Complex.normSq_nonneg _) ?_
  exact Finset.sum_nonneg fun b _ => by
    exact mul_nonneg (sq_nonneg (η⁻¹)) (Complex.normSq_nonneg _)

/-- Sharp one-coordinate complex cube premise: the active cube is controlled by the exact
complex square mass, not by the `Re/Im` split budget. -/
def MooUniformQaryLongCodeActiveCoeffComplexSqMassCubeAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ A : LongCodeValue q → ℂ,
    Probability.avg
      (fun a : LongCodeValue q =>
        Complex.abs (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)) ^ (3 : ℕ))
      ≤
    (longCodeActiveComplexScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ)

/-- Tail recursion premise for the finite-support noisy cube theorem: average the exact
complex active square mass. -/
def MooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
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

theorem avg_abs_longCodeFiniteSupportSumC_update_le_of_activeCoeffComplexSqMassCube
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (hactive : MooUniformQaryLongCodeActiveCoeffComplexSqMassCubeAt q η)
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
    (longCodeActiveComplexScaledSqMass (q := q) η
      (longCodeFiniteSupportNoisyTailCoeffC
        (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x))) ^ (3 / 2 : ℝ) := by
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
    _ ≤ (longCodeActiveComplexScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := hactive A

theorem
    mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_activeCoeffComplexSqMassCubeAt_and_activeComplexSqMassMomentAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hactive : MooUniformQaryLongCodeActiveCoeffComplexSqMassCubeAt q η)
    (hmass : MooUniformQaryLongCodeFiniteSupportActiveComplexSqMassMomentAt q η) :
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

end

end UniqueGames.ConstantRegime
