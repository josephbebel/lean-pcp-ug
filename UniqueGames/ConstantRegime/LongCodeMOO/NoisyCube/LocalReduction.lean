import UniqueGames.ConstantRegime.Coordinates.TailBasis.SingleSupportDiscreteReduction
import UniqueGames.LongCodeMOO.RealChain.Ensemble.ActiveCharExpansion

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.NoisyCube.LocalReduction

Local one-coordinate reduction for the finite-support noisy cube theorem.

This file derives `MooUniformQaryLongCodeFiniteSupportNoisyCubeAt q η` conditionally from local
active-coordinate and tail-moment bounds:

* split a finite-support noisy long-code character sum along one active coordinate;
* package the resulting active coefficient family on `LongCodeValue q`;
* state the two sufficient premises:
  - a one-coordinate active-character cube theorem for arbitrary complex coefficients;
  - an averaged active-scaled-mass recursion theorem on the tail side.

The affine machinery controls the corresponding real-part expression.  The complex absolute-value
premise here uses real-only active mass and is not rotation-stable; the complex-mass reductions
in `LongCodeFiniteSupportNoisyCubeLocalComplexReduction` and
`LongCodeFiniteSupportNoisyCubeLocalComplexSqMassReduction` explain that distinction.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

@[simp] lemma longCodeChar_zero_point
    {q : ℕ} [NeZero q]
    (β x : LongCodePoint q 0) :
    longCodeChar (q := q) (R := 0) β x = 1 := by
  rw [longCodeChar_eq_stdAddChar_sum]
  simp

lemma complex_norm_rpow_three_eq_abs_pow_three
    (z : ℂ) :
    ‖z‖ ^ (3 : ℝ) = Complex.abs z ^ (3 : ℕ) := by
  simp

/-- Active/tail factorization of a long-code character under `insertAt`. -/
theorem longCodeChar_insertAt_eq_active_mul_tail
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (β : LongCodePoint q R)
    (x : LongCodePoint q (R + 1)) :
    longCodeChar (q := q) (R := R + 1) (longCodePointInsertAt (q := q) k b β) x
      =
    ZMod.stdAddChar (N := q) (b * x k) *
      longCodeChar (q := q) (R := R) β (longCodePointTail (q := q) k x) := by
  rw [longCodeChar_eq_stdAddChar_sum]
  have hsum :
      (∑ i : Fin (R + 1),
        longCodePointInsertAt (q := q) k b β i * x i)
        =
      b * x k + ∑ j : Fin R, β j * longCodePointTail (q := q) k x j := by
    simpa [longCodePointTail, longCodePointInsertAt, mul_comm, mul_left_comm, mul_assoc] using
      (Fin.sum_univ_succAbove
        (f := fun i : Fin (R + 1) =>
          longCodePointInsertAt (q := q) k b β i * x i)
        k)
  rw [hsum, AddChar.map_add_eq_mul, longCodeChar_eq_stdAddChar_sum]

/-- Tail coefficient family obtained by splitting a finite-support noisy character sum along one
active coordinate. -/
def longCodeFiniteSupportNoisyTailCoeffC
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R)
    (b : LongCodeValue q) : ℂ :=
  ∑ β : LongCodePoint q R,
    if longCodePointInsertAt (q := q) k b β ∈ s then
      (((((if b = 0 then 1 else η) * η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k b β))) *
        longCodeChar (q := q) (R := R) β xt
    else
      0

/-- Exact active-coordinate split of the finite-support noisy character sum. -/
theorem longCodeFiniteSupportNoisySumC_eq_sum_tailCoeff_mul_active
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1)) :
    longCodeFiniteSupportSumC
        (q := q) (R := R + 1)
        s
        (fun α => (((η ^ longCodeDegree (q := q) α : ℝ) : ℂ) * c α))
        x
      =
    ∑ b : LongCodeValue q,
      longCodeFiniteSupportNoisyTailCoeffC
          (q := q) (R := R) η k s c
          (longCodePointTail (q := q) k x) b *
        ZMod.stdAddChar (N := q) (b * x k) := by
  unfold longCodeFiniteSupportSumC
  have hfilter₁ :
      ∑ α ∈ s, ((((η ^ longCodeDegree (q := q) α : ℝ) : ℂ) * c α) *
        longCodeChar (q := q) (R := R + 1) α x)
        =
      Finset.sum
        (Finset.univ.filter (fun α : LongCodePoint q (R + 1) => α ∈ s))
        (fun α =>
          ((((η ^ longCodeDegree (q := q) α : ℝ) : ℂ) * c α) *
            longCodeChar (q := q) (R := R + 1) α x)) := by
    simp
  rw [hfilter₁, Finset.sum_filter]
  rw [sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro b hb
  let χ : ℂ := ZMod.stdAddChar (N := q) (b * x k)
  let F : LongCodePoint q R → ℂ := fun β =>
    if longCodePointInsertAt (q := q) k b β ∈ s then
      (((((if b = 0 then 1 else η) * η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k b β))) *
        longCodeChar (q := q) (R := R) β (longCodePointTail (q := q) k x)
    else
      0
  have hsplit :
      (∑ β : LongCodePoint q R,
        if longCodePointInsertAt (q := q) k b β ∈ s then
          ((((η ^ longCodeDegree (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β) : ℝ) : ℂ) *
            c (longCodePointInsertAt (q := q) k b β)) *
            longCodeChar (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β) x)
        else 0)
        =
      ∑ β : LongCodePoint q R, F β * χ := by
    refine Finset.sum_congr rfl ?_
    intro β hβ
    by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
    · rw [ite_eq_left hmem]
      unfold F
      rw [ite_eq_left hmem]
      rw [pow_longCodeDegree_insertAt (q := q) (R := R) η k b β]
      rw [longCodeChar_insertAt_eq_active_mul_tail (q := q) (R := R) k b β x]
      unfold χ
      ac_rfl
    · simp [F, hmem]
  calc
    (∑ β : LongCodePoint q R,
      if h : longCodePointInsertAt (q := q) k b β ∈ s then
        ((((η ^ longCodeDegree (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b β) : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k b β)) *
          longCodeChar (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b β) x)
      else 0)
      = ∑ β : LongCodePoint q R, F β * χ := hsplit
    _ = (∑ β : LongCodePoint q R, F β) * χ := by
      rw [← Finset.sum_mul]
    _ = _ := by
      simp [longCodeFiniteSupportNoisyTailCoeffC, F, χ, mul_comm]

/-- Exact local active cube theorem on arbitrary complex coefficient families. -/
def MooUniformQaryLongCodeActiveCoeffCubeAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ A : LongCodeValue q → ℂ,
    Probability.avg
      (fun a : LongCodeValue q =>
        Complex.abs (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)) ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ)

/-- Active-mass recursion premise for the finite-support cube reduction. -/
def MooUniformQaryLongCodeFiniteSupportActiveMassMomentAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
    ∀ k : Fin (R + 1),
    ∀ s : Finset (LongCodePoint q (R + 1)),
    ∀ c : LongCodePoint q (R + 1) → ℂ,
      Probability.avg
        (fun xt : LongCodePoint q R =>
          (longCodePaperRealActiveScaledSqMass (q := q) η
            (longCodeFiniteSupportNoisyTailCoeffC (q := q) (R := R) η k s c xt))
            ^ (3 / 2 : ℝ))
      ≤
    (Finset.sum s fun α => Complex.normSq (c α)) ^ (3 / 2 : ℝ)

theorem avg_abs_longCodeFiniteSupportSumC_update_le_of_activeCoeffCube
    {q R : ℕ} [NeZero q]
    {η : ℝ}
    (hactive : MooUniformQaryLongCodeActiveCoeffCubeAt q η)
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
    (longCodePaperRealActiveScaledSqMass (q := q) η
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
    _ ≤ (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := hactive A

theorem avg_abs_re_longCodeFiniteSupportSumC_update_le_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1)) :
    Probability.avg
      (fun a : LongCodeValue q =>
        |Complex.re
          (longCodeFiniteSupportSumC
            (q := q) (R := R + 1)
            s
            (fun α => (((η ^ longCodeDegree (q := q) α : ℝ) : ℂ) * c α))
            (Function.update x k a))| ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η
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
        |Complex.re
          (longCodeFiniteSupportSumC
            (q := q) (R := R + 1)
            s
            (fun α => (((η ^ longCodeDegree (q := q) α : ℝ) : ℂ) * c α))
            (Function.update x k a))| ^ (3 : ℕ))
      =
    Probability.avg
      (fun a : LongCodeValue q =>
        |Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))| ^ (3 : ℕ)) := by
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
    _ ≤ (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := by
          exact avg_abs_re_sum_mul_longCodeValueChar_le_scaledSqMass
            (q := q) hη hdisc A

theorem mooUniformQaryLongCodeFiniteSupportNoisyCubeAt_of_activeCoeffCubeAt_and_activeMassMomentAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hactive : MooUniformQaryLongCodeActiveCoeffCubeAt q η)
    (hmass : MooUniformQaryLongCodeFiniteSupportActiveMassMomentAt q η) :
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
            (longCodePaperRealActiveScaledSqMass (q := q) η
              (longCodeFiniteSupportNoisyTailCoeffC
                (q := q) (R := R) η k s c xt)) ^ (3 / 2 : ℝ)) := by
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
                avg_abs_longCodeFiniteSupportSumC_update_le_of_activeCoeffCube
                  (q := q) (R := R) hactive k s c
                  (longCodePointInsertAt (q := q) k 0 xt)
        _ ≤
        (Finset.sum s fun α => Complex.normSq (c α)) ^ (3 / 2 : ℝ) := by
              exact hmass k s c

end

end UniqueGames.ConstantRegime
