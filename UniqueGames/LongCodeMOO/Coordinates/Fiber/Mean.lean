import UniqueGames.LongCodeMOO.Coordinates.Fiber.Basic

/-!
# Fiberwise means of the coordinate block and free part

Averaging facts along an `i`-fiber, used in the one-coordinate replacement step:

* characters using coordinate `i` have zero mean along the `i`-fiber;
* the smoothed `i`-block therefore has fiber mean `0`;
* the smoothed `i`-free part is constant along the fiber.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

theorem avg_longCodeChar_update_eq_zero_of_coord_ne_zero
    {q R : ℕ} [NeZero q] (i : Fin R)
    {α x : LongCodePoint q R}
    (hα : α i ≠ 0) :
    ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
        ∑ a : LongCodeValue q,
          longCodeChar (q := q) α (Function.update x i a) = 0 := by
  simp_rw [longCodeChar_eq_stdAddChar_sum]
  have hsplit :
      ∑ a : LongCodeValue q,
        ZMod.stdAddChar (N := q)
          (∑ j : Fin R, α j * Function.update x i a j)
        =
      ∑ a : LongCodeValue q,
        ZMod.stdAddChar (N := q)
          (α i * a + Finset.sum (Finset.univ.erase i) (fun j : Fin R => α j * x j)) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    congr 1
    have hiuniv : i ∈ (Finset.univ : Finset (Fin R)) := by
      simp
    calc
      ∑ j : Fin R, α j * Function.update x i a j
        =
          Finset.sum (Finset.univ.erase i) (fun j : Fin R => α j * Function.update x i a j) +
            α i * Function.update x i a i := by
              rw [Finset.sum_eq_sum_sdiff_singleton_add
                (s := (Finset.univ : Finset (Fin R)))
                (f := fun j : Fin R => α j * Function.update x i a j)
                hiuniv]
              simp
      _ =
          α i * Function.update x i a i +
            Finset.sum (Finset.univ.erase i) (fun j : Fin R => α j * Function.update x i a j) := by
            rw [add_comm]
      _ = α i * a + Finset.sum (Finset.univ.erase i) (fun j : Fin R => α j * x j) := by
            rw [Function.update_self]
            congr 1
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [Function.update, hji]
  rw [hsplit]
  have hfactor :
      ∑ a : LongCodeValue q,
        ZMod.stdAddChar (N := q)
          (α i * a + Finset.sum (Finset.univ.erase i) (fun j : Fin R => α j * x j))
      =
      ZMod.stdAddChar (N := q) (Finset.sum (Finset.univ.erase i) (fun j : Fin R => α j * x j)) *
        ∑ a : LongCodeValue q, ZMod.stdAddChar (N := q) (α i * a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [AddChar.map_add_eq_mul]
    ring
  rw [hfactor, sum_stdAddChar_mul_eq_ite]
  simp [hα]

theorem avg_longCodeChar_update_eq_self_of_coord_zero
    {q R : ℕ} [NeZero q] (i : Fin R)
    {α x : LongCodePoint q R}
    (hα : α i = 0) :
    Probability.avg (fun a : LongCodeValue q =>
      (longCodeChar (q := q) α (Function.update x i a)).re) =
      (longCodeChar (q := q) α x).re := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
      (longCodeChar (q := q) α (Function.update x i a)).re)
      =
    Probability.avg (fun _ : LongCodeValue q => (longCodeChar (q := q) α x).re) := by
        apply Probability.avg_eq_of_const
        intro a
        congr 1
        apply longCodeChar_eq_of_eq_off_coord (q := q) i hα
        intro j hj
        simp [Function.update, hj]
    _ = (longCodeChar (q := q) α x).re := by
        simpa using avg_const ((longCodeChar (q := q) α x).re)

theorem sum_longCodeSmoothedLowDegreeCoordBlockC_update_eq_zero
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    ∑ a : LongCodeValue q,
      longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h
        (Function.update x i a) = 0 := by
  simp_rw [longCodeSmoothedLowDegreeCoordBlockC, longCodeNoiseC_fourierExpansion]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro α hα
  by_cases hblock : α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d
  · have hsum :
        (((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
            ∑ a : LongCodeValue q,
              longCodeChar (q := q) α (Function.update x i a)) = 0 :=
      avg_longCodeChar_update_eq_zero_of_coord_ne_zero (q := q) (R := R) i hblock.1
    have hcard_ne : ((Fintype.card (LongCodeValue q) : ℂ)) ≠ 0 := by
      have hcard_nat : Fintype.card (LongCodeValue q) ≠ 0 := by
        simpa [LongCodeValue] using (NeZero.ne q)
      exact_mod_cast hcard_nat
    have hchar :
        ∑ a : LongCodeValue q, longCodeChar (q := q) α (Function.update x i a) = 0 := by
      apply mul_left_cancel₀ hcard_ne
      simpa [mul_assoc] using hsum
    show
      (∑ x_1 : LongCodeValue q,
          longCodeFourierCoeff (q := q) (R := R)
              (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α *
            (((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeChar (q := q) α (Function.update x i x_1))) = 0
    let c : ℂ :=
      longCodeFourierCoeff (q := q) (R := R)
        (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α *
        ((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) α)
    calc
      (∑ x_1 : LongCodeValue q,
          longCodeFourierCoeff (q := q) (R := R)
              (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α *
            (((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeChar (q := q) α (Function.update x i x_1)))
        =
      ∑ x_1 : LongCodeValue q,
        c * longCodeChar (q := q) α (Function.update x i x_1) := by
          refine Finset.sum_congr rfl ?_
          intro x_1 hx
          simp [c, mul_assoc]
      _ = c * ∑ x_1 : LongCodeValue q,
            longCodeChar (q := q) α (Function.update x i x_1) := by
              rw [Finset.mul_sum]
      _ = 0 := by
            rw [hchar]
            simp [c]
  · rw [longCodeFourierCoeff_lowDegreeCoordBlockC]
    simp [hblock]

/-- The smoothed low-degree `i`-block has mean `0` along every `i`-fiber. -/
theorem avg_longCodeSmoothedLowDegreeCoordBlock_update_eq_zero
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
        (Function.update x i a)) = 0 := by
  unfold Probability.avg longCodeSmoothedLowDegreeCoordBlock
  have hsum :
      ∑ a : LongCodeValue q,
        longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h
          (Function.update x i a) = 0 :=
    sum_longCodeSmoothedLowDegreeCoordBlockC_update_eq_zero
      (q := q) (R := R) γ d i h x
  have hre :
      ∑ a : LongCodeValue q,
        Complex.re
          (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h
            (Function.update x i a)) = 0 := by
    simpa using congrArg Complex.re hsum
  rw [hre]
  simp

/-- The average of the smoothed low-degree `i`-free part along the `i`-fiber through `x` is its
value at `x`. -/
theorem avg_longCodeSmoothedLowDegreeCoordFreePart_update_eq_self
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h
        (Function.update x i a))
      =
    longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h x := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
      longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h
        (Function.update x i a))
      =
    Probability.avg (fun _ : LongCodeValue q =>
      longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h x) := by
        apply Probability.avg_eq_of_const
        intro a
        simpa using longCodeSmoothedLowDegreeCoordFreePart_update
          (q := q) (R := R) γ d i h x a
    _ = longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h x := by
        simpa using avg_const
          (longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h x)
