import UniqueGames.LongCodeMOO.Smoothed.CoordinateBlock

/-!
# Coordinate-free part is constant on fibers

For the one-coordinate replacement step of the invariance principle of Mossel, O'Donnell and
Oleszkiewicz, the part of the smoothed low-degree polynomial built from characters with `α i = 0`
does not depend on coordinate `i`: it is constant on the fibers of the projection forgetting `i`.
This file proves that fact on the discrete cube, via the Fourier coefficients of the
`i`-free part.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

theorem longCodeChar_eq_of_eq_off_coord
    {q R : ℕ} [NeZero q] (i : Fin R)
    {α x y : LongCodePoint q R}
    (hα : α i = 0)
    (hxy : ∀ j : Fin R, j ≠ i → x j = y j) :
    longCodeChar (q := q) α x = longCodeChar (q := q) α y := by
  rw [longCodeChar_eq_stdAddChar_sum, longCodeChar_eq_stdAddChar_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  by_cases hji : j = i
  · subst hji
    simp [hα]
  · simp [hxy j hji]

theorem longCodeFourierCoeff_lowDegreeCoordFreePartC
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeComplexFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R)
      (longCodeLowDegreeCoordFreePartC (q := q) (R := R) d i h) β
      =
    if β i = 0 ∧ longCodeDegree (q := q) β ≤ d then
      longCodeFourierCoeff (q := q) (R := R) h β
    else 0 := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => α i = 0 ∧ longCodeDegree (q := q) α ≤ d)
  unfold longCodeFourierCoeff longCodeLowDegreeCoordFreePartC
  have hswap :
      Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
                (fun α =>
                  longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
              conj (longCodeChar (q := q) β x))
        =
      Finset.sum s
        (fun α =>
          longCodeFourierCoeff (q := q) (R := R) h α *
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x))) := by
    calc
      Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
                (fun α =>
                  longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
              conj (longCodeChar (q := q) β x))
          =
        Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
              (fun α =>
                (longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
                  conj (longCodeChar (q := q) β x))) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            rw [Finset.sum_mul]
      _ =
        Finset.sum s
          (fun α =>
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                (longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x) *
                  conj (longCodeChar (q := q) β x))) := by
            rw [Finset.sum_comm]
      _ = _ := by
            refine Finset.sum_congr rfl ?_
            intro α hα
            simp_rw [mul_assoc]
            rw [Finset.mul_sum]
  rw [hswap]
  have hscale :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum s
            (fun α =>
              longCodeFourierCoeff (q := q) (R := R) h α *
                Finset.sum Finset.univ
                  (fun x : LongCodePoint q R =>
                    longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))
        =
      Finset.sum s
        (fun α =>
          longCodeFourierCoeff (q := q) (R := R) h α *
            (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
              Finset.sum Finset.univ
                (fun x : LongCodePoint q R =>
                  longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro α hα
    ring
  rw [hscale]
  have havg (α : LongCodePoint q R) :
      (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          Finset.sum Finset.univ
            (fun x : LongCodePoint q R =>
              longCodeChar (q := q) α x * conj (longCodeChar (q := q) β x)))
        =
      if α = β then 1 else 0 := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (avg_longCodeChar_mul_conj_eq_ite (q := q) (R := R) α β)
  simp_rw [havg]
  by_cases hβ : β i = 0 ∧ longCodeDegree (q := q) β ≤ d
  · rw [Finset.sum_eq_single β]
    · simp [hβ, longCodeFourierCoeff]
    · intro α hα hαβ
      have : α ≠ β := hαβ
      simp [this]
    · have : β ∈ s := by
          simp [s, hβ]
      simp [s, this]
  · have hnot : β ∉ s := by
          simp [s, hβ]
    rw [Finset.sum_eq_zero]
    · simp [hβ]
    · intro α hα
      have : α ≠ β := by
        intro hEq
        subst hEq
        exact hnot hα
      simp [this]

theorem longCodeLowDegreeCoordFreePartC_eq_of_eq_off_coord
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeComplexFunc q R)
    {x y : LongCodePoint q R}
    (hxy : ∀ j : Fin R, j ≠ i → x j = y j) :
    longCodeLowDegreeCoordFreePartC (q := q) (R := R) d i h x =
      longCodeLowDegreeCoordFreePartC (q := q) (R := R) d i h y := by
  unfold longCodeLowDegreeCoordFreePartC
  refine Finset.sum_congr rfl ?_
  intro α hα
  have hα0 : α i = 0 := (Finset.mem_filter.mp hα).2.1
  rw [longCodeChar_eq_of_eq_off_coord (q := q) i hα0 hxy]

theorem longCodeFourierCoeff_smoothedLowDegreeCoordFreePartC
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R)
      (longCodeSmoothedLowDegreeCoordFreePartC (q := q) (R := R) γ d i h) β
      =
    ((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      (if β i = 0 ∧ longCodeDegree (q := q) β ≤ d then
        longCodeFourierCoeffReal (q := q) (R := R) h β
      else 0) := by
  unfold longCodeSmoothedLowDegreeCoordFreePartC
  rw [longCodeNoiseC_fourierCoeff_eq]
  rw [longCodeFourierCoeff_lowDegreeCoordFreePartC]
  simp [longCodeFourierCoeffReal]

theorem longCodeSmoothedLowDegreeCoordFreePartC_eq_of_eq_off_coord
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R)
    {x y : LongCodePoint q R}
    (hxy : ∀ j : Fin R, j ≠ i → x j = y j) :
    longCodeSmoothedLowDegreeCoordFreePartC (q := q) (R := R) γ d i h x =
      longCodeSmoothedLowDegreeCoordFreePartC (q := q) (R := R) γ d i h y := by
  unfold longCodeSmoothedLowDegreeCoordFreePartC
  rw [longCodeNoiseC_fourierExpansion, longCodeNoiseC_fourierExpansion]
  refine Finset.sum_congr rfl ?_
  intro α hα
  by_cases hfree : α i = 0 ∧ longCodeDegree (q := q) α ≤ d
  · rw [longCodeChar_eq_of_eq_off_coord (q := q) i hfree.1 hxy]
  · rw [longCodeFourierCoeff_lowDegreeCoordFreePartC]
    simp [hfree]

theorem longCodeSmoothedLowDegreeCoordFreePart_eq_of_eq_off_coord
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R)
    {x y : LongCodePoint q R}
    (hxy : ∀ j : Fin R, j ≠ i → x j = y j) :
    longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h x =
      longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h y := by
  unfold longCodeSmoothedLowDegreeCoordFreePart
  rw [longCodeSmoothedLowDegreeCoordFreePartC_eq_of_eq_off_coord (q := q) (R := R) γ d i h hxy]

/-- The smoothed low-degree `i`-free part is unchanged when coordinate `i` of the input is
replaced. -/
theorem longCodeSmoothedLowDegreeCoordFreePart_update
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) (a : LongCodeValue q) :
    longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h (Function.update x i a) =
      longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h x := by
  apply longCodeSmoothedLowDegreeCoordFreePart_eq_of_eq_off_coord (q := q) (R := R) γ d i h
  intro j hj
  simp [Function.update, hj]
