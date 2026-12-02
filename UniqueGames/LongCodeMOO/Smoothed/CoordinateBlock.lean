import UniqueGames.LongCodeMOO.Coordinates.LowDegreeWeightedInfluence
import UniqueGames.LongCodeMOO.Coordinates.Block.Basic
import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic

/-!
# The coordinate block of the smoothed low-degree part

Applying the noise operator `T_{1-γ}` to the coordinate blocks of
`UniqueGames.LongCodeMOO.Coordinates.Block.Basic` splits the smoothed low-degree part
`T_{1-γ} h^{≤ d}` of a long-code function into the part not using coordinate `i` and the
`i`-block `∑_{α i ≠ 0, |α| ≤ d} (1 - γ)^{|α|} ĥ(α) χ_α`. This file proves that the `L²` mass of
the `i`-block is the weighted low-degree influence of `i` with weight `(1 - γ)^2`, hence at most
the unweighted low-degree influence when `0 ≤ γ ≤ 1`. This is the discrete-side bound used in the
one-coordinate replacement step of the invariance principle.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The smoothed `i`-block `T_{1-γ}` applied to the degree-`≤ d` Fourier block of `h` using
coordinate `i`, as a complex function. -/
def longCodeSmoothedLowDegreeCoordBlockC
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) : LongCodeComplexFunc q R :=
  longCodeNoiseC (q := q) (R := R) (1 - γ)
    (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h))

/-- `T_{1-γ}` applied to the degree-`≤ d` Fourier part of `h` not using coordinate `i`, as a
complex function. -/
def longCodeSmoothedLowDegreeCoordFreePartC
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) : LongCodeComplexFunc q R :=
  longCodeNoiseC (q := q) (R := R) (1 - γ)
    (longCodeLowDegreeCoordFreePartC (q := q) (R := R) d i (longCodeComplexify h))

/-- The real part of `longCodeSmoothedLowDegreeCoordBlockC`. -/
def longCodeSmoothedLowDegreeCoordBlock
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun x => Complex.re (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x)

/-- The real part of `longCodeSmoothedLowDegreeCoordFreePartC`. -/
def longCodeSmoothedLowDegreeCoordFreePart
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun x => Complex.re (longCodeSmoothedLowDegreeCoordFreePartC (q := q) (R := R) γ d i h x)

theorem longCodeSmoothedLowDegreeCoordFreePartC_add_block
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    longCodeSmoothedLowDegreeCoordFreePartC (q := q) (R := R) γ d i h x +
      longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x
      =
    longCodeNoiseC (q := q) (R := R) (1 - γ)
      (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x := by
  unfold longCodeSmoothedLowDegreeCoordFreePartC longCodeSmoothedLowDegreeCoordBlockC
  calc
    longCodeNoiseC (q := q) (R := R) (1 - γ)
        (longCodeLowDegreeCoordFreePartC (q := q) (R := R) d i (longCodeComplexify h)) x +
      longCodeNoiseC (q := q) (R := R) (1 - γ)
        (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) x
      =
    longCodeNoiseC (q := q) (R := R) (1 - γ)
      (fun y =>
        longCodeLowDegreeCoordFreePartC (q := q) (R := R) d i (longCodeComplexify h) y +
          longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) y) x := by
        symm
        simpa using congrFun
          (longCodeNoiseC_add (q := q) (R := R) (1 - γ)
            (longCodeLowDegreeCoordFreePartC (q := q) (R := R) d i (longCodeComplexify h))
            (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h))) x
    _ =
    longCodeNoiseC (q := q) (R := R) (1 - γ)
      (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x := by
        congr 1
        ext y
        exact longCodeLowDegreeCoordFreePartC_add_block
          (q := q) (R := R) d i (longCodeComplexify h) y

theorem longCodeSmoothedLowDegreeCoordFreePart_add_block
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h x +
      longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x
      =
    longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x := by
  unfold longCodeSmoothedLowDegreeCoordFreePart longCodeSmoothedLowDegreeCoordBlock
    longCodeSmoothedLowDegreePart
  rw [← Complex.add_re]
  rw [longCodeSmoothedLowDegreeCoordFreePartC_add_block]

theorem longCodeFourierCoeff_smoothedLowDegreeCoordBlockC
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R)
      (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h) β
      =
    ((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      (if β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d then
        longCodeFourierCoeffReal (q := q) (R := R) h β
      else 0) := by
  unfold longCodeSmoothedLowDegreeCoordBlockC
  rw [longCodeNoiseC_fourierCoeff_eq]
  rw [longCodeFourierCoeff_lowDegreeCoordBlockC]
  simp [longCodeFourierCoeffReal]

/-- The `L²` mass of the smoothed `i`-block is the weighted low-degree influence
`∑_{α i ≠ 0, |α| ≤ d} (1 - γ)^{2|α|} |ĥ(α)|^2`. -/
theorem longCodeSmoothedLowDegreeCoordBlockC_l2_eq_weightedInfluence
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x *
            conj
              (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x)
      =
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d)
  unfold longCodeLowDegreeWeightedInfluence
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x *
            conj
              (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x)
      =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R)
          (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h) α *
        conj
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h) α) := by
          exact longCodeParseval (q := q) (R := R)
            (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h)
            (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h)
    _ =
    ((∑ α : LongCodePoint q R,
        Complex.normSq
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h) α) : ℝ) : ℂ) := by
          calc
            ∑ α : LongCodePoint q R,
                longCodeFourierCoeff (q := q) (R := R)
                    (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h) α *
                  conj
                    (longCodeFourierCoeff (q := q) (R := R)
                      (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h) α)
              =
            ∑ α : LongCodePoint q R,
                (Complex.normSq
                  (longCodeFourierCoeff (q := q) (R := R)
                    (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h) α) : ℂ) := by
                refine Finset.sum_congr rfl ?_
                intro α hα
                rw [Complex.mul_conj]
            _ =
            ((∑ α : LongCodePoint q R,
                Complex.normSq
                  (longCodeFourierCoeff (q := q) (R := R)
                    (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h) α) : ℝ) : ℂ) := by
                simp
    _ =
    ((Finset.sum s
        (fun α =>
          Complex.normSq
            (((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeFourierCoeffReal (q := q) (R := R) h α)) : ℝ) : ℂ) := by
          have hsum :
              ∑ α : LongCodePoint q R,
                Complex.normSq
                  (longCodeFourierCoeff (q := q) (R := R)
                    (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h) α)
                = Finset.sum s (fun α =>
                  Complex.normSq
                    (((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
                      longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl ?_
            intro α hα
            by_cases hpred : α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d
            · simp [longCodeFourierCoeff_smoothedLowDegreeCoordBlockC, hpred]
            · simp [longCodeFourierCoeff_smoothedLowDegreeCoordBlockC, hpred]
          exact_mod_cast hsum
    _ =
    ((Finset.sum s
        (fun α =>
          ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) : ℝ) : ℂ) := by
          have hsum' :
              Finset.sum s (fun α =>
                  Complex.normSq
                    (((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
                      longCodeFourierCoeffReal (q := q) (R := R) h α)) =
              Finset.sum s (fun α =>
                  ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
                    Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
            refine Finset.sum_congr rfl ?_
            intro α hα
            rw [Complex.normSq_mul]
            have hpow :
                Complex.normSq ((1 - γ : ℂ) ^ longCodeDegree (q := q) α)
                  =
                ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α := by
              induction longCodeDegree (q := q) α with
              | zero =>
                  simp
              | succ n ih =>
                  have hbase : Complex.normSq (1 - γ : ℂ) = (1 - γ) * (1 - γ) := by
                    simpa using Complex.normSq_ofReal (1 - γ)
                  rw [pow_succ, Complex.normSq_mul, ih, hbase, pow_succ]
                  ring
            rw [hpow]
          exact_mod_cast hsum'
    _ =
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
          simp [longCodeLowDegreeWeightedInfluence, s, ne_eq]

theorem avg_sq_longCodeSmoothedLowDegreeCoordBlock_le_weightedInfluence
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      ≤
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
  have hpoint :
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq
          (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x)) := by
    exact Slice.avg_le_avg_of_mono fun x _ => by
      unfold longCodeSmoothedLowDegreeCoordBlock
      simpa [pow_two] using
        Complex.re_sq_le_normSq
          (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x)
  have hnorm :
      Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq
          (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x))
        =
      longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
    have hnormC :
        (↑(Probability.avg (fun x : LongCodePoint q R =>
          Complex.normSq
            (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x))) : ℂ)
          =
        ↑(longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i) := by
      have hsumEq :
          ∑ x : LongCodePoint q R,
            (Complex.normSq
              (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x) : ℂ)
            =
          ∑ x : LongCodePoint q R,
            longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x *
              conj
                (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [Complex.normSq_eq_conj_mul_self]
        ring_nf
      calc
        (↑(Probability.avg (fun x : LongCodePoint q R =>
            Complex.normSq
              (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x))) : ℂ)
          =
        ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ x : LongCodePoint q R,
            (Complex.normSq
              (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x) : ℂ) := by
            simp [Probability.avg, div_eq_mul_inv, mul_comm]
        _ =
        ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ x : LongCodePoint q R,
            longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x *
              conj
                (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x) := by
            rw [hsumEq]
        _ =
        ↑(longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i) :=
          longCodeSmoothedLowDegreeCoordBlockC_l2_eq_weightedInfluence
            (q := q) (R := R) γ d i h
    exact Complex.ofReal_injective hnormC
  exact hpoint.trans (le_of_eq hnorm)

/-- For `0 ≤ γ ≤ 1`, the second moment of the real smoothed `i`-block is at most the degree-`≤ d`
influence of coordinate `i`. -/
theorem avg_sq_longCodeSmoothedLowDegreeCoordBlock_le_influence
    {q R : ℕ} [NeZero q] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      ≤
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i :=
      avg_sq_longCodeSmoothedLowDegreeCoordBlock_le_weightedInfluence
        (q := q) (R := R) γ d i h
    _ ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
      apply longCodeLowDegreeWeightedInfluence_le_lowDegreeInfluence (q := q) (R := R)
      · positivity
      · have hsub : 0 ≤ 1 - γ := by linarith
        nlinarith

end

end
end UniqueGames
