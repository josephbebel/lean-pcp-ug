import UniqueGames.LongCodeMOO.MixedPrefix.Blocks
import UniqueGames.LongCodeMOO.Smoothed.CoordinateBlock

/-!
# Last-support blocks of the smoothed low-degree part

The coordinate blocks of `UniqueGames.LongCodeMOO.Smoothed.CoordinateBlock` collect the
frequencies using a fixed coordinate, so they overlap across coordinates. The smoothed
**last-support** blocks defined here collect instead the frequencies `α` of degree at most `d`
whose largest support coordinate is `i`; these partition the nonconstant frequencies, so the
smoothed low-degree polynomial is their sum plus its mean. This file computes the Fourier
coefficients and the `L²` mass of each block and bounds the mass by the weighted low-degree
influence of `i` with weight `(1 - γ)^2`.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The smoothed last-support block at `i`: `T_{1-γ}` applied to the sum of `ĥ(α) χ_α` over the
frequencies `α` of degree at most `d` whose largest support coordinate is `i`, as a complex
function. -/
def longCodeSmoothedLowDegreeLastCoordBlockC
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) : LongCodeComplexFunc q R :=
  longCodeNoiseC (q := q) (R := R) (1 - γ)
    (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h))

/-- The real part of `longCodeSmoothedLowDegreeLastCoordBlockC`. -/
def longCodeSmoothedLowDegreeLastCoordBlock
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun x =>
    Complex.re
      (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)

theorem longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R)
      (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) β
      =
    ((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      (if longCodeLastCoordBlockPred (q := q) d i β then
        longCodeFourierCoeffReal (q := q) (R := R) h β
      else 0) := by
  unfold longCodeSmoothedLowDegreeLastCoordBlockC
  rw [longCodeNoiseC_fourierCoeff_eq]
  rw [longCodeFourierCoeff_lowDegreeLastCoordBlockC]
  simp [longCodeFourierCoeffReal]

theorem longCodeSmoothedLowDegreeLastCoordBlockC_l2_eq_weightedMass
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x *
            conj
              (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)
      =
    ((Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α =>
        ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) : ℝ) : ℂ) := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α)
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x *
            conj
              (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)
      =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R)
          (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α *
        conj
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α) := by
          exact longCodeParseval (q := q) (R := R)
            (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h)
            (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h)
    _ =
      ((∑ α : LongCodePoint q R,
        Complex.normSq
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α) : ℝ) : ℂ) := by
            calc
              ∑ α : LongCodePoint q R,
                  longCodeFourierCoeff (q := q) (R := R)
                      (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α *
                    conj
                      (longCodeFourierCoeff (q := q) (R := R)
                        (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α)
                =
              ∑ α : LongCodePoint q R,
                  (Complex.normSq
                    (longCodeFourierCoeff (q := q) (R := R)
                      (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α) : ℂ) := by
                  refine Finset.sum_congr rfl ?_
                  intro α hα
                  rw [Complex.mul_conj]
              _ =
              ((∑ α : LongCodePoint q R,
                  Complex.normSq
                    (longCodeFourierCoeff (q := q) (R := R)
                      (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α) : ℝ) : ℂ) := by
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
                      (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α)
                  = Finset.sum s (fun α =>
                    Complex.normSq
                      (((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
                        longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl ?_
              intro α hα
              by_cases hpred : longCodeLastCoordBlockPred (q := q) d i α
              · simp [longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC, hpred]
              · simp [longCodeFourierCoeff_smoothedLowDegreeLastCoordBlockC, hpred]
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

/-- The second moment of the real smoothed last-support block at `i` is at most the weighted
low-degree influence of `i` with weight `(1 - γ)^2`. -/
theorem avg_sq_longCodeSmoothedLowDegreeLastCoordBlock_le_weightedInfluence
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      ≤
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
  have hpoint :
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq
          (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) := by
    exact Slice.avg_le_avg_of_mono fun x _ => by
      unfold longCodeSmoothedLowDegreeLastCoordBlock
      simpa [pow_two] using
        Complex.re_sq_le_normSq
          (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)
  have hnorm :
      Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq
          (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x))
        =
      (Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
        (fun α =>
          ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))) := by
    have hnormC :
        (↑(Probability.avg (fun x : LongCodePoint q R =>
          Complex.normSq
            (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x))) : ℂ)
          =
        (((Finset.sum
            (Finset.univ.filter
              (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
            (fun α =>
              ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
                Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))) : ℝ) : ℂ) := by
      have hsumEq :
          ∑ x : LongCodePoint q R,
            (Complex.normSq
              (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x) : ℂ)
            =
          ∑ x : LongCodePoint q R,
            longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x *
              conj
                (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [Complex.normSq_eq_conj_mul_self]
        ring_nf
      calc
        (↑(Probability.avg (fun x : LongCodePoint q R =>
          Complex.normSq
            (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x))) : ℂ)
          =
        ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ x : LongCodePoint q R,
            longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x *
              conj
                (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x) := by
                  unfold Probability.avg
                  rw [show (((∑ x : LongCodePoint q R,
                      Complex.normSq
                        (longCodeSmoothedLowDegreeLastCoordBlockC
                          (q := q) (R := R) γ d i h x)) /
                        (Fintype.card (LongCodePoint q R) : ℝ) : ℝ) : ℂ)
                      =
                    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                      ∑ x : LongCodePoint q R,
                        (Complex.normSq
                          (longCodeSmoothedLowDegreeLastCoordBlockC
                            (q := q) (R := R) γ d i h x) : ℂ) by
                    simp [div_eq_mul_inv, mul_comm]]
                  rw [hsumEq]
        _ = (((Finset.sum
            (Finset.univ.filter
              (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
            (fun α =>
              ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
                Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))) : ℝ) : ℂ) := by
                exact longCodeSmoothedLowDegreeLastCoordBlockC_l2_eq_weightedMass
                  (q := q) (R := R) γ d i h
    exact Complex.ofReal_injective hnormC
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      Complex.normSq
        (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) := hpoint
    _ = Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α =>
        ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := hnorm
    _ ≤ longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
      unfold longCodeLowDegreeWeightedInfluence
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (by
          intro α hα
          have hsrc := Finset.mem_filter.mp hα
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ α, ?_⟩
          unfold longCodeLastCoordBlockPred at hsrc
          exact ⟨hsrc.2.1, hsrc.2.2.1⟩)
        (by
          intro α hα hmem
          have hpow : 0 ≤ ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α := by
            exact pow_nonneg (sq_nonneg (1 - γ)) _
          nlinarith [hpow, Complex.normSq_nonneg (longCodeFourierCoeffReal (q := q) (R := R) h α)])

end

end
end UniqueGames
