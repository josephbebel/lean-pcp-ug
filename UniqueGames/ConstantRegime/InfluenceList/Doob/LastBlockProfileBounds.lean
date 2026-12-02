import UniqueGames.ConstantRegime.InfluenceList.Doob.ExactTailSplit

/-!
# Last-coordinate block profile bounds

Function-level low/high last-support blocks are controlled by the exact scalar
profiles used in the tail-aware Doob theorem.  The high-degree block bound lives
with its definition; this file adds the corresponding sharper low-degree bound
against `longCodeLowDegreeLastCoordProfile`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/--
The real smoothed low-degree last-support block has `L²` mass bounded by the
exact smoothed last-coordinate profile, not just by the ordinary influence.
-/
theorem avg_sq_longCodeSmoothedLowDegreeLastCoordBlock_le_lastCoordProfile
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      ≤
    longCodeLowDegreeLastCoordProfile
      (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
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
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
        (fun α =>
          ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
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
        intro x _hx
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
    _ =
    longCodeLowDegreeLastCoordProfile
      (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
        rw [hnorm]
        rfl

end

end UniqueGames.ConstantRegime
