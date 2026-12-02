import UniqueGames.LongCodeMOO.Coordinates.Active.ComplexSqMass

/-!
# Second moment of the discrete active block

For a Gaussian vector `z` invariant under negating labels (`LongCodePaperGaussianNegInvariant`),
this file proves the Parseval identity

`∑ u, d_u² = ∑ a, |c_a|²`

(`longCodePaperCoordinateActiveComplexSqMassLaw`), where `d_u` are the real-basis coefficients
of the discrete active block and `c_a` the complex coefficients of the active Gaussian variables
`z_{(k, a)}`. The analogous identity with `(Re c_a)²` in place of `|c_a|²` fails in general for
`q > 2`. The proof combines the active-character expansion of
`UniqueGames.LongCodeMOO.Coordinates.Active.Coeff` with the complex Parseval theorem of
`UniqueGames.LongCodeMOO.Coordinates.Active.ComplexSqMass`.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- If `A (-b) = conj (A b)` for all `b`, the second moment of `Re ∑_b A b · χ_b` is
`∑_b |A b|²`: the sum is then real-valued, so complex Parseval applies to its real part. -/
theorem avg_sq_re_sum_mul_longCodeValueChar_eq_sum_normSq_of_symm
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ)
    (hA : ∀ b, A (-b) = Complex.conj (A b)) :
    Probability.avg (fun a : LongCodeValue q =>
      (Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
      =
    ∑ b : LongCodeValue q, Complex.normSq (A b) := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
        (Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
      =
    Probability.avg (fun a : LongCodeValue q =>
      Complex.normSq (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))) := by
        refine Probability.avg_eq_of_const ?_
        intro a
        let z : ℂ := ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)
        have him : z.im = 0 := by
          simpa [z] using sum_mul_longCodeValueChar_im_eq_zero_of_symm (q := q) A hA a
        have hnorm : (Complex.re z) ^ (2 : ℕ) = Complex.normSq z := by
          simp [Complex.normSq, pow_two, him]
        simpa [z] using hnorm
    _ = ∑ b : LongCodeValue q, Complex.normSq (A b) := by
        exact avg_normSq_sum_mul_longCodeValueChar_eq_sum_normSq (q := q) A

/-- For neg-invariant `z`, the second moment over `a` of `Re ∑_b A b · χ_b(a)`, with `A` the
active coefficient family, is `∑_a |c_a|²`. -/
theorem avg_sq_re_sum_activeCoeffC_eq_sum_normSq_labelCoeffC_of_negInvariant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (hz : LongCodePaperGaussianNegInvariant (q := q) (R := R) z) :
    Probability.avg (fun a : LongCodeValue q =>
      (Complex.re (∑ b : LongCodeValue q,
        longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b *
          ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
      =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq (longCodePaperCoordinateGaussianLabelCoeffC
        (q := q) (R := R) γ d k h a x z) := by
  let A : LongCodeValue q → ℂ :=
    longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z
  have hA : ∀ b, A (-b) = Complex.conj (A b) := by
    intro b
    simpa [A] using
      longCodePaperCoordinateActiveCoeffC_neg_eq_conj
        (q := q) (R := R) γ d k h x z hz b
  calc
    Probability.avg (fun a : LongCodeValue q =>
        (Complex.re (∑ b : LongCodeValue q,
          longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b *
            ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
      =
    ∑ b : LongCodeValue q, Complex.normSq (A b) := by
        simpa [A] using
          avg_sq_re_sum_mul_longCodeValueChar_eq_sum_normSq_of_symm (q := q) A hA
    _ =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq (longCodePaperCoordinateGaussianLabelCoeffC
        (q := q) (R := R) γ d k h a x z) := by
          simpa [A] using
            sum_normSq_longCodePaperCoordinateActiveCoeffC_eq_sum_normSq
              (q := q) (R := R) γ d k h x z

/-- For neg-invariant `z`, the sum of the squared real-basis coefficients of the discrete active
block equals `∑_a |c_a|²`, the squared norms of the complex coefficients of the active Gaussian
variables. -/
theorem longCodePaperCoordinateActiveComplexSqMassLaw
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (hz : LongCodePaperGaussianNegInvariant (q := q) (R := R) z) :
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ)
      =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq (longCodePaperCoordinateGaussianLabelCoeffC
        (q := q) (R := R) γ d k h a x z) := by
  calc
    ∑ u : LongCodePaperRealCoord q,
        (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ)
      =
    Probability.avg (fun a : LongCodeValue q =>
      (Complex.re (∑ b : LongCodeValue q,
        longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b *
          ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ)) := by
          symm
          exact avg_sq_re_sum_activeCoeffC_eq_sum_sq_realCoeff
            (q := q) (R := R) γ d k h x z
    _ =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq (longCodePaperCoordinateGaussianLabelCoeffC
        (q := q) (R := R) γ d k h a x z) := by
          exact avg_sq_re_sum_activeCoeffC_eq_sum_normSq_labelCoeffC_of_negInvariant
            (q := q) (R := R) γ d k h x z hz

end

end
end UniqueGames
