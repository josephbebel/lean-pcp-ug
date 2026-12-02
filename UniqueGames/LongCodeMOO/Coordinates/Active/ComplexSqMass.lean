import UniqueGames.LongCodeMOO.Coordinates.Active.Coeff
import Gaussian.Measure.MeanComplex
import UniqueGames.LongCodeMOO.RealChain.Ensemble.Basic

/-!
# Complex Parseval identities for the active coefficients

For a coefficient family `A : ZMod q → ℂ`, the average over `a` of `|∑_b A b · χ_b(a)|²` is
`∑_b |A b|²` (`avg_normSq_sum_mul_longCodeValueChar_eq_sum_normSq`), so the second moment of
its real part is at most `∑_b |A b|²`. Applied to the active coefficient family, this bounds the
sum of the squared real-basis coefficients of the discrete active block by `∑_a |c_a|²`, the
squared norms of the complex coefficients of the active Gaussian variables. The bound involves
both the real and the imaginary parts of `c_a`; with `(Re c_a)²` alone it would discard the
imaginary contribution.
-/

namespace UniqueGames
section

open Gaussian
open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

lemma longCodeValueCavg_eq_avgC
    {q : ℕ} [NeZero q] (f : LongCodeValue q → ℂ) :
    longCodeValueCavg (q := q) f = avgC f := by
  unfold longCodeValueCavg avgC
  simp [div_eq_mul_inv, mul_comm]

/-- Complex Parseval on `ZMod q`: the complex average of `|∑_b A b · χ_b(a)|²` over `a` is
`∑_b |A b|²`. -/
theorem longCodeValueCavg_normSq_sum_mul_longCodeValueChar_eq_sum_normSq
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ) :
    longCodeValueCavg (q := q) (fun a : LongCodeValue q =>
      ((Complex.normSq
        (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))) : ℂ))
      =
    ∑ b : LongCodeValue q, ((Complex.normSq (A b)) : ℂ) := by
  let B : LongCodeValue q → LongCodeValue q → ℂ := fun a b =>
    ZMod.stdAddChar (N := q) (b * a)
  have hnorm :
      avgC (fun a : LongCodeValue q =>
        ((Complex.normSq (∑ b : LongCodeValue q, A b * B a b)) : ℂ))
        =
      ∑ b : LongCodeValue q,
        ∑ b' : LongCodeValue q,
          Complex.conj (A b) * A b' *
            avgC (fun a : LongCodeValue q => B a b' * Complex.conj (B a b)) := by
    have hexpand :
        ∀ a : LongCodeValue q,
          ((Complex.normSq (∑ b : LongCodeValue q, A b * B a b)) : ℂ)
            =
          ∑ b : LongCodeValue q,
            ∑ b' : LongCodeValue q,
              Complex.conj (A b) * A b' *
                (B a b' * Complex.conj (B a b)) := by
      intro a
      rw [Complex.normSq_eq_conj_mul_self]
      rw [Complex.conj_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [Complex.conj_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro b' hb'
      ring_nf
    calc
      avgC (fun a : LongCodeValue q =>
          ((Complex.normSq (∑ b : LongCodeValue q, A b * B a b)) : ℂ))
        =
      avgC (fun a : LongCodeValue q =>
        ∑ b : LongCodeValue q,
          ∑ b' : LongCodeValue q,
            Complex.conj (A b) * A b' * (B a b' * Complex.conj (B a b))) := by
              exact avgC_eq_of_const hexpand
      _ =
      ∑ b : LongCodeValue q,
        ∑ b' : LongCodeValue q,
          Complex.conj (A b) * A b' *
            avgC (fun a : LongCodeValue q => B a b' * Complex.conj (B a b)) := by
              unfold avgC
              rw [Finset.sum_comm
                (s := (Finset.univ : Finset (LongCodeValue q)))
                (t := Finset.univ)
                (f := fun a b =>
                  Finset.sum Finset.univ
                    (fun b' =>
                      Complex.conj (A b) * A b' * (B a b' * Complex.conj (B a b))))]
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl ?_
              intro b hb
              rw [Finset.sum_comm
                (s := (Finset.univ : Finset (LongCodeValue q)))
                (t := Finset.univ)
                (f := fun a b' =>
                  Complex.conj (A b) * A b' * (B a b' * Complex.conj (B a b)))]
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl ?_
              intro b' hb'
              rw [div_eq_mul_inv, ← Finset.mul_sum]
              ring
  calc
    longCodeValueCavg (q := q) (fun a : LongCodeValue q =>
        ((Complex.normSq
          (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))) : ℂ))
      =
    avgC (fun a : LongCodeValue q =>
      ((Complex.normSq
        (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))) : ℂ)) := by
          rw [longCodeValueCavg_eq_avgC]
    _ =
    ∑ b : LongCodeValue q,
      ∑ b' : LongCodeValue q,
        Complex.conj (A b) * A b' *
          avgC (fun a : LongCodeValue q =>
            ZMod.stdAddChar (N := q) (b' * a) *
              Complex.conj (ZMod.stdAddChar (N := q) (b * a))) := by
          simpa [B] using hnorm
    _ =
    ∑ b : LongCodeValue q,
      ∑ b' : LongCodeValue q,
        Complex.conj (A b) * A b' * (if b' = b then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          refine Finset.sum_congr rfl ?_
          intro b' hb'
          congr 1
          rw [← longCodeValueCavg_eq_avgC]
          simpa [longCodeValueChar] using avg_longCodeValueChar_mul_conj_eq_ite (q := q) b' b
    _ = ∑ b : LongCodeValue q, ((Complex.normSq (A b)) : ℂ) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          rw [Finset.sum_eq_single b]
          · simp [Complex.normSq_eq_conj_mul_self]
          · intro b' hb' hne
            simp [hne]
          · intro hb'
            simp at hb'

/-- Parseval on `ZMod q`: the average over `a` of `|∑_b A b · χ_b(a)|²` is `∑_b |A b|²`. -/
theorem avg_normSq_sum_mul_longCodeValueChar_eq_sum_normSq
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ) :
    Probability.avg (fun a : LongCodeValue q =>
      Complex.normSq (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)))
      =
    ∑ b : LongCodeValue q, Complex.normSq (A b) := by
  have hcomplex :=
    longCodeValueCavg_normSq_sum_mul_longCodeValueChar_eq_sum_normSq (q := q) A
  have hre := congrArg Complex.re hcomplex
  rw [longCodeValueCavg_re] at hre
  simpa using hre

/-- The second moment of `Re ∑_b A b · χ_b` is at most `∑_b |A b|²`. -/
theorem avg_sq_re_sum_mul_longCodeValueChar_le_sum_normSq
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ) :
    Probability.avg (fun a : LongCodeValue q =>
      (Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))) ^ 2)
      ≤
    ∑ b : LongCodeValue q, Complex.normSq (A b) := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
        (Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))) ^ 2)
      ≤
    Probability.avg (fun a : LongCodeValue q =>
        Complex.normSq (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))) := by
          exact Slice.avg_le_avg_of_mono (α := LongCodeValue q) (fun a _ => by
            let S : ℂ :=
              ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)
            have him_nonneg :
                0 ≤ (Complex.im S) ^ 2 := by
              exact sq_nonneg _
            have hnorm : Complex.normSq S = (Complex.re S) ^ 2 + (Complex.im S) ^ 2 := by
              simp [Complex.normSq, pow_two]
            rw [hnorm]
            have : (Complex.re S) ^ 2 ≤ (Complex.re S) ^ 2 + (Complex.im S) ^ 2 := by
              linarith
            simpa [S])
    _ = ∑ b : LongCodeValue q, Complex.normSq (A b) := by
        exact avg_normSq_sum_mul_longCodeValueChar_eq_sum_normSq (q := q) A

/-- The squared norms of the active coefficient family sum to `∑_a |c_a|²` over the nonzero
labels, since `A 0 = 0`. -/
theorem sum_normSq_longCodePaperCoordinateActiveCoeffC_eq_sum_normSq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    ∑ b : LongCodeValue q,
      Complex.normSq (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b)
      =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq (longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z) := by
  classical
  calc
    ∑ b : LongCodeValue q,
      Complex.normSq (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b)
        =
    ∑ b : LongCodeValue q,
      if hb : b = 0 then
        0
      else
        Complex.normSq
          (longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h ⟨b, hb⟩ x z) := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            by_cases hb0 : b = 0
            · simp [longCodePaperCoordinateActiveCoeffC, hb0]
            · simp [longCodePaperCoordinateActiveCoeffC, hb0]
    _ =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq (longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z) := by
          have hsplit :
              (∑ b : LongCodeValue q,
                if hb : b = 0 then
                  0
                else
                  Complex.normSq
                    (longCodePaperCoordinateGaussianLabelCoeffC
                      (q := q) (R := R) γ d k h ⟨b, hb⟩ x z))
                =
              ∑ b : {b : LongCodeValue q // b ≠ 0},
                Complex.normSq
                  (longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h b x z) := by
                    rw [Fintype.sum_eq_add_sum_subtype_ne
                      (f := fun b : LongCodeValue q =>
                        if hb : b = 0 then
                          0
                        else
                          Complex.normSq
                            (longCodePaperCoordinateGaussianLabelCoeffC
                              (q := q) (R := R) γ d k h ⟨b, hb⟩ x z))
                      (a := (0 : LongCodeValue q))]
                    simp
                    refine Finset.sum_congr rfl ?_
                    intro b hb
                    by_cases hb0 : (b : LongCodeValue q) = 0
                    · exact (b.2 hb0).elim
                    · simp [hb0]
          rw [hsplit]

/-- The squared real-basis coefficients of the discrete active block sum to at most
`∑_b |A b|²`, with `A` the active coefficient family. -/
theorem sum_sq_longCodePaperCoordinateDiscreteRealCoeff_le_sum_normSq_activeCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ)
      ≤
    ∑ b : LongCodeValue q,
      Complex.normSq (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b) := by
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
    _ ≤
    ∑ b : LongCodeValue q,
      Complex.normSq (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b) := by
          exact avg_sq_re_sum_mul_longCodeValueChar_le_sum_normSq
            (q := q)
            (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z)

/-- The squared real-basis coefficients of the discrete active block sum to at most
`∑_a |c_a|²`, the squared norms of the complex coefficients of the active Gaussian variables. -/
theorem sum_sq_longCodePaperCoordinateDiscreteRealCoeff_le_sum_normSq_labelCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ)
      ≤
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq (longCodePaperCoordinateGaussianLabelCoeffC
        (q := q) (R := R) γ d k h a x z) := by
  calc
    ∑ u : LongCodePaperRealCoord q,
        (longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ)
      ≤
    ∑ b : LongCodeValue q,
      Complex.normSq (longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d k h x z b) := by
          exact sum_sq_longCodePaperCoordinateDiscreteRealCoeff_le_sum_normSq_activeCoeffC
            (q := q) (R := R) γ d k h x z
    _ =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq (longCodePaperCoordinateGaussianLabelCoeffC
        (q := q) (R := R) γ d k h a x z) := by
          exact sum_normSq_longCodePaperCoordinateActiveCoeffC_eq_sum_normSq
            (q := q) (R := R) γ d k h x z

end

end
end UniqueGames
