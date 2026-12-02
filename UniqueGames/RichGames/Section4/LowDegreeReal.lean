import UniqueGames.RichGames.Influence
import UniqueGames.LongCodeMOO.Coordinates.LowDegreeProjection
import UniqueGames.LongCodeMOO.RealChain.Ensemble.PairingAlgebra

/-!
# The real low-degree truncation `f^{≤d}`

§4 of Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141), works throughout with the
splitting `f = f^{≤d} + f^{>d}` of a real-valued function.  The long-code library supplies the
two Fourier projections only as complex operators (`longCodeLowDegreePartC`,
`longCodeHighDegreePartC`, in `UniqueGames.LongCodeMOO.Coordinates.LowDegreeProjection`), so this
file defines the real ones and proves the two properties §4 uses:

* `longCodeInfluence (f^{≤d}) i = I_i^{≤d}[f]`  (`longCodeInfluence_lowDegreePartReal`);
* `‖f - f^{≤d}‖₂² = ‖f^{>d}‖₂²`  (`avg_sq_sub_lowDegreePartReal`).

The one thing that has to be checked is that the complex projection of a real function is
real-valued.  It is, for the usual reason: the Fourier modes pair up as `α ↦ -α`
(`longCodeFourierCoeffReal_neg_eq_conj`, `longCodeChar_neg_eq_conj`), and the degree filter is
stable under that involution (`longCodeDegree_neg`).
-/

namespace UniqueGames.RichGames

open Finset
open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

variable {q R : ℕ} [NeZero q]

/-! ## Reality of the two complex projections -/

/-- The low-degree projection of a **real** function is conjugation-invariant. -/
theorem conj_longCodeLowDegreePartC (d : ℕ) (f : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    conj (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify f) x)
      = longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify f) x := by
  classical
  unfold longCodeLowDegreePartC
  rw [map_sum]
  refine Finset.sum_bij (fun α _ => -α) ?_ ?_ ?_ ?_
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    rwa [longCodeDegree_neg]
  · intro α₁ h₁ α₂ h₂ hEq
    simpa using congrArg Neg.neg hEq
  · intro α hα
    refine ⟨-α, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    rwa [longCodeDegree_neg]
  · intro α _
    rw [map_mul]
    rw [show longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify f) (-α)
        = longCodeFourierCoeffReal (q := q) (R := R) f (-α) from rfl,
      longCodeFourierCoeffReal_neg_eq_conj, longCodeChar_neg_eq_conj]

/-- The high-degree projection of a **real** function is conjugation-invariant. -/
theorem conj_longCodeHighDegreePartC (d : ℕ) (f : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    conj (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) x)
      = longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) x := by
  classical
  unfold longCodeHighDegreePartC
  rw [map_sum]
  refine Finset.sum_bij (fun α _ => -α) ?_ ?_ ?_ ?_
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    rwa [longCodeDegree_neg]
  · intro α₁ h₁ α₂ h₂ hEq
    simpa using congrArg Neg.neg hEq
  · intro α hα
    refine ⟨-α, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    rwa [longCodeDegree_neg]
  · intro α _
    rw [map_mul]
    rw [show longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify f) (-α)
        = longCodeFourierCoeffReal (q := q) (R := R) f (-α) from rfl,
      longCodeFourierCoeffReal_neg_eq_conj, longCodeChar_neg_eq_conj]

/-! ## `f^{≤d}` and `f^{>d}` as real functions -/

/-- **`f^{≤d}`**: the real part of the complex low-degree projection
`∑_{deg α ≤ d} f̂(α) χ_α` of a real function `f`. The projection is itself real-valued
(`lowDegreePartReal_coe`). -/
def lowDegreePartReal (d : ℕ) (f : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun x => (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify f) x).re

/-- **`f^{>d}`**: the real part of the complex high-degree projection
`∑_{deg α > d} f̂(α) χ_α` of a real function `f`. The projection is itself real-valued
(`highDegreePartReal_coe`). -/
def highDegreePartReal (d : ℕ) (f : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun x => (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) x).re

theorem lowDegreePartReal_coe (d : ℕ) (f : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    ((lowDegreePartReal (q := q) (R := R) d f x : ℝ) : ℂ)
      = longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify f) x := by
  have him : (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify f) x).im = 0 := by
    have h := congrArg Complex.im (conj_longCodeLowDegreePartC (q := q) (R := R) d f x)
    simp only [Complex.conj_im] at h
    linarith
  refine Complex.ext ?_ ?_
  · simp [lowDegreePartReal]
  · simp [him]

theorem highDegreePartReal_coe (d : ℕ) (f : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    ((highDegreePartReal (q := q) (R := R) d f x : ℝ) : ℂ)
      = longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) x := by
  have him : (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) x).im = 0 := by
    have h := congrArg Complex.im (conj_longCodeHighDegreePartC (q := q) (R := R) d f x)
    simp only [Complex.conj_im] at h
    linarith
  refine Complex.ext ?_ ?_
  · simp [highDegreePartReal]
  · simp [him]

/-- **The splitting `f = f^{≤d} + f^{>d}`**, pointwise and over `ℝ`. -/
theorem lowDegreePartReal_add_highDegreePartReal (d : ℕ) (f : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    f x = lowDegreePartReal (q := q) (R := R) d f x
      + highDegreePartReal (q := q) (R := R) d f x := by
  have h := longCodeLowDegreePartC_add_highDegreePartC (q := q) (R := R) d
    (longCodeComplexify f) x
  rw [← lowDegreePartReal_coe (q := q) (R := R) d f x,
    ← highDegreePartReal_coe (q := q) (R := R) d f x] at h
  have h' : ((lowDegreePartReal (q := q) (R := R) d f x
      + highDegreePartReal (q := q) (R := R) d f x : ℝ) : ℂ) = ((f x : ℝ) : ℂ) := by
    push_cast
    exact h
  exact_mod_cast h'.symm

/-! ## The two properties §4 uses -/

/-- The Fourier coefficients of `f^{≤d}` are those of `f` in degree at most `d`, and `0` above. -/
theorem longCodeFourierCoeffReal_lowDegreePartReal (d : ℕ) (f : LongCodeRealFunc q R)
    (β : LongCodePoint q R) :
    longCodeFourierCoeffReal (q := q) (R := R) (lowDegreePartReal (q := q) (R := R) d f) β
      = if longCodeDegree (q := q) β ≤ d then
          longCodeFourierCoeffReal (q := q) (R := R) f β else 0 := by
  have hfun : longCodeComplexify (lowDegreePartReal (q := q) (R := R) d f)
      = longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify f) :=
    funext (lowDegreePartReal_coe (q := q) (R := R) d f)
  show longCodeFourierCoeff (q := q) (R := R)
      (longCodeComplexify (lowDegreePartReal (q := q) (R := R) d f)) β = _
  rw [hfun, longCodeFourierCoeff_lowDegreePartC]

/-- **`I_i[f^{≤d}] = I_i^{≤d}[f]`.**  This is what turns Lemma 3.2's hypothesis
`∀ i, I_i^{≤d}[f] ≤ τ` into a hypothesis about the function `u = f^{≤d}` that Lemma 4.11 takes. -/
theorem longCodeInfluence_lowDegreePartReal (d : ℕ) (f : LongCodeRealFunc q R) (i : Fin R) :
    longCodeInfluence (q := q) (R := R) (lowDegreePartReal (q := q) (R := R) d f) i
      = longCodeLowDegreeInfluence (q := q) (R := R) d f i := by
  classical
  rw [longCodeInfluence_eq, longCodeLowDegreeInfluence,
    show (univ.filter fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d)
        = (univ.filter fun α : LongCodePoint q R => α i ≠ 0).filter
          (fun α => longCodeDegree (q := q) α ≤ d) from by
      rw [Finset.filter_filter]]
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [longCodeFourierCoeffReal_lowDegreePartReal]
  by_cases hd : longCodeDegree (q := q) α ≤ d <;> simp [hd]

/-- **`‖f - f^{≤d}‖₂² = ‖f^{>d}‖₂²`**, the `γ` of Lemma 3.2. -/
theorem avg_sq_sub_lowDegreePartReal (d : ℕ) (f : LongCodeRealFunc q R) :
    Probability.avg (fun z : LongCodePoint q R =>
        (f z - lowDegreePartReal (q := q) (R := R) d f z) ^ 2)
      = longCodeHighDegreeFourierMass (q := q) (R := R) d f := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card (LongCodePoint q R) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hpt : ∀ z : LongCodePoint q R,
      (f z - lowDegreePartReal (q := q) (R := R) d f z) ^ 2
        = Complex.normSq (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) z) := by
    intro z
    have hz : f z - lowDegreePartReal (q := q) (R := R) d f z
        = highDegreePartReal (q := q) (R := R) d f z := by
      have := lowDegreePartReal_add_highDegreePartReal (q := q) (R := R) d f z
      linarith
    rw [hz, ← highDegreePartReal_coe (q := q) (R := R) d f z]
    simp [Complex.normSq_apply, sq]
  -- the Parseval identity, pulled back from `ℂ`
  have hpar := longCodeHighDegreePartC_l2_eq_real (q := q) (R := R) d f
  have hconj : ∀ z : LongCodePoint q R,
      longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) z *
          conj (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) z)
        = ((Complex.normSq
            (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) z) : ℝ) : ℂ) :=
    fun z => Complex.mul_conj _
  rw [Finset.sum_congr rfl (fun z (_ : z ∈ (univ : Finset (LongCodePoint q R))) => hconj z)]
    at hpar
  have hsum : ((∑ z : LongCodePoint q R,
      Complex.normSq
        (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) z) : ℝ) : ℂ)
      = ((Fintype.card (LongCodePoint q R) : ℝ) : ℂ)
        * ((longCodeHighDegreeFourierMass (q := q) (R := R) d f : ℝ) : ℂ) := by
    have hcard : ((Fintype.card (LongCodePoint q R) : ℂ)) ≠ 0 := by
      exact_mod_cast ne_of_gt (show (0:ℝ) < (Fintype.card (LongCodePoint q R) : ℝ) from hNpos)
    push_cast
    field_simp at hpar ⊢
    linear_combination hpar
  have hreal : (∑ z : LongCodePoint q R,
      Complex.normSq
        (longCodeHighDegreePartC (q := q) (R := R) d (longCodeComplexify f) z))
      = (Fintype.card (LongCodePoint q R) : ℝ)
        * longCodeHighDegreeFourierMass (q := q) (R := R) d f := by
    exact_mod_cast hsum
  show (∑ z : LongCodePoint q R,
      (f z - lowDegreePartReal (q := q) (R := R) d f z) ^ 2)
      / (Fintype.card (LongCodePoint q R) : ℝ) = _
  rw [Finset.sum_congr rfl (fun z (_ : z ∈ (univ : Finset (LongCodePoint q R))) => hpt z), hreal]
  field_simp

end

end UniqueGames.RichGames
