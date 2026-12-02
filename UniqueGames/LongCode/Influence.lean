import UniqueGames.LongCode.FourierExpansion
import UniqueGames.LongCode.Variance

/-!
# Low-degree influences on the `q`-ary long-code cube

Low-degree influences for real-valued functions on the `q`-ary long-code cube.

This file defines the degree-`≤ L` influence `longCodeLowDegreeInfluence`, expresses the variance
as the Fourier mass on nonzero characters (`longCodeVariance_eq_sum_nonzero_fourierMass`), and
proves that the total degree-`≤ L` influence is at most `L` times the variance
(`sum_longCodeLowDegreeInfluence_le`).
-/

namespace UniqueGames
section
open Boolean

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- A real-valued function on the long-code cube, viewed as complex-valued. -/
abbrev longCodeComplexify
    {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) : LongCodeComplexFunc q R :=
  fun x => h x

/-- The Fourier coefficient `ĥ(α)` of a real-valued function. -/
abbrev longCodeFourierCoeffReal
    {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) (α : LongCodePoint q R) : ℂ :=
  longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α

/-- The degree-`≤ L` influence of coordinate `i` on `h`: the Fourier mass `∑ |ĥ(α)|²` over the
characters `α` with `α i ≠ 0` and `|α| ≤ L`. -/
def longCodeLowDegreeInfluence
    {q R : ℕ} [NeZero q] (L : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) : ℝ :=
  Finset.sum
    (Finset.univ.filter fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L)
    (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

theorem longCodeFourierCoeffReal_zero_eq_mean
    {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) :
    longCodeFourierCoeffReal (q := q) (R := R) h 0 = longCodeMean h := by
  unfold longCodeFourierCoeffReal longCodeFourierCoeff longCodeComplexify longCodeMean Probability.avg
  simp [longCodeChar, stdLinearAddCharPi, div_eq_mul_inv, mul_comm]

/-- The variance of `h` is its Fourier mass on the nonzero characters. -/
theorem longCodeVariance_eq_sum_nonzero_fourierMass
    {q R : ℕ} [NeZero q] (h : LongCodeRealFunc q R) :
    longCodeVariance h
      =
    Finset.sum
      (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0)
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  have hparseval :=
    longCodeParseval (q := q) (R := R) (longCodeComplexify h) (longCodeComplexify h)
  have hmean :
      Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h 0)
        =
      (longCodeMean h) ^ 2 := by
    rw [longCodeFourierCoeffReal_zero_eq_mean (q := q) (R := R) h]
    simp [pow_two]
  have hsplit :
      ∑ α : LongCodePoint q R,
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
        =
      Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h 0) +
        Finset.sum
          (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0)
          (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
    simp [Finset.filter_ne']
  have hleft :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ x : LongCodePoint q R,
            longCodeComplexify h x * conj (longCodeComplexify h x)
        =
      ↑(Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)) := by
    unfold Probability.avg longCodeComplexify
    simp [div_eq_mul_inv, pow_two, mul_comm]
  have hright :
      ∑ α : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h α *
          conj (longCodeFourierCoeffReal (q := q) (R := R) h α)
        =
      ↑(∑ α : LongCodePoint q R,
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
    simp [Complex.mul_conj]
  have havgSq :
      Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)
        =
      ∑ α : LongCodePoint q R,
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
    have havgSqC :
        (↑(Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)) : ℂ)
          =
        (↑(∑ α : LongCodePoint q R,
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) : ℂ) := by
      calc
        (↑(Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)) : ℂ)
          =
        ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ x : LongCodePoint q R,
            longCodeComplexify h x * conj (longCodeComplexify h x) := by
              exact hleft.symm
        _ =
        ∑ α : LongCodePoint q R,
          longCodeFourierCoeffReal (q := q) (R := R) h α *
            conj (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
              exact hparseval
        _ =
        (↑(∑ α : LongCodePoint q R,
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) : ℂ) := by
              exact hright
    exact Complex.ofReal_injective havgSqC
  calc
    longCodeVariance h
      = Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2) - (longCodeMean h) ^ 2 := by
          rfl
    _ =
      (∑ α : LongCodePoint q R,
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) -
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h 0) := by
          rw [havgSq]
          rw [hmean]
    _ =
      Finset.sum
        (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0)
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          rw [hsplit]
          ring_nf

/-- The total degree-`≤ L` influence `∑_i Inf_i^{≤L}(h)` is at most `L · Var(h)`. -/
theorem sum_longCodeLowDegreeInfluence_le
    {q R : ℕ} [NeZero q] (L : ℕ) (h : LongCodeRealFunc q R) :
    ∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L h i
      ≤
    (L : ℝ) * longCodeVariance h := by
  classical
  let w : LongCodePoint q R → ℝ := fun α =>
    Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
  have hsplitZero :
      ∑ α : LongCodePoint q R,
        (((Finset.univ.filter fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L).card : ℕ) :
          ℝ) * w α
        =
      Finset.sum
        (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0)
        (fun α =>
          (((Finset.univ.filter fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L).card : ℕ) :
            ℝ) * w α) := by
    have hsplit :
        ∑ α : LongCodePoint q R,
          (((Finset.univ.filter fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L).card :
            ℕ) : ℝ) * w α
          =
        Finset.sum
          (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0)
          (fun α =>
            (((Finset.univ.filter fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L).card :
              ℕ) : ℝ) * w α) +
        Finset.sum
          (Finset.univ.filter fun α : LongCodePoint q R => ¬ α ≠ 0)
          (fun α =>
            (((Finset.univ.filter fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L).card :
              ℕ) : ℝ) * w α) := by
      simpa using
        (Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ)
          (p := fun α : LongCodePoint q R => α ≠ 0)
          (f := fun α =>
            (((Finset.univ.filter fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L).card :
              ℕ) : ℝ) * w α)).symm
    have hzero :
        Finset.sum
          (Finset.univ.filter fun α : LongCodePoint q R => ¬ α ≠ 0)
          (fun α =>
            (((Finset.univ.filter fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L).card :
              ℕ) : ℝ) * w α) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro α hα
      simp at hα
      subst α
      simp [w, longCodeDegree, longCodeSupport]
    rw [hsplit, hzero, add_zero]
  calc
    ∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) L h i
      =
      ∑ α : LongCodePoint q R,
        (((Finset.univ.filter fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L).card : ℕ) :
          ℝ) * w α := by
          unfold longCodeLowDegreeInfluence
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro α hα
          rw [← Finset.sum_filter]
          simp [w, Finset.sum_const, nsmul_eq_mul]
    _ =
    Finset.sum
      (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0)
      (fun α =>
        (((Finset.univ.filter fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L).card : ℕ) :
          ℝ) * w α) := by
          exact hsplitZero
    _ ≤
    Finset.sum
      (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0)
      (fun α => (L : ℝ) * w α) := by
          refine Finset.sum_le_sum ?_
          intro α hα
          by_cases hdeg : longCodeDegree (q := q) α ≤ L
          · have hcard_le :
              (((Finset.univ.filter
                  (fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L)).card : ℕ) : ℝ)
                ≤ L := by
                have hsubset :
                    Finset.univ.filter
                        (fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L)
                      ⊆
                    Finset.univ.filter (fun i : Fin R => α i ≠ 0) := by
                  intro i hi
                  simp at hi ⊢
                  exact hi.1
                calc
                  (((Finset.univ.filter
                      (fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L)).card : ℕ) : ℝ)
                    ≤ (((Finset.univ.filter fun i : Fin R => α i ≠ 0).card : ℕ) : ℝ) := by
                        exact_mod_cast Finset.card_le_card hsubset
                  _ = longCodeDegree (q := q) α := by
                        simp [longCodeDegree, longCodeSupport]
                  _ ≤ L := by exact_mod_cast hdeg
            gcongr
            exact Complex.normSq_nonneg _
          · have hfilter :
              Finset.univ.filter (fun i : Fin R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L) = ∅ := by
                ext i
                simp [hdeg]
            simp [hfilter, w]
            exact mul_nonneg (Nat.cast_nonneg L) (Complex.normSq_nonneg _)
    _ = (L : ℝ) *
      Finset.sum
        (Finset.univ.filter fun α : LongCodePoint q R => α ≠ 0)
        (fun α => w α) := by
          rw [Finset.mul_sum]
    _ = (L : ℝ) * longCodeVariance h := by
          rw [longCodeVariance_eq_sum_nonzero_fourierMass (q := q) (R := R) h]

end

end
end UniqueGames
