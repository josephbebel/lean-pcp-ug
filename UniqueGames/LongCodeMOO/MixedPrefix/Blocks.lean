import UniqueGames.LongCode.Influence

/-!
# Last-support blocks of the low-degree discrete polynomial

The coordinate blocks `{α : α i ≠ 0}` overlap for different `i`. A replacement chain over the
coordinates instead uses the disjoint blocks of frequencies whose *largest* support coordinate is
`i`, the last-support blocks.

This file contains the discrete side:

* the last-support predicate `longCodeLastCoordBlockPred`;
* the corresponding low-degree Fourier block `longCodeLowDegreeLastCoordBlockC`;
* its `L²` mass formula `longCodeLowDegreeLastCoordBlockC_l2_eq_real`;
* the bound of that mass by the low-degree influence at `i`.

The Gaussian last-support blocks and their stability formulas are in the modules
`UniqueGames.LongCodeMOO.GaussianLastBlock.*`.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The last-support predicate: `α` has degree at most `d`, `α i ≠ 0`, and `α j = 0` for every
`j > i`, so `i` is the largest coordinate in the support of `α`. -/
def longCodeLastCoordBlockPred
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (α : LongCodePoint q R) : Prop :=
  α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d ∧ ∀ j : Fin R, i < j → α j = 0

instance decidableLongCodeLastCoordBlockPred
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) :
    DecidablePred (longCodeLastCoordBlockPred (q := q) d i) := by
  classical
  intro α
  infer_instance

/-- The last-support block at `i` of the degree-`d` part of a complex long-code function `h`:
`∑ ĥ(α) χ_α` over the frequencies `α` with `longCodeLastCoordBlockPred d i α`. -/
def longCodeLowDegreeLastCoordBlockC
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeComplexFunc q R) : LongCodeComplexFunc q R :=
  fun x =>
    Finset.sum
      (Finset.univ.filter fun α : LongCodePoint q R =>
        longCodeLastCoordBlockPred (q := q) d i α)
      (fun α =>
        longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x)

/-- The Fourier coefficients of the last-support block are those of `h` on the block and `0`
off it. -/
theorem longCodeFourierCoeff_lowDegreeLastCoordBlockC
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeComplexFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R)
      (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i h) β
      =
    if longCodeLastCoordBlockPred (q := q) d i β then
      longCodeFourierCoeff (q := q) (R := R) h β
    else 0 := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      longCodeLastCoordBlockPred (q := q) d i α
  unfold longCodeFourierCoeff longCodeLowDegreeLastCoordBlockC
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
  by_cases hβ : longCodeLastCoordBlockPred (q := q) d i β
  · rw [Finset.sum_eq_single β]
    · simp [hβ, longCodeFourierCoeff]
    · intro α hα hαβ
      have : α ≠ β := hαβ
      simp [this]
    · have : β ∈ s := by
        simp [s, hβ]
      simp [s, this]
  · have hnot :
        β ∉ s := by
          simp [s, hβ]
    rw [Finset.sum_eq_zero]
    · simp [hβ]
    · intro α hα
      have : α ≠ β := by
        intro hEq
        subst hEq
        exact hnot hα
      simp [this]

/-- Parseval for the last-support block of a real function: its `L²` norm squared is
`∑ |ĥ(α)|²` over the frequencies of the block. -/
theorem longCodeLowDegreeLastCoordBlockC_l2_eq_real
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x *
            conj
              (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x)
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x *
            conj
              (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x)
      =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R)
          (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α *
        conj
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α) := by
          exact longCodeParseval (q := q) (R := R)
            (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h))
            (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h))
    _ =
      ((∑ α : LongCodePoint q R,
        Complex.normSq
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α)) : ℂ) := by
          refine Finset.sum_congr rfl ?_
          intro α hα
          rw [Complex.mul_conj]
    _ =
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          have hsum :
              ∑ α : LongCodePoint q R,
                Complex.normSq
                  (longCodeFourierCoeff (q := q) (R := R)
                    (longCodeLowDegreeLastCoordBlockC (q := q) (R := R) d i (longCodeComplexify h)) α)
                =
              Finset.sum
                (Finset.univ.filter
                  (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
                (fun α => Complex.normSq (longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α)) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl ?_
                  intro α hα
                  by_cases hpred : longCodeLastCoordBlockPred (q := q) d i α
                  · simp [longCodeFourierCoeff_lowDegreeLastCoordBlockC, hpred, Complex.normSq]
                  · simp [longCodeFourierCoeff_lowDegreeLastCoordBlockC, hpred]
          exact_mod_cast hsum

/-- The Fourier mass `∑ |ĥ(α)|²` of the last-support block at `i` is at most the low-degree
influence of `h` at `i`. By `longCodeLowDegreeLastCoordBlockC_l2_eq_real` this mass is the
`L²` norm squared of the block. -/
theorem longCodeLowDegreeLastCoordBlockMass_le_influence
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  unfold longCodeLowDegreeInfluence
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (by
      intro α hα
      rw [Finset.mem_filter] at hα
      unfold longCodeLastCoordBlockPred at hα
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hα.2.1, hα.2.2.1⟩)
    (by
      intro α hα hmem
      exact Complex.normSq_nonneg _)

end

end
end UniqueGames
