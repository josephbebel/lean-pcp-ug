import UniqueGames.ConstantRegime.InfluenceList.Doob.ExactTailSplit
import UniqueGames.LongCodeMOO.Coordinates.Fiber.Mean

/-!
# Smoothed high-degree last-support blocks

The exact tail-aware Doob profiles already name the high-degree last-support
Fourier mass.  This file adds the corresponding function-level block, needed to
split the actual smoothed Doob increment into a low-degree piece and a
high-degree tail piece.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- High-degree Fourier block whose largest support coordinate is `i`. -/
def longCodeHighDegreeLastCoordBlockC
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeComplexFunc q R) : LongCodeComplexFunc q R :=
  fun x =>
    Finset.sum
      (Finset.univ.filter fun α : LongCodePoint q R =>
        longCodeHighDegreeLastCoordBlockPred (q := q) d i α)
      (fun α =>
        longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α x)

theorem longCodeFourierCoeff_highDegreeLastCoordBlockC
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeComplexFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R)
      (longCodeHighDegreeLastCoordBlockC (q := q) (R := R) d i h) β
      =
    if longCodeHighDegreeLastCoordBlockPred (q := q) d i β then
      longCodeFourierCoeff (q := q) (R := R) h β
    else 0 := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R =>
      longCodeHighDegreeLastCoordBlockPred (q := q) d i α
  unfold longCodeFourierCoeff longCodeHighDegreeLastCoordBlockC
  have hswap :
      Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
                (fun α =>
                  longCodeFourierCoeff (q := q) (R := R) h α *
                    longCodeChar (q := q) α x) *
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
                  longCodeFourierCoeff (q := q) (R := R) h α *
                    longCodeChar (q := q) α x) *
              conj (longCodeChar (q := q) β x))
          =
        Finset.sum Finset.univ
          (fun x : LongCodePoint q R =>
            Finset.sum s
              (fun α =>
                (longCodeFourierCoeff (q := q) (R := R) h α *
                    longCodeChar (q := q) α x) *
                  conj (longCodeChar (q := q) β x))) := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [Finset.sum_mul]
      _ =
        Finset.sum s
          (fun α =>
            Finset.sum Finset.univ
              (fun x : LongCodePoint q R =>
                (longCodeFourierCoeff (q := q) (R := R) h α *
                    longCodeChar (q := q) α x) *
                  conj (longCodeChar (q := q) β x))) := by
            rw [Finset.sum_comm]
      _ = _ := by
            refine Finset.sum_congr rfl ?_
            intro α _hα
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
    intro α _hα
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
  by_cases hβ : longCodeHighDegreeLastCoordBlockPred (q := q) d i β
  · rw [Finset.sum_eq_single β]
    · simp [hβ, longCodeFourierCoeff]
    · intro α _hα hαβ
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

/-- Smoothed high-degree last-support block. -/
def longCodeSmoothedHighDegreeLastCoordBlockC
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) : LongCodeComplexFunc q R :=
  longCodeNoiseC (q := q) (R := R) (1 - γ)
    (longCodeHighDegreeLastCoordBlockC
      (q := q) (R := R) d i (longCodeComplexify h))

/-- Real part of the smoothed high-degree last-support block. -/
def longCodeSmoothedHighDegreeLastCoordBlock
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) : LongCodeRealFunc q R :=
  fun x =>
    Complex.re
      (longCodeSmoothedHighDegreeLastCoordBlockC
        (q := q) (R := R) γ d i h x)

theorem longCodeFourierCoeff_smoothedHighDegreeLastCoordBlockC
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (β : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R)
      (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h) β
      =
    ((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      (if longCodeHighDegreeLastCoordBlockPred (q := q) d i β then
        longCodeFourierCoeffReal (q := q) (R := R) h β
      else 0) := by
  unfold longCodeSmoothedHighDegreeLastCoordBlockC
  rw [longCodeNoiseC_fourierCoeff_eq]
  rw [longCodeFourierCoeff_highDegreeLastCoordBlockC]
  simp [longCodeFourierCoeffReal]

theorem sum_longCodeSmoothedHighDegreeLastCoordBlockC_update_eq_zero
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    ∑ a : LongCodeValue q,
      longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h
        (Function.update x i a) = 0 := by
  simp_rw [longCodeSmoothedHighDegreeLastCoordBlockC, longCodeNoiseC_fourierExpansion]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro α _hα
  by_cases hblock : longCodeHighDegreeLastCoordBlockPred (q := q) d i α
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
    let c : ℂ :=
      longCodeFourierCoeff (q := q) (R := R)
        (longCodeHighDegreeLastCoordBlockC
          (q := q) (R := R) d i (longCodeComplexify h)) α *
        ((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) α)
    calc
      (∑ x_1 : LongCodeValue q,
          longCodeFourierCoeff (q := q) (R := R)
              (longCodeHighDegreeLastCoordBlockC
                (q := q) (R := R) d i (longCodeComplexify h)) α *
            (((↑(1 - γ) : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeChar (q := q) α (Function.update x i x_1)))
        =
      ∑ x_1 : LongCodeValue q,
        c * longCodeChar (q := q) α (Function.update x i x_1) := by
          refine Finset.sum_congr rfl ?_
          intro x_1 _hx
          simp [c, mul_assoc]
      _ = c * ∑ x_1 : LongCodeValue q,
            longCodeChar (q := q) α (Function.update x i x_1) := by
              rw [Finset.mul_sum]
      _ = 0 := by
            rw [hchar]
            simp [c]
  · rw [longCodeFourierCoeff_highDegreeLastCoordBlockC]
    simp [hblock]

theorem avg_longCodeSmoothedHighDegreeLastCoordBlock_update_eq_zero
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodeSmoothedHighDegreeLastCoordBlock (q := q) (R := R) γ d i h
        (Function.update x i a)) = 0 := by
  unfold Probability.avg longCodeSmoothedHighDegreeLastCoordBlock
  have hsum :
      ∑ a : LongCodeValue q,
        longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h
          (Function.update x i a) = 0 :=
    sum_longCodeSmoothedHighDegreeLastCoordBlockC_update_eq_zero
      (q := q) (R := R) γ d i h x
  have hre :
      ∑ a : LongCodeValue q,
        Complex.re
          (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h
            (Function.update x i a)) = 0 := by
    simpa using congrArg Complex.re hsum
  rw [hre]
  simp

theorem longCodeSmoothedHighDegreeLastCoordBlockC_l2_eq_tailProfile
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x *
            conj
              (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)
      =
    ((Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R =>
          longCodeHighDegreeLastCoordBlockPred (q := q) d i α))
      (fun α =>
        ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) : ℝ) : ℂ) := by
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => longCodeHighDegreeLastCoordBlockPred (q := q) d i α)
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x *
            conj
              (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)
      =
    ∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R)
          (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α *
        conj
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α) := by
          exact longCodeParseval (q := q) (R := R)
            (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h)
            (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h)
    _ =
      ((∑ α : LongCodePoint q R,
        Complex.normSq
          (longCodeFourierCoeff (q := q) (R := R)
            (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α) : ℝ) : ℂ) := by
            calc
              ∑ α : LongCodePoint q R,
                  longCodeFourierCoeff (q := q) (R := R)
                      (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α *
                    conj
                      (longCodeFourierCoeff (q := q) (R := R)
                        (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α)
                =
              ∑ α : LongCodePoint q R,
                  (Complex.normSq
                    (longCodeFourierCoeff (q := q) (R := R)
                      (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α) : ℂ) := by
                  refine Finset.sum_congr rfl ?_
                  intro α _hα
                  rw [Complex.mul_conj]
              _ =
              ((∑ α : LongCodePoint q R,
                  Complex.normSq
                    (longCodeFourierCoeff (q := q) (R := R)
                      (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α) : ℝ) : ℂ) := by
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
                      (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h) α)
                  = Finset.sum s (fun α =>
                    Complex.normSq
                      (((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
                        longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl ?_
              intro α _hα
              by_cases hpred : longCodeHighDegreeLastCoordBlockPred (q := q) d i α
              · simp [longCodeFourierCoeff_smoothedHighDegreeLastCoordBlockC, hpred]
              · simp [longCodeFourierCoeff_smoothedHighDegreeLastCoordBlockC, hpred]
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
              intro α _hα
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

theorem avg_sq_longCodeSmoothedHighDegreeLastCoordBlock_le_tailProfile
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedHighDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      ≤
    longCodeHighDegreeLastCoordTailProfile
      (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
  have hpoint :
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedHighDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq
          (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) := by
    exact Slice.avg_le_avg_of_mono fun x _ => by
      unfold longCodeSmoothedHighDegreeLastCoordBlock
      simpa [pow_two] using
        Complex.re_sq_le_normSq
          (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)
  have hnorm :
      Probability.avg (fun x : LongCodePoint q R =>
        Complex.normSq
          (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x))
        =
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R =>
            longCodeHighDegreeLastCoordBlockPred (q := q) d i α))
        (fun α =>
          ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
    have hnormC :
        (↑(Probability.avg (fun x : LongCodePoint q R =>
          Complex.normSq
            (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x))) : ℂ)
          =
        (((Finset.sum
            (Finset.univ.filter
              (fun α : LongCodePoint q R =>
                longCodeHighDegreeLastCoordBlockPred (q := q) d i α))
            (fun α =>
              ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
                Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))) : ℝ) : ℂ) := by
      have hsumEq :
          ∑ x : LongCodePoint q R,
            (Complex.normSq
              (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x) : ℂ)
            =
          ∑ x : LongCodePoint q R,
            longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x *
              conj
                (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Complex.normSq_eq_conj_mul_self]
        ring_nf
      calc
        (↑(Probability.avg (fun x : LongCodePoint q R =>
          Complex.normSq
            (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x))) : ℂ)
          =
        ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ x : LongCodePoint q R,
            longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x *
              conj
                (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x) := by
                  unfold Probability.avg
                  rw [show (((∑ x : LongCodePoint q R,
                      Complex.normSq
                        (longCodeSmoothedHighDegreeLastCoordBlockC
                          (q := q) (R := R) γ d i h x)) /
                        (Fintype.card (LongCodePoint q R) : ℝ) : ℝ) : ℂ)
                      =
                    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                      ∑ x : LongCodePoint q R,
                        (Complex.normSq
                          (longCodeSmoothedHighDegreeLastCoordBlockC
                            (q := q) (R := R) γ d i h x) : ℂ) by
                    simp [div_eq_mul_inv, mul_comm]]
                  rw [hsumEq]
        _ = (((Finset.sum
            (Finset.univ.filter
              (fun α : LongCodePoint q R =>
                longCodeHighDegreeLastCoordBlockPred (q := q) d i α))
            (fun α =>
              ((1 - γ) ^ 2) ^ longCodeDegree (q := q) α *
                Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))) : ℝ) : ℂ) := by
                exact longCodeSmoothedHighDegreeLastCoordBlockC_l2_eq_tailProfile
                  (q := q) (R := R) γ d i h
    exact Complex.ofReal_injective hnormC
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      (longCodeSmoothedHighDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      Complex.normSq
        (longCodeSmoothedHighDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)) := hpoint
    _ =
    longCodeHighDegreeLastCoordTailProfile
      (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
        rw [hnorm]
        rfl

end

end UniqueGames.ConstantRegime
