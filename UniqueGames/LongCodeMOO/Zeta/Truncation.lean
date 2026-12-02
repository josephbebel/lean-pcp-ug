import UniqueGames.LongCode.Influence

/-!
# Fourier identities for long-code noise and high-degree tails

Fourier-side facts used in the degree-truncation step of the Mossel–O'Donnell–Oleszkiewicz (MOO)
analysis of the long-code test:

* the noise operator `longCodeNoise ρ` multiplies the Fourier coefficient at `α` by `ρ^|α|`;
* the noise stability `⟨h, T_ρ h⟩` equals `∑_α ρ^|α| |ĥ(α)|²`;
* the Fourier mass above degree `d` is at most the variance, and its `ρ²`-weighted version is at
  most `ρ^(2(d+1))` times the variance for `0 ≤ ρ ≤ 1`, hence at most `exp(-2γ(d+1))` times the
  variance when `ρ = 1 - γ`.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The Fourier mass of `h` above degree `d`: `∑_{|α| > d} |ĥ(α)|²`. -/
def longCodeHighDegreeFourierMass
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) : ℝ :=
  Finset.sum
    (Finset.univ.filter (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
    (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

/-- The Fourier mass of `T_ρ h` above degree `d`: `∑_{|α| > d} ρ^(2|α|) |ĥ(α)|²`. -/
def longCodeSmoothedHighDegreeFourierMass
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) : ℝ :=
  Finset.sum
    (Finset.univ.filter (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
    (fun α =>
      ρ ^ (2 * longCodeDegree (q := q) α) *
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

lemma longCodeNoiseC_complexify_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeRealFunc q R) :
    longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify h) =
      longCodeComplexify (longCodeNoise (q := q) (R := R) ρ h) := by
  ext x
  unfold longCodeNoiseC longCodeComplexify longCodeNoise
  simp

lemma longCodeNoiseC_fourierExpansion
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeComplexFunc q R) (x : LongCodePoint q R) :
    longCodeNoiseC (q := q) (R := R) ρ h x =
      ∑ α : LongCodePoint q R,
        longCodeFourierCoeff (q := q) (R := R) h α *
          (((ρ : ℂ) ^ longCodeDegree (q := q) α) * longCodeChar (q := q) α x) := by
  calc
    longCodeNoiseC (q := q) (R := R) ρ h x
      = longCodeNoiseC (q := q) (R := R) ρ
          (fun z => ∑ α : LongCodePoint q R,
            longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α z) x := by
            congr 1
            ext z
            symm
            exact longCodeFourier_inversion (q := q) (R := R) h z
    _ = ∑ y : LongCodePoint q R,
          (longCodeKernel (q := q) (R := R) ρ x y : ℂ) *
            (∑ α : LongCodePoint q R,
              longCodeFourierCoeff (q := q) (R := R) h α * longCodeChar (q := q) α y) := by
            rfl
    _ = ∑ α : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R) h α *
            (∑ y : LongCodePoint q R,
              (longCodeKernel (q := q) (R := R) ρ x y : ℂ) * longCodeChar (q := q) α y) := by
            calc
              ∑ y : LongCodePoint q R,
                (longCodeKernel (q := q) (R := R) ρ x y : ℂ) *
                  (∑ α : LongCodePoint q R,
                    longCodeFourierCoeff (q := q) (R := R) h α *
                      longCodeChar (q := q) α y)
                =
              ∑ y : LongCodePoint q R,
                ∑ α : LongCodePoint q R,
                  (longCodeKernel (q := q) (R := R) ρ x y : ℂ) *
                    (longCodeFourierCoeff (q := q) (R := R) h α *
                      longCodeChar (q := q) α y) := by
                      refine Finset.sum_congr rfl ?_
                      intro y hy
                      rw [Finset.mul_sum]
              _ = ∑ α : LongCodePoint q R,
                    ∑ y : LongCodePoint q R,
                      (longCodeKernel (q := q) (R := R) ρ x y : ℂ) *
                        (longCodeFourierCoeff (q := q) (R := R) h α *
                          longCodeChar (q := q) α y) := by
                    rw [Finset.sum_comm]
              _ = ∑ α : LongCodePoint q R,
                    longCodeFourierCoeff (q := q) (R := R) h α *
                      (∑ y : LongCodePoint q R,
                        (longCodeKernel (q := q) (R := R) ρ x y : ℂ) *
                          longCodeChar (q := q) α y) := by
                    refine Finset.sum_congr rfl ?_
                    intro α hα
                    calc
                      ∑ y : LongCodePoint q R,
                        (longCodeKernel (q := q) (R := R) ρ x y : ℂ) *
                          (longCodeFourierCoeff (q := q) (R := R) h α *
                            longCodeChar (q := q) α y)
                        =
                      ∑ y : LongCodePoint q R,
                        longCodeFourierCoeff (q := q) (R := R) h α *
                          ((longCodeKernel (q := q) (R := R) ρ x y : ℂ) *
                            longCodeChar (q := q) α y) := by
                            refine Finset.sum_congr rfl ?_
                            intro y hy
                            ring
                      _ =
                      longCodeFourierCoeff (q := q) (R := R) h α *
                        ∑ y : LongCodePoint q R,
                          (longCodeKernel (q := q) (R := R) ρ x y : ℂ) *
                            longCodeChar (q := q) α y := by
                              rw [Finset.mul_sum]
    _ = ∑ α : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R) h α *
            (((ρ : ℂ) ^ longCodeDegree (q := q) α) * longCodeChar (q := q) α x) := by
            refine Finset.sum_congr rfl ?_
            intro α hα
            have hchar := longCodeNoiseC_char_eq (q := q) (R := R) ρ α x
            unfold longCodeNoiseC at hchar
            exact congrArg (_ * ·) hchar

/-- The complex long-code noise operator is diagonal in the Fourier basis: the coefficient of
`T_ρ h` at `α` is `ρ^|α| ĥ(α)`. -/
lemma longCodeNoiseC_fourierCoeff_eq
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeComplexFunc q R) (α : LongCodePoint q R) :
    longCodeFourierCoeff (q := q) (R := R) (longCodeNoiseC (q := q) (R := R) ρ h) α =
      ((ρ : ℂ) ^ longCodeDegree (q := q) α) * longCodeFourierCoeff (q := q) (R := R) h α := by
  unfold longCodeFourierCoeff
  rw [show (∑ x : LongCodePoint q R,
      longCodeNoiseC (q := q) (R := R) ρ h x * conj (longCodeChar (q := q) α x)) =
    ∑ x : LongCodePoint q R,
      (∑ β : LongCodePoint q R,
        longCodeFourierCoeff (q := q) (R := R) h β *
          (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x)) *
        conj (longCodeChar (q := q) α x) by
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [longCodeNoiseC_fourierExpansion (q := q) (R := R) ρ h x]]
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          (∑ β : LongCodePoint q R,
            longCodeFourierCoeff (q := q) (R := R) h β *
              (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x)) *
            conj (longCodeChar (q := q) α x)
      =
    ∑ β : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R) h β *
        (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ x : LongCodePoint q R,
            (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x) *
              conj (longCodeChar (q := q) α x)) := by
          calc
            ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                ∑ x : LongCodePoint q R,
                  (∑ β : LongCodePoint q R,
                    longCodeFourierCoeff (q := q) (R := R) h β *
                      (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x)) *
                    conj (longCodeChar (q := q) α x)
              =
            ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
              ∑ β : LongCodePoint q R,
                longCodeFourierCoeff (q := q) (R := R) h β *
                  (∑ x : LongCodePoint q R,
                    (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x) *
                      conj (longCodeChar (q := q) α x)) := by
                    congr 1
                    calc
                      ∑ x : LongCodePoint q R,
                        (∑ β : LongCodePoint q R,
                          longCodeFourierCoeff (q := q) (R := R) h β *
                            (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x)) *
                          conj (longCodeChar (q := q) α x)
                        =
                      ∑ β : LongCodePoint q R,
                        ∑ x : LongCodePoint q R,
                          (longCodeFourierCoeff (q := q) (R := R) h β *
                            (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x)) *
                            conj (longCodeChar (q := q) α x) := by
                              rw [Finset.sum_comm]
                              refine Finset.sum_congr rfl ?_
                              intro x hx
                              rw [Finset.sum_mul]
                      _ =
                      ∑ β : LongCodePoint q R,
                        longCodeFourierCoeff (q := q) (R := R) h β *
                          ∑ x : LongCodePoint q R,
                            (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x) *
                              conj (longCodeChar (q := q) α x) := by
                                refine Finset.sum_congr rfl ?_
                                intro β hβ
                                calc
                                  ∑ x : LongCodePoint q R,
                                    longCodeFourierCoeff (q := q) (R := R) h β *
                                      (((ρ : ℂ) ^ longCodeDegree (q := q) β) *
                                        longCodeChar (q := q) β x) *
                                      conj (longCodeChar (q := q) α x)
                                    =
                                  ∑ x : LongCodePoint q R,
                                    longCodeFourierCoeff (q := q) (R := R) h β *
                                      ((((ρ : ℂ) ^ longCodeDegree (q := q) β) *
                                        longCodeChar (q := q) β x) *
                                        conj (longCodeChar (q := q) α x)) := by
                                          refine Finset.sum_congr rfl ?_
                                          intro x hx
                                          ring
                                  _ =
                                  longCodeFourierCoeff (q := q) (R := R) h β *
                                    ∑ x : LongCodePoint q R,
                                      (((ρ : ℂ) ^ longCodeDegree (q := q) β) *
                                        longCodeChar (q := q) β x) *
                                        conj (longCodeChar (q := q) α x) := by
                                          rw [Finset.mul_sum]
            _ =
            ∑ β : LongCodePoint q R,
              longCodeFourierCoeff (q := q) (R := R) h β *
                (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                  ∑ x : LongCodePoint q R,
                    (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x) *
                      conj (longCodeChar (q := q) α x)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl ?_
                    intro β hβ
                    ring
    _ = ∑ β : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R) h β *
            (((ρ : ℂ) ^ longCodeDegree (q := q) β) * (if β = α then 1 else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro β hβ
          have havg :
              ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                  ∑ x : LongCodePoint q R,
                    longCodeChar (q := q) β x * conj (longCodeChar (q := q) α x)
                =
              if β = α then 1 else 0 := by
                simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
                  avg_longCodeChar_mul_conj_eq_ite (q := q) (R := R) β α
          calc
            longCodeFourierCoeff (q := q) (R := R) h β *
                (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                  ∑ x : LongCodePoint q R,
                    (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x) *
                      conj (longCodeChar (q := q) α x))
              =
            longCodeFourierCoeff (q := q) (R := R) h β *
              (((ρ : ℂ) ^ longCodeDegree (q := q) β) *
                (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                  ∑ x : LongCodePoint q R,
                    longCodeChar (q := q) β x * conj (longCodeChar (q := q) α x))) := by
                    congr 1
                    calc
                      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                          ∑ x : LongCodePoint q R,
                            (((ρ : ℂ) ^ longCodeDegree (q := q) β) * longCodeChar (q := q) β x) *
                              conj (longCodeChar (q := q) α x)
                        =
                      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                        ∑ x : LongCodePoint q R,
                          ((ρ : ℂ) ^ longCodeDegree (q := q) β) *
                            (longCodeChar (q := q) β x * conj (longCodeChar (q := q) α x)) := by
                            refine congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·) ?_
                            refine Finset.sum_congr rfl ?_
                            intro x hx
                            ring
                      _ =
                      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                        (((ρ : ℂ) ^ longCodeDegree (q := q) β) *
                          ∑ x : LongCodePoint q R,
                            longCodeChar (q := q) β x * conj (longCodeChar (q := q) α x)) := by
                            congr 1
                            rw [Finset.mul_sum]
                      _ =
                      ((ρ : ℂ) ^ longCodeDegree (q := q) β) *
                        (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
                          ∑ x : LongCodePoint q R,
                            longCodeChar (q := q) β x * conj (longCodeChar (q := q) α x)) := by
                            ring
            _ = longCodeFourierCoeff (q := q) (R := R) h β *
                  (((ρ : ℂ) ^ longCodeDegree (q := q) β) * (if β = α then 1 else 0)) := by
                    rw [havg]
    _ = ((ρ : ℂ) ^ longCodeDegree (q := q) α) * longCodeFourierCoeff (q := q) (R := R) h α := by
      have hsingle :
          ∑ β : LongCodePoint q R,
            longCodeFourierCoeff (q := q) (R := R) h β *
              (((ρ : ℂ) ^ longCodeDegree (q := q) β) * (if β = α then 1 else 0))
            =
          longCodeFourierCoeff (q := q) (R := R) h α *
            (((ρ : ℂ) ^ longCodeDegree (q := q) α) * (if α = α then 1 else 0)) := by
              refine Finset.sum_eq_single α ?_ ?_
              · intro β hβ hβα
                simp [hβα]
              · intro hα
                simp at hα
      rw [hsingle]
      simp [mul_comm]

theorem longCodeInner_eq_fourierWeightedSum
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeRealFunc q R) :
    ((longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h) : ℂ)) =
      ∑ α : LongCodePoint q R,
        ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
  have hnoiseC :
      longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify h) =
        longCodeComplexify (longCodeNoise (q := q) (R := R) ρ h) :=
    longCodeNoiseC_complexify_eq (q := q) (R := R) ρ h
  have hparseval :=
    longCodeParseval (q := q) (R := R) (longCodeComplexify h)
      (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify h))
  have hleft :
      ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          longCodeComplexify h x *
            conj (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify h) x)
        =
      (longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h) : ℂ) := by
    rw [hnoiseC]
    unfold longCodeInner Probability.avg longCodeComplexify
    simp [div_eq_mul_inv, mul_comm]
  calc
    (longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h) : ℂ)
      = ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ x : LongCodePoint q R,
            longCodeComplexify h x *
              conj
                (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify h) x) := by
            rw [hleft]
    _ = ∑ α : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α *
            conj
              (longCodeFourierCoeff (q := q) (R := R)
                (longCodeNoiseC (q := q) (R := R) ρ (longCodeComplexify h)) α) := hparseval
    _ = ∑ α : LongCodePoint q R,
          longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α *
            conj (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α) := by
            refine Finset.sum_congr rfl ?_
            intro α hα
            rw [longCodeNoiseC_fourierCoeff_eq]
    _ = ∑ α : LongCodePoint q R,
          ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
            refine Finset.sum_congr rfl ?_
            intro α hα
            unfold longCodeFourierCoeffReal
            rw [map_mul]
            simp
            calc
              longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α *
                  (((ρ : ℂ) ^ longCodeDegree (q := q) α) *
                    conj (longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α))
                =
              ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
                (longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α *
                  conj (longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α)) := by
                    ring
              _ =
              ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
                Complex.normSq
                  (longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify h) α) := by
                    rw [Complex.mul_conj]

/-- Fourier formula for long-code noise stability: `⟨h, T_ρ h⟩ = ∑_α ρ^|α| |ĥ(α)|²`. -/
theorem longCodeInner_eq_realFourierWeightedSum
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeRealFunc q R) :
    longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h) =
      ∑ α : LongCodePoint q R,
        ρ ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
  have hcomplex := longCodeInner_eq_fourierWeightedSum (q := q) (R := R) ρ h
  have hEq :
      ((longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h) : ℂ)) =
        ((∑ α : LongCodePoint q R,
          ρ ^ longCodeDegree (q := q) α *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) : ℂ) := by
    calc
      ((longCodeInner (q := q) (R := R) h (longCodeNoise (q := q) (R := R) ρ h) : ℂ))
        = ∑ α : LongCodePoint q R,
            ((ρ : ℂ) ^ longCodeDegree (q := q) α) *
              Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := hcomplex
      _ = ((∑ α : LongCodePoint q R,
            ρ ^ longCodeDegree (q := q) α *
              Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) : ℂ) := by
            refine Finset.sum_congr rfl ?_
            intro α hα
            rw [show ((ρ : ℂ) ^ longCodeDegree (q := q) α) =
                ((ρ ^ longCodeDegree (q := q) α : ℝ) : ℂ) by simp]
  exact_mod_cast hEq

theorem longCodeHighDegreeFourierMass_le_variance
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) :
    longCodeHighDegreeFourierMass (q := q) (R := R) d h ≤ longCodeVariance h := by
  classical
  unfold longCodeHighDegreeFourierMass
  calc
    Finset.sum
      (Finset.univ.filter (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
      ≤
    Finset.sum
      (Finset.univ.filter (fun α : LongCodePoint q R => α ≠ 0))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (by
              intro α hα
              simp at hα ⊢
              intro hzero
              have hdeg0 : longCodeDegree (q := q) α = 0 := by
                simp [hzero, longCodeDegree, longCodeSupport]
              omega)
            (by
              intro α hα hnot
              exact Complex.normSq_nonneg _)
    _ = longCodeVariance h := by
          symm
          exact longCodeVariance_eq_sum_nonzero_fourierMass (q := q) (R := R) h

/-- For `0 ≤ ρ ≤ 1`, the smoothed Fourier mass above degree `d` is at most `ρ^(2(d+1))` times the
variance. -/
theorem longCodeSmoothedHighDegreeFourierMass_le
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) ρ d h
      ≤ ρ ^ (2 * (d + 1)) * longCodeVariance h := by
  classical
  unfold longCodeSmoothedHighDegreeFourierMass
  calc
    Finset.sum
      (Finset.univ.filter (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
      (fun α =>
        ρ ^ (2 * longCodeDegree (q := q) α) *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
      ≤
    Finset.sum
      (Finset.univ.filter (fun α : LongCodePoint q R => d < longCodeDegree (q := q) α))
      (fun α =>
        ρ ^ (2 * (d + 1)) *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          refine Finset.sum_le_sum ?_
          intro α hα
          have hdeg : d + 1 ≤ longCodeDegree (q := q) α := by
            simp at hα
            omega
          have hpows : ρ ^ (2 * longCodeDegree (q := q) α) ≤ ρ ^ (2 * (d + 1)) := by
            exact pow_le_pow_of_le_one hρ0 hρ1 (by omega)
          gcongr
          exact Complex.normSq_nonneg _
    _ = ρ ^ (2 * (d + 1)) *
        longCodeHighDegreeFourierMass (q := q) (R := R) d h := by
          unfold longCodeHighDegreeFourierMass
          rw [← Finset.mul_sum]
    _ ≤ ρ ^ (2 * (d + 1)) * longCodeVariance h := by
          gcongr
          exact longCodeHighDegreeFourierMass_le_variance (q := q) (R := R) d h

lemma one_sub_pow_le_exp_neg_mul
    {γ : ℝ} (hγ1 : γ ≤ 1) (m : ℕ) :
    (1 - γ) ^ m ≤ Real.exp (-γ * m) := by
  have hstep : 1 - γ ≤ Real.exp (-γ) := by
    simpa using Real.one_sub_le_exp_neg γ
  have hbase0 : 0 ≤ 1 - γ := by linarith
  calc
    (1 - γ) ^ m ≤ (Real.exp (-γ)) ^ m := by
      exact pow_le_pow_left₀ hbase0 hstep m
    _ = Real.exp (-γ * m) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- For `0 ≤ γ ≤ 1`, the Fourier mass of `T_{1-γ} h` above degree `d` is at most
`exp(-2γ(d+1))` times the variance of `h`. -/
theorem longCodeSmoothedHighDegreeFourierMass_le_exp
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) (1 - γ) d h
      ≤ Real.exp (-2 * γ * (d + 1)) * longCodeVariance h := by
  have hρ0 : 0 ≤ 1 - γ := by linarith
  have hρ1 : 1 - γ ≤ 1 := by linarith
  have hvar_nonneg : 0 ≤ longCodeVariance h := by
    rw [longCodeVariance_eq_sum_nonzero_fourierMass (q := q) (R := R) h]
    refine Finset.sum_nonneg ?_
    intro α hα
    exact Complex.normSq_nonneg _
  have hpow :
      (1 - γ) ^ (2 * (d + 1)) ≤ Real.exp (-2 * γ * (d + 1)) := by
    have hpow' := one_sub_pow_le_exp_neg_mul hγ1 (2 * (d + 1))
    simpa [mul_assoc, mul_comm, mul_left_comm] using hpow'
  calc
    longCodeSmoothedHighDegreeFourierMass (q := q) (R := R) (1 - γ) d h
      ≤ (1 - γ) ^ (2 * (d + 1)) * longCodeVariance h := by
          exact longCodeSmoothedHighDegreeFourierMass_le
            (q := q) (R := R) (ρ := 1 - γ) d h hρ0 hρ1
    _ ≤ Real.exp (-2 * γ * (d + 1)) * longCodeVariance h := by
          exact mul_le_mul_of_nonneg_right hpow hvar_nonneg

end

end
end UniqueGames
