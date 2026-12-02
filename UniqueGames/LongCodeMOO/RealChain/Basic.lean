import UniqueGames.LongCodeMOO.RealChain.Model
import UniqueGames.LongCodeMOO.Zeta.Truncation
import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic
import UniqueGames.LongCodeMOO.MixedPrefix.Chain

/-!
# Replacement chain on the real orthonormal ensemble

This file defines the hybrid chain that replaces the discrete coordinates of the smoothed
low-degree part of `h : [q]^R → ℝ` by Gaussians one at a time. Each Gaussian coordinate is written
in the real orthonormal basis of `UniqueGames.LongCodeMOO.RealChain.Ensemble.Basic`, rather than by
one Gaussian per nonzero label. At step `k` the chain polynomial uses

* real-basis Gaussian factors `longCodePaperRealGaussianFactor` on coordinates `< k`;
* discrete character factors `longCodePaperDiscreteFactor` on coordinates `≥ k`.

## Main results

* `longCodePaperRealChainPoly_zero_eq_smoothed`, `longCodePaperRealChainTestAverage_zero`: at
  `k = 0` the chain is the smoothed low-degree part `longCodeSmoothedLowDegreePart γ d h`;
* `longCodePaperRealChainPoly_eq_base_add_discreteBlock` and
  `longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock`: the states at `k` and `k + 1` are
  a common base plus the active discrete, respectively Gaussian, block at coordinate `k`;
* `longCodePaperRealChainTestAverage_succ_sub`: the resulting formula for the one-step increment
  of the test average.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

/-- The complex base of the chain at coordinate `k`: the sum over characters `β` of degree `≤ d`
with `β k = 0` of `(1 - γ)^|β| ĥ(β)`, times Gaussian factors on coordinates `< k` and discrete
factors on coordinates `> k`. -/
def longCodePaperRealChainBaseC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    (Finset.univ.filter
      (fun β : LongCodePoint q R => β k = 0 ∧ longCodeDegree (q := q) β ≤ d))
    (fun β =>
      (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β) *
        Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
          (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y) *
        Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))

/-- The real part of `longCodePaperRealChainBaseC`: the part of the chain state at coordinate `k`
that does not depend on coordinate `k`. -/
def longCodePaperRealChainBase
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Complex.re (longCodePaperRealChainBaseC (q := q) (R := R) γ d k h x y)

/-- The complex chain polynomial at step `k`: the sum over characters `β` of degree `≤ d` of
`(1 - γ)^|β| ĥ(β)`, times real-basis Gaussian factors on coordinates `j < k` and discrete
character factors on coordinates `j ≥ k`. -/
def longCodePaperRealChainPolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
    (fun β =>
      (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β) *
        Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
          (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y) *
        Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
          (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))

/-- The chain polynomial at step `k`, the real part of `longCodePaperRealChainPolyC`. -/
def longCodePaperRealChainPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Complex.re (longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y)

/-- The test average at step `k` of the chain: `E_x E_y Ψ(P_k(x, y))`, with `x` uniform on
`[q]^R`, `y` standard Gaussian, and `P_k = longCodePaperRealChainPoly γ d h k`. -/
def longCodePaperRealChainTestAverage
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (k : ℕ) : ℝ :=
  Probability.avg fun x : LongCodePoint q R =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => Ψ (longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y))

lemma prod_univ_longCodePaperDiscreteFactor_eq_longCodeChar
    {q R : ℕ} [NeZero q]
    (β x : LongCodePoint q R) :
    ∏ j : Fin R, longCodePaperDiscreteFactor (q := q) (R := R) β j x =
      longCodeChar (q := q) β x := by
  rw [longCodeChar_eq_stdAddChar_sum]
  simp [longCodePaperDiscreteFactor, stdAddChar_sum_eq_prod]

lemma filter_ge_erase_eq_filter_gt
    {R : ℕ} (k : Fin R) :
    (Finset.univ.filter (fun j : Fin R => k.1 ≤ j.1)) \ {k} =
      Finset.univ.filter (fun j : Fin R => k.1 < j.1) := by
  ext j
  simp [Nat.lt_iff_le_and_ne, Fin.ext_iff, ne_comm]

lemma filter_lt_succ_diff_eq_filter_lt
    {R : ℕ} (k : Fin R) :
    (Finset.univ.filter (fun j : Fin R => j.1 < k.1 + 1)) \ {k} =
      Finset.univ.filter (fun j : Fin R => j.1 < k.1) := by
  ext j
  simp [Nat.lt_iff_le_and_ne, Fin.ext_iff, ne_comm]

/-- At step `k`, the chain polynomial is the base at `k` plus the discrete block at `k`. -/
theorem longCodePaperRealChainPolyC_eq_base_add_discreteBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : Fin R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.re (longCodePaperRealChainPolyC (q := q) (R := R) γ d h k.1 x y) =
      longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
        longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h x y := by
  classical
  unfold longCodePaperRealChainPolyC
    longCodePaperRealChainBase longCodePaperRealChainBaseC
    longCodePaperRealChainDiscreteBlock
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
    (p := fun β : LongCodePoint q R => β k = 0)]
  rw [Complex.add_re]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · refine congrArg Complex.re ?_
    refine Finset.sum_congr ?_ ?_
    · ext β
      simp [and_comm]
    · intro β hβ
      have hk0 : β k = 0 := (Finset.mem_filter.mp hβ).2.1
      have hk_mem : k ∈ Finset.univ.filter (fun j : Fin R => k.1 ≤ j.1) := by
        simp
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hk_mem]
      rw [filter_ge_erase_eq_filter_gt k]
      have hfactor :
          longCodePaperDiscreteFactor (q := q) (R := R) β k x = 1 := by
        simp [longCodePaperDiscreteFactor, hk0]
      rw [hfactor]
      ring
  · refine congrArg Complex.re ?_
    refine Eq.symm <| Finset.sum_congr ?_ ?_
    · ext β
      simp [and_comm, ne_eq]
    · intro β hβ
      have hk0 : β k ≠ 0 := (Finset.mem_filter.mp hβ).2
      have hk_mem : k ∈ Finset.univ.filter (fun j : Fin R => k.1 ≤ j.1) := by
        simp
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hk_mem]
      rw [filter_ge_erase_eq_filter_gt k]
      unfold longCodePaperRealChainRestCoeffC
      ring_nf

/-- At step `k + 1`, the chain polynomial is the base at `k` plus the Gaussian block at `k`. -/
theorem longCodePaperRealChainPolyC_succ_eq_base_add_gaussianBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : Fin R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.re (longCodePaperRealChainPolyC (q := q) (R := R) γ d h (k.1 + 1) x y) =
      longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
        longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y := by
  classical
  unfold longCodePaperRealChainPolyC
    longCodePaperRealChainBase longCodePaperRealChainBaseC
    longCodePaperRealChainGaussianBlock
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
    (p := fun β : LongCodePoint q R => β k = 0)]
  rw [Complex.add_re]
  have hfilter_ge :
      Finset.univ.filter (fun j : Fin R => k.1 + 1 ≤ j.1) =
        Finset.univ.filter (fun j : Fin R => k.1 < j.1) := by
    ext j
    simp
  apply congrArg₂ (fun a b : ℝ => a + b)
  · refine congrArg Complex.re ?_
    refine Finset.sum_congr ?_ ?_
    · ext β
      simp [and_comm]
    · intro β hβ
      have hk0 : β k = 0 := (Finset.mem_filter.mp hβ).2.1
      have hk_mem : k ∈ Finset.univ.filter (fun j : Fin R => j.1 < k.1 + 1) := by
        simp
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hk_mem]
      rw [filter_lt_succ_diff_eq_filter_lt k]
      rw [hfilter_ge]
      have hfactor :
          longCodePaperRealGaussianFactor (q := q) (R := R) β k y = 1 := by
        simp [longCodePaperRealGaussianFactor, hk0]
      rw [hfactor]
      ring_nf
  · refine congrArg Complex.re ?_
    refine Eq.symm <| Finset.sum_congr ?_ ?_
    · ext β
      simp [and_comm, ne_eq]
    · intro β hβ
      have hk0 : β k ≠ 0 := (Finset.mem_filter.mp hβ).2
      have hk_mem : k ∈ Finset.univ.filter (fun j : Fin R => j.1 < k.1 + 1) := by
        simp
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hk_mem]
      rw [filter_lt_succ_diff_eq_filter_lt k]
      rw [hfilter_ge]
      unfold longCodePaperRealChainRestCoeffC
      ring_nf

theorem longCodePaperRealChainPoly_eq_base_add_discreteBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : Fin R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPoly (q := q) (R := R) γ d h k.1 x y =
      longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
        longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h x y := by
  unfold longCodePaperRealChainPoly
  simpa using
    longCodePaperRealChainPolyC_eq_base_add_discreteBlock
      (q := q) (R := R) γ d h k x y

theorem longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : Fin R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPoly (q := q) (R := R) γ d h (k.1 + 1) x y =
      longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
        longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d k h x y := by
  unfold longCodePaperRealChainPoly
  simpa using
    longCodePaperRealChainPolyC_succ_eq_base_add_gaussianBlock
      (q := q) (R := R) γ d h k x y

/-- At step `0` the chain polynomial does not depend on `y` and equals the smoothed low-degree
part `T_{1-γ} h^{≤d}`. -/
theorem longCodePaperRealChainPoly_zero_eq_smoothed
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPoly (q := q) (R := R) γ d h 0 x y =
      longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x := by
  unfold longCodePaperRealChainPoly longCodePaperRealChainPolyC
  have hprod :
      Finset.sum
        (Finset.univ.filter
          (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
        (fun β =>
          (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < 0))
              (fun j => longCodePaperRealGaussianFactor (q := q) (R := R) β j y) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => 0 ≤ j.1))
              (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))
        =
      Finset.sum
        (Finset.univ.filter
          (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
        (fun β =>
          (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β) *
            longCodeChar (q := q) β x) := by
    refine Finset.sum_congr rfl ?_
    intro β hβ
    simp [prod_univ_longCodePaperDiscreteFactor_eq_longCodeChar, mul_comm]
  rw [hprod]
  have hsplit :
      Finset.sum
        (Finset.univ.filter (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
        (fun α =>
          (((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
              longCodeFourierCoeffReal (q := q) (R := R) h α) *
            longCodeChar (q := q) α x)
        =
      longCodeNoiseC (q := q) (R := R) (1 - γ)
        (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)) x := by
    rw [longCodeNoiseC_fourierExpansion]
    have hcoeff :
        (∑ α : LongCodePoint q R,
            longCodeFourierCoeff (q := q) (R := R)
                (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)) α *
              (((1 - γ : ℂ) ^ longCodeDegree (q := q) α) * longCodeChar (q := q) α x))
          =
        Finset.sum
          (Finset.univ.filter (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
          (fun α =>
            (((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
                longCodeFourierCoeffReal (q := q) (R := R) h α) *
              longCodeChar (q := q) α x) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro α hα
        by_cases hdeg : longCodeDegree (q := q) α ≤ d
        · simp [longCodeFourierCoeff_lowDegreePartC, longCodeFourierCoeffReal, hdeg,
            mul_assoc]
          ring
        · simp [longCodeFourierCoeff_lowDegreePartC, hdeg]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcoeff.symm
  simpa [longCodeSmoothedLowDegreePart] using congrArg Complex.re hsplit

@[simp] theorem longCodePaperRealChainTestAverage_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) :
    longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ 0 =
      Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) := by
  unfold longCodePaperRealChainTestAverage
  refine avg_congr ?_
  intro x
  have hconst :
      (fun y => Ψ (longCodePaperRealChainPoly (q := q) (R := R) γ d h 0 x y))
        =
      fun _ : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x) := by
    funext y
    simp [longCodePaperRealChainPoly_zero_eq_smoothed]
  rw [hconst]
  simp

/-- The one-step increment of the chain test average: the difference between steps `k + 1` and
`k` is the difference of the test averages of base plus Gaussian block and base plus discrete
block at coordinate `k`. -/
theorem longCodePaperRealChainTestAverage_succ_sub
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    {k : ℕ} (hk : k < R) :
    longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ (k + 1) -
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ k
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d ⟨k, hk⟩ h x y +
            longCodePaperRealChainGaussianBlock (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) -
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d ⟨k, hk⟩ h x y +
              longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) := by
  unfold longCodePaperRealChainTestAverage
  have hsucc :
      Probability.avg
        (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y => Ψ (longCodePaperRealChainPoly (q := q) (R := R) γ d h (k + 1) x y)))
        =
      Probability.avg
        (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d ⟨k, hk⟩ h x y +
                longCodePaperRealChainGaussianBlock
                  (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) := by
    refine avg_congr ?_
    intro x
    refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
    funext y
    exact congrArg Ψ
      (longCodePaperRealChainPoly_succ_eq_base_add_gaussianBlock
        (q := q) (R := R) γ d h ⟨k, hk⟩ x y)
  have hcur :
      Probability.avg
        (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y => Ψ (longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y)))
        =
      Probability.avg
        (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d ⟨k, hk⟩ h x y +
                longCodePaperRealChainDiscreteBlock
                  (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) := by
    refine avg_congr ?_
    intro x
    refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
    funext y
    exact congrArg Ψ
      (longCodePaperRealChainPoly_eq_base_add_discreteBlock
        (q := q) (R := R) γ d h ⟨k, hk⟩ x y)
  rw [hsucc, hcur]

end

end
end UniqueGames
