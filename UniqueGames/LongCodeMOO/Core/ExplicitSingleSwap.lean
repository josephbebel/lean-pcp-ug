import UniqueGames.LongCodeMOO.Coordinates.FinalSingleSwapTarget
import UniqueGames.LongCodeMOO.Gaussian.Witness

/-!
# Single-swap bound at the canonical Gaussian witness

This file states the single-swap bound with the Gaussian endpoint fixed to the canonical witness,
the Gaussian polynomial built from the low-degree Fourier coefficients of `h`
(`longCodeCanonicalGaussianPoly`), and derives from it `MooUniformQarySingleSwapBlockBound`,
`MooUniformQaryPrimitiveAtExplicitWitness` and `MooUniformQaryThirdDerivInvariancePrimitive`.
These consequences concern the test-function error only; they do not give the comparison of the
Gaussian noise stability with the `(1 - γ)`-weighted low-degree mass.
-/

namespace UniqueGames
section

noncomputable section

open scoped BigOperators

/-- The single-swap bound at the canonical witness: under the hypotheses of the invariance theorem,
for every `Ψ` with `|Ψ'''| ≤ M` there are sequences `G, B` with
`G 0 = E[Ψ(smoothed low-degree part of h)]`, `G R = E[Ψ(longCodeCanonicalGaussianPoly d h)]`,
`|G (k+1) - G k| ≤ (M / 3) B k` and `B k ≤ (8 √q)^d · Inf_k^{≤d}(h)^{3/2}` for `k < R`. -/
def MooUniformQarySingleSwapAtExplicitWitness
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
        MooUniformThirdDerivBound Ψ M →
        ∃ G B : ℕ → ℝ,
          G 0 =
            Probability.avg (fun x : LongCodePoint q R =>
              Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) ∧
          G R =
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z)) ∧
          (∀ k : ℕ, k < R →
            |G (k + 1) - G k| ≤ M * ((1 : ℝ) / 3) * B k) ∧
          (∀ k : ℕ, k < R →
            B k ≤ (8 * Real.sqrt q) ^ d *
              ((if hk : k < R then
                  longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩
                else 0) ^ (3 / 2 : ℝ)))

theorem mooUniformQarySingleSwapBlockBound_of_explicitWitness
    {q : ℕ} [NeZero q]
    (hexpl : MooUniformQarySingleSwapAtExplicitWitness q) :
    MooUniformQarySingleSwapBlockBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  refine ⟨longCodeCanonicalGaussianWitness (q := q) (R := R) d h, ?_⟩
  intro Ψ M hC3
  rcases hexpl γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 with
    ⟨G, B, hG0, hGR, hstep, hblock⟩
  refine ⟨G, B, hG0, ?_, hstep, ?_⟩
  simpa [longCodeCanonicalGaussianWitness, longCodeCanonicalGaussianPoly] using hGR
  intro k hk
  simpa [hk] using hblock k hk

/-- The single-swap bound at the canonical witness implies the invariance bound at that witness:
summing the steps and using `∑_i Inf_i^{3/2} ≤ d √τ` bounds the error by
`mooUniformQaryPaperTestError q d τ M`. -/
theorem mooUniformQaryPrimitiveAtExplicitWitness_of_singleSwapAtExplicitWitness
    {q : ℕ} [NeZero q]
    (hexpl : MooUniformQarySingleSwapAtExplicitWitness q) :
    MooUniformQaryPrimitiveAtExplicitWitness q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  rcases hexpl γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 with
    ⟨G, B, hG0, hGR, hstep, hblock⟩
  have hsum :
      ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)
        ≤ τ ^ (1 / 2 : ℝ) * d := by
    exact sum_longCodeLowDegreeInfluence_rpow_threeHalves_le_d_mul_tauHalf
      (q := q) (R := R) d h τ (le_of_lt hτ0) hh0 hh1 hinf
  have hM0 : 0 ≤ M := mooUniformThirdDerivBound_nonneg hC3
  have hfac : 0 ≤ M * ((1 : ℝ) / 3) := by
    nlinarith
  have hstep' :
      ∀ i : Fin R, |G (i.1 + 1) - G i.1| ≤ M * ((1 : ℝ) / 3) * B i.1 := by
    intro i
    exact hstep i.1 i.2
  have hsum_eq :
      Finset.sum (Finset.range R) (fun k => |G (k + 1) - G k|) =
        ∑ i : Fin R, |G (i.1 + 1) - G i.1| := by
    simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ => |G (k + 1) - G k|) R).symm
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianWitness (q := q) (R := R) d h).n
          (fun z => Ψ ((longCodeCanonicalGaussianWitness (q := q) (R := R) d h).s z))|
      = |G R - G 0| := by
          rw [hG0, hGR]
          simp [longCodeCanonicalGaussianWitness, longCodeCanonicalGaussianPoly, abs_sub_comm]
    _ ≤ Finset.sum (Finset.range R) (fun k => |G (k + 1) - G k|) := abs_sub_le_sum_range_succ G R
    _ = ∑ i : Fin R, |G (i.1 + 1) - G i.1| := hsum_eq
    _ ≤ ∑ i : Fin R, M * ((1 : ℝ) / 3) * B i.1 := by
          refine Finset.sum_le_sum ?_
          intro i hi
          exact hstep' i
    _ ≤ ∑ i : Fin R,
          M * ((1 : ℝ) / 3) *
            ((8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hi' :
              B i.1 ≤ (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
            simpa [i.2] using hblock i.1 i.2
          exact mul_le_mul_of_nonneg_left hi' hfac
    _ = M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d *
        ∑ i : Fin R, (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
          rw [← Finset.mul_sum]
          rw [← Finset.mul_sum]
          ring
    _ ≤ M * ((1 : ℝ) / 3) * (8 * Real.sqrt q) ^ d * (τ ^ (1 / 2 : ℝ) * d) := by
          gcongr
    _ = mooUniformQaryPaperTestError q d τ M := by
          unfold mooUniformQaryPaperTestError mooUniformQaryPaperScalarError
          ring

/-- The single-swap bound at the canonical witness implies
`MooUniformQaryThirdDerivInvariancePrimitive`. -/
theorem mooUniformQaryThirdDerivInvariancePrimitive_of_singleSwapAtExplicitWitness
    {q : ℕ} [NeZero q]
    (hexpl : MooUniformQarySingleSwapAtExplicitWitness q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  exact mooUniformQaryThirdDerivInvariancePrimitive_of_singleSwapBlockBound
    (q := q) (mooUniformQarySingleSwapBlockBound_of_explicitWitness (q := q) hexpl)

end

end
end UniqueGames
