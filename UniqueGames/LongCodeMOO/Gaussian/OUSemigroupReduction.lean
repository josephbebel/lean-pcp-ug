import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.OUBridge
import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.L2Reduction
import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.NoiseOpReduction
import Gaussian.Hypercontractivity.SqrtTwo

/-!
# Hypercontractivity of finite Hermite sums from the OU estimate

This file reduces the bounded-degree finite-Hermite hypercontractive bound to the Gaussian
Ornstein–Uhlenbeck estimate at correlation `1/√2` (`MooGaussianOUHypercontractiveSqrtTwo`), by
the standard semigroup argument: a Hermite polynomial `f` of degree at most `D` equals
`U_{1/√2}` applied to the polynomial whose `α`-coefficient is multiplied by `(√2)^{|α|}`, so the
`L² → L³` bound for `U_{1/√2}` gives `E|f|³ ≤ (2√2)^D (E f²)^{3/2}`.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The Ornstein–Uhlenbeck semigroup at time `t ≥ 0` multiplies the coefficient of each Hermite
term `H_α` of a finite Hermite sum by `e^{-t |α|}`. -/
lemma ornsteinUhlenbeck'_mooFiniteHermiteSum
    {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ℝ) (ht : 0 ≤ t)
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) (x : Fin n → ℝ) :
    ornsteinUhlenbeck' n t (mooFiniteHermiteSum (n := n) s α c) x =
      mooFiniteHermiteSum (n := n) s α
        (fun i => (Real.exp (-t)) ^ multiDegree (n := n) (α i) * c i) x := by
  have hρ : 0 ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 1 := by
    constructor
    · positivity
    · exact (Real.exp_le_one_iff).2 (by linarith)
  unfold ornsteinUhlenbeck'
  change gaussianNoiseOp n (Real.exp (-t)) (mooFiniteHermiteSum (n := n) s α c) x =
    mooFiniteHermiteSum (n := n) s α
      (fun i => Real.exp (-t) ^ multiDegree (n := n) (α i) * c i) x
  rw [← noiseOp_eq_gaussianNoiseOp (n := n) (ρ := Real.exp (-t))
    (f := mooFiniteHermiteSum (n := n) s α c)]
  simpa using
    noiseOp_mooFiniteHermiteSum (n := n) (ι := ι) (ρ := Real.exp (-t)) hρ s α c x

/-- At time `log √2`, the Ornstein–Uhlenbeck semigroup maps the sum with coefficients
`(√2)^{|α|} c_α` back to the sum with coefficients `c_α`. -/
lemma ornsteinUhlenbeck'_mooFiniteHermiteSum_log_sqrtTwo_lift
    {n : ℕ} {ι : Type*} [Fintype ι]
    (s : Finset ι) (α : ι → Fin n → ℕ) (c : ι → ℝ) (x : Fin n → ℝ) :
    ornsteinUhlenbeck' n (Real.log (Real.sqrt 2))
      (mooFiniteHermiteSum (n := n) s α
        (fun i => (Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i) * c i)) x
      =
    mooFiniteHermiteSum (n := n) s α c x := by
  rw [ornsteinUhlenbeck'_mooFiniteHermiteSum (n := n) (ι := ι)
    (t := Real.log (Real.sqrt 2)) log_sqrt_two_nonneg s α
    (fun i => (Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i) * c i) x]
  have hrewrite :
      (fun i =>
        (Real.exp (-Real.log (Real.sqrt 2))) ^ multiDegree (n := n) (α i) *
          ((Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i) * c i))
        =
      (fun i => ((1 / Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i)) *
        ((Real.sqrt 2 : ℝ) ^ multiDegree (n := n) (α i) * c i)) := by
    funext i
    rw [exp_neg_log_sqrt_two]
  rw [hrewrite, mooFiniteHermiteSum_rescale_sqrtTwo_cancel (n := n) s α c]

/-- The OU estimate at `1/√2` implies the finite-Hermite last-coordinate bound
`E|P|³ ≤ (2√2)^d (E P²)^{3/2}`
(`MooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive`). -/
theorem mooGaussianFiniteHermiteL2Hypercontractive_of_OU
    {q : ℕ} [NeZero q]
    (hOU : MooGaussianOUHypercontractiveSqrtTwo) :
    MooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive q := by
  exact
    mooUniformQaryGaussianLastCoordFiniteHermiteL2Hypercontractive_of_noiseSqrtTwo
      (q := q)
      (mooUniformQaryGaussianLastCoordFiniteHermiteNoiseHypercontractiveSqrtTwo_of_noiseOp
        (q := q) (mooGaussianNoiseOpHypercontractiveSqrtTwo_of_OU hOU))

theorem mooUniformQaryGaussianLastCoordFiniteHermiteStandardHypercontractive_of_OU
    {q : ℕ} [NeZero q]
    (hOU : MooGaussianOUHypercontractiveSqrtTwo) :
    MooUniformQaryGaussianLastCoordFiniteHermiteStandardHypercontractive q := by
  exact
    mooUniformQaryGaussianLastCoordFiniteHermiteStandardHypercontractive_of_L2
      (q := q) (mooGaussianFiniteHermiteL2Hypercontractive_of_OU (q := q) hOU)

/-- The OU estimate at `1/√2` implies
`MooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive`. -/
theorem mooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive_of_OU
    {q : ℕ} [NeZero q]
    (hOU : MooGaussianOUHypercontractiveSqrtTwo) :
    MooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive q := by
  exact
    mooUniformQaryGaussianLastCoordFiniteHermiteHypercontractive_of_L2
      (q := q) (mooGaussianFiniteHermiteL2Hypercontractive_of_OU (q := q) hOU)

end

end
end UniqueGames
