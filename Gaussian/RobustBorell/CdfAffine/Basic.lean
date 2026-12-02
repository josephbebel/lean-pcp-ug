import Gaussian.RobustBorell.CdfAffine.Defs
import Gaussian.Measure.Range01.Distance

/-!
# Basic facts about `cdfAffine`

Elementary facts about the affine-CDF model `cdfAffine a b = Φ(⟪a, ·⟫ - b)`: it is measurable
and `[0,1]`-valued, `cdfAffine 0 0` is the constant `Φ(0)`, and its Gaussian `L¹` distance to
any measurable `[0,1]`-valued function is at most `1`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

lemma measurable_cdfAffine
    (a : Fin n → ℝ) (b : ℝ) :
    Measurable (cdfAffine (n := n) a b) := by
  have hterm : ∀ i : Fin n, Measurable fun x : Fin n → ℝ => a i * x i :=
    fun i => measurable_const.mul (measurable_pi_apply i)
  have hsum : Measurable fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i - b := by
    have hsum' : Measurable fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i := by
      refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?_ ?_
      · simp
      · intro i s his hmeas
        simp [Finset.sum_insert his]
        change Measurable ((fun x : Fin n → ℝ => a i * x i) +
          fun x => ∑ j ∈ s, a j * x j)
        exact (hterm i).add hmeas
    change Measurable ((fun x : Fin n → ℝ => ∑ i : Fin n, a i * x i) +
      fun _ => -b)
    exact hsum'.add measurable_const
  have hCDF : Measurable stdNormalCDF := stdNormalCDF_continuous.measurable
  change Measurable (stdNormalCDF ∘ fun x : Fin n → ℝ => ∑ i, a i * x i - b)
  exact hCDF.comp hsum

lemma range01_cdfAffine
    (a : Fin n → ℝ) (b : ℝ) :
    ∀ x, 0 ≤ cdfAffine (n := n) a b x ∧ cdfAffine (n := n) a b x ≤ 1 := by
  intro x
  exact ⟨stdNormalCDF_nonneg _, stdNormalCDF_le_one _⟩

lemma cdfAffine_zero_zero_eq_const :
    cdfAffine (n := n) (0 : Fin n → ℝ) (0 : ℝ) = fun _ => stdNormalCDF 0 := by
  funext x
  simp [cdfAffine]

lemma gaussianL1Distance'_le_one_of_range01_cdfAffine
    (f : (Fin n → ℝ) → ℝ)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_meas : Measurable f)
    (a : Fin n → ℝ) (b : ℝ) :
    gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤ 1 := by
  exact gaussianL1Distance'_le_one_of_range01 (n := n)
    (g := f) (h := cdfAffine (n := n) a b)
    hf01 (range01_cdfAffine (n := n) a b) hf_meas (measurable_cdfAffine (n := n) a b)

lemma gaussianL1Distance'_le_one_of_range01_cdfAffine_zero_zero
    (f : (Fin n → ℝ) → ℝ)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_meas : Measurable f) :
    gaussianL1Distance' n f (cdfAffine (n := n) 0 0) ≤ 1 := by
  exact gaussianL1Distance'_le_one_of_range01_cdfAffine
    (n := n) (f := f) hf01 hf_meas (0 : Fin n → ℝ) (0 : ℝ)

end

end Gaussian.RobustBorell
