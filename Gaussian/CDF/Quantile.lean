import Gaussian.CDF.Surjective
import Gaussian.CDF.Monotone
import Gaussian.CDF.Neg
import Gaussian.CDF.Zero

/-!
# The standard normal quantile function

Defines `stdNormalQuantile`, the inverse `Φ⁻¹` of the standard normal CDF on `(0, 1)`, and proves
that it inverts `Φ`, is monotone on `(0, 1)`, satisfies `Φ⁻¹(1 - p) = -Φ⁻¹(p)` and
`Φ⁻¹(1/2) = 0`.
-/

namespace Gaussian
/-- The standard normal quantile function Φ⁻¹(p).
For p ∈ (0, 1) it is the unique x with Φ(x) = p (unique by strict monotonicity of Φ);
outside (0, 1) it is 0. -/
noncomputable def stdNormalQuantile (p : ℝ) : ℝ :=
  if h : 0 < p ∧ p < 1 then
    Classical.choose (stdNormalCDF_surjective_unitInterval p h.1 h.2)
  else
    0  -- Arbitrary value outside (0, 1)

/-- The quantile function is a right inverse of the CDF on (0,1). -/
lemma stdNormalQuantile_spec (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalCDF (stdNormalQuantile p) = p := by
  simp only [stdNormalQuantile, hp0, hp1, and_self, dite_true]
  exact Classical.choose_spec (stdNormalCDF_surjective_unitInterval p hp0 hp1)

/-- The quantile function is a left inverse of the CDF: Φ⁻¹(Φ(x)) = x for every x.
This holds because Φ maps ℝ bijectively onto (0,1) and Φ⁻¹ inverts it there. -/
lemma stdNormalCDF_quantile (x : ℝ) : stdNormalQuantile (stdNormalCDF x) = x := by
  have hp0 := stdNormalCDF_pos x
  have hp1 := stdNormalCDF_lt_one x
  have h_spec := stdNormalQuantile_spec (stdNormalCDF x) hp0 hp1
  exact stdNormalCDF_injective h_spec

/-- The quantile function is monotone on (0,1) (from strict monotonicity of the CDF).
Outside (0,1) the quantile is 0, so it is not monotone on all of ℝ. -/
lemma stdNormalQuantile_monotone_on (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hpq : p ≤ q) :
    stdNormalQuantile p ≤ stdNormalQuantile q := by
  -- Both in (0, 1): use that CDF is strictly monotone
  have hp_eq := stdNormalQuantile_spec p hp0 hp1
  have hq_eq := stdNormalQuantile_spec q hq0 hq1
  -- If stdNormalQuantile p > stdNormalQuantile q, then by strict mono of CDF,
  -- CDF(stdNormalQuantile p) > CDF(stdNormalQuantile q), i.e., p > q, contradiction
  by_contra h_neg
  push Not at h_neg
  have := stdNormalCDF_strictMono h_neg
  rw [hp_eq, hq_eq] at this
  linarith

/-- Symmetry of the standard normal quantile: `Φ⁻¹(1 - p) = -Φ⁻¹(p)` for `p ∈ (0, 1)`.

If `Φ(q) = p` then `Φ(-q) = 1 - Φ(q) = 1 - p`, and `Φ` is injective. -/
lemma stdNormalQuantile_one_sub (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormalQuantile (1 - p) = -stdNormalQuantile p := by
  -- Let q = stdNormalQuantile p, so Φ(q) = p
  set q := stdNormalQuantile p with hq_def
  have hq_spec : stdNormalCDF q = p := stdNormalQuantile_spec p hp0 hp1
  -- `Φ(-q) = 1 - Φ(q) = 1 - p`
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_lt1 : 1 - p < 1 := by linarith
  have h_neg_q : stdNormalCDF (-q) = 1 - p := by
    rw [stdNormalCDF_neg, hq_spec]
  have h_spec : stdNormalCDF (stdNormalQuantile (1 - p)) = 1 - p :=
    stdNormalQuantile_spec (1 - p) h1p_pos h1p_lt1
  exact stdNormalCDF_injective (h_spec.trans h_neg_q.symm)

/-- `Φ⁻¹(1/2) = 0`, since `Φ(0) = 1/2`. -/
lemma stdNormalQuantile_half : stdNormalQuantile (1/2) = 0 := by
  have h_spec : stdNormalCDF (stdNormalQuantile (1/2)) = 1/2 :=
    stdNormalQuantile_spec (1/2) (by norm_num) (by norm_num)
  have h_zero : stdNormalCDF 0 = 1/2 := stdNormalCDF_zero
  exact stdNormalCDF_injective (h_spec.trans h_zero.symm)

/-- `Φ(Φ⁻¹(p)) = p` for `p ∈ (0, 1)`; `stdNormalQuantile_spec` with the hypotheses paired. -/
lemma stdNormalCDF_quantile_eq (p : ℝ) (hp : 0 < p ∧ p < 1) :
    stdNormalCDF (stdNormalQuantile p) = p :=
  stdNormalQuantile_spec p hp.1 hp.2
end Gaussian
