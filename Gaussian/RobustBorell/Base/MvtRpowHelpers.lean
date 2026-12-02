import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mean value theorem and `rpow` monotonicity lemmas

Two forms of the mean value theorem on `[a, b]`: some interior point has `f'` equal to the slope,
and, if `f b - f a ≤ b - a`, some interior point has `f' ≤ 1`. The file also records
antitonicity of `x ↦ x^z` for `z ≤ 0`. These are used in the Section 6 argument of the robust
Borell proof.
-/

namespace Gaussian.RobustBorell

noncomputable section

/-! ## Mean value theorem helpers -/

lemma exists_deriv_eq_slope_Ioo
    {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  simpa using (exists_deriv_eq_slope f hab hcont hdiff)

/-- If `f` is continuous on `[a,b]`, differentiable on `(a,b)` and `f b - f a ≤ b - a`, then
`f' ≤ 1` at some point of `(a,b)`. -/
lemma exists_deriv_le_slope_Ioo
    {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hupper : f b - f a ≤ b - a) :
    ∃ c ∈ Set.Ioo a b, deriv f c ≤ 1 := by
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope_Ioo (f := f) hab hcont hdiff
  refine ⟨c, hc, ?_⟩
  have hden : 0 < b - a := sub_pos.2 hab
  have : (f b - f a) / (b - a) ≤ 1 := by
    have : f b - f a ≤ b - a := hupper
    exact (div_le_one hden).2 this
  simpa [hderiv] using this

/-! ## `rpow` monotonicity helpers for negative exponents -/

lemma rpow_le_rpow_of_nonpos_of_le {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z :=
  Real.rpow_le_rpow_of_nonpos hx hxy hz

lemma rpow_neg_mono_of_le {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    y ^ (-s) ≤ x ^ (-s) :=
  Real.rpow_le_rpow_of_nonpos hx hxy (by simpa using (neg_nonpos.2 hs))

lemma rpow_neg_ge_of_le {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    x ^ (-s) ≥ y ^ (-s) := by
  simpa [ge_iff_le] using rpow_neg_mono_of_le (x := x) (y := y) (s := s) hx hxy hs

lemma rpow_neg_ge_of_le_of_pos {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : 0 < s) :
    x ^ (-s) ≥ y ^ (-s) :=
  rpow_neg_ge_of_le (x := x) (y := y) (s := s) hx hxy hs.le

lemma rpow_neg_ge_rpow_neg_of_le {x y s : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    x ^ (-(s)) ≥ y ^ (-(s)) := by
  simpa using rpow_neg_ge_of_le (x := x) (y := y) (s := s) hx hxy hs

end

end Gaussian.RobustBorell
