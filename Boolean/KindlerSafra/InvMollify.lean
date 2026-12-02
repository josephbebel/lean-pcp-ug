import Invariance.FKMW.Lipschitz.Mollify

/-!
# A `C³` sandwich for the indicator of `[u - γ, u + γ]`

`trap u γ w` is the trapezoid equal to `1` on `|t - u| ≤ γ`, `0` on `|t - u| ≥ γ + w`, linear in
between (Lipschitz constant `1 / w`), so it lies between the indicators of `|t - u| ≤ γ` and
`|t - u| ≤ γ + w`.  Its mollification `bumpψ k u γ w = mollify k (trap u γ w)` at radius
`r = 1/(k+1)` is smooth, uniformly `r / w`-close to the trapezoid, bounded by `1`, has first and
second derivatives bounded by the corresponding kernel integrals, and has
`|ψ'''| ≤ (k+1)³ · I₃` with `I₃ = ∫ |κ₀'''|` the fixed kernel constant.
-/

namespace Boolean.KindlerSafra
section

open Invariance.FKMW.LipschitzSmoothApprox1D MeasureTheory

noncomputable section

/-- Trapezoid: `1` on `|t-u| ≤ γ`, `0` on `|t-u| ≥ γ+w`, slope `1/w` in between. -/
def trap (u γ w : ℝ) : ℝ → ℝ := fun t => max 0 (min 1 ((γ + w - |t - u|) / w))

lemma trap_nonneg (u γ w t : ℝ) : 0 ≤ trap u γ w t := le_max_left _ _

lemma trap_le_one (u γ w t : ℝ) : trap u γ w t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma abs_trap_le_one (u γ w t : ℝ) : |trap u γ w t| ≤ 1 := by
  rw [abs_of_nonneg (trap_nonneg _ _ _ _)]; exact trap_le_one _ _ _ _

lemma trap_eq_one {u γ w t : ℝ} (hw : 0 < w) (ht : |t - u| ≤ γ) : trap u γ w t = 1 := by
  have : 1 ≤ (γ + w - |t - u|) / w := by rw [le_div_iff₀ hw]; linarith
  simp [trap, min_eq_left this]

lemma trap_eq_zero {u γ w t : ℝ} (hw : 0 < w) (ht : γ + w < |t - u|) : trap u γ w t = 0 := by
  have : (γ + w - |t - u|) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  simp only [trap]
  exact max_eq_left (le_trans (min_le_right _ _) this)

lemma lipschitzWith_trap (u γ w : ℝ) (hw : 0 < w) :
    LipschitzWith ⟨1 / w, by positivity⟩ (trap u γ w) := by
  have hlin : LipschitzWith ⟨1 / w, by positivity⟩ (fun t : ℝ => (γ + w - |t - u|) / w) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change |(γ + w - |x - u|) / w - (γ + w - |y - u|) / w| ≤ (1 / w) * |x - y|
    have h1 : (γ + w - |x - u|) / w - (γ + w - |y - u|) / w = (|y - u| - |x - u|) / w := by ring
    rw [h1, abs_div, abs_of_pos hw, div_eq_mul_inv, mul_comm, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := abs_abs_sub_abs_le_abs_sub (y - u) (x - u)
    calc _ ≤ |(y - u) - (x - u)| := this
      _ = |x - y| := by rw [abs_sub_comm]; ring_nf
  exact (hlin.const_min 1).const_max 0

lemma continuous_trap (u γ w : ℝ) (hw : 0 < w) : Continuous (trap u γ w) :=
  (lipschitzWith_trap u γ w hw).continuous

lemma measurable_trap (u γ w : ℝ) (hw : 0 < w) : Measurable (trap u γ w) :=
  (continuous_trap u γ w hw).measurable

/-- The indicator of `|t-u| ≤ γ` lies below the trapezoid. -/
lemma ind_le_trap (u γ w t : ℝ) (hw : 0 < w) :
    (if |t - u| ≤ γ then (1 : ℝ) else 0) ≤ trap u γ w t := by
  split_ifs with h
  · rw [trap_eq_one hw h]
  · exact trap_nonneg _ _ _ _

/-- The trapezoid lies below the indicator of `|t-u| ≤ γ + w`. -/
lemma trap_le_ind (u γ w t : ℝ) (hw : 0 < w) :
    trap u γ w t ≤ (if |t - u| ≤ γ + w then (1 : ℝ) else 0) := by
  split_ifs with h
  · exact trap_le_one _ _ _ _
  · rw [trap_eq_zero hw (lt_of_not_ge h)]

/-! ### The mollified trapezoid -/

/-- The mollified trapezoid `mollify k (trap u γ w)` (mollifier radius `1/(k+1)`), a `C³` test
function close to the trapezoid. -/
def bumpψ (k : ℕ) (u γ w : ℝ) : ℝ → ℝ := mollify k (trap u γ w)

/-- Third-derivative kernel constant `I₃ = ∫ |κ₀'''|`. -/
def kernelI3 : ℝ := ∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|

lemma kernelI3_nonneg : 0 ≤ kernelI3 := integral_nonneg fun _ => abs_nonneg _

lemma bumpψ_contDiff (k : ℕ) (u γ w : ℝ) (hw : 0 < w) : ContDiff ℝ 3 (bumpψ k u γ w) :=
  (mollify_contDiff k ((continuous_trap u γ w hw).locallyIntegrable)).of_le
    (WithTop.coe_le_coe.mpr le_top)

lemma abs_bumpψ_sub_trap_le (k : ℕ) (u γ w : ℝ) (hw : 0 < w) (t : ℝ) :
    |bumpψ k u γ w t - trap u γ w t| ≤ (1 / w) * (1 / ((k : ℝ) + 1)) := by
  have := abs_mollify_sub_le_of_lipschitzWith (lipschitzWith_trap u γ w hw) k t
  change _ ≤ (1 / w) * _ at this
  simpa [bumpψ, mollifierBump_rOut, mollifierRadius] using this

lemma abs_bumpψ_le_one (k : ℕ) (u γ w : ℝ) (hw : 0 < w) (t : ℝ) : |bumpψ k u γ w t| ≤ 1 :=
  abs_mollify_le_one_of_abs_le_one k (continuous_trap u γ w hw) (abs_trap_le_one u γ w) t

lemma abs_deriv_bumpψ_le (k : ℕ) (u γ w : ℝ) (hw : 0 < w) (t : ℝ) :
    |deriv (bumpψ k u γ w) t| ≤ ∫ s, |deriv (mollifierKernel k) s| :=
  abs_deriv_mollify_le k (continuous_trap u γ w hw) (abs_trap_le_one u γ w) t

lemma abs_iteratedDeriv_two_bumpψ_le (k : ℕ) (u γ w : ℝ) (hw : 0 < w) (t : ℝ) :
    |iteratedDeriv 2 (bumpψ k u γ w) t| ≤ ∫ s, |iteratedDeriv 2 (mollifierKernel k) s| :=
  abs_iteratedDeriv_two_mollify_le k (continuous_trap u γ w hw) (abs_trap_le_one u γ w) t

lemma abs_iteratedDeriv_three_bumpψ_le (k : ℕ) (u γ w : ℝ) (hw : 0 < w) (t : ℝ) :
    |iteratedDeriv 3 (bumpψ k u γ w) t| ≤ ((k : ℝ) + 1) ^ 3 * kernelI3 := by
  have h := abs_iteratedDeriv_three_mollify_le k (continuous_trap u γ w hw)
    (abs_trap_le_one u γ w) t
  rw [integral_abs_iteratedDeriv_three_mollifierKernel_eq] at h
  simpa [bumpψ, kernelI3] using h

end

end
end Boolean.KindlerSafra
