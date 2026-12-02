import Hardness.BhangaleKhot.AKS.IndependentSet
import Gaussian.Borell.J.BaselineBound

/-!
# A non-asymptotic lower bound on the AKS density threshold `Γ_{-p/(1-p)}(x)`

[AKS11] (Austrin–Khot–Safra) estimate the Gaussian quadrant probability `Γ_ρ(μ)` of the
Austrin–Khot–Safra (AKS) density threshold from below as `μ → 0`.  The parameter choice for
Bhangale–Khot Theorem 1.3 (`q = Θ(1/log d)`, `β = Θ(log d / d)`) only needs the following
weaker, explicit form:

`aksGamma_lower`: there is `c ∈ (0, 1]` with `c x² - e^{-1/p} ≤ Γ_{-p/(1-p)}(x)` for all
`p ∈ (0, 1/4]` and `x ∈ [0, 1]`.

## Proof

Write `ρ = -r`, `r = p/(1-p) ∈ (0, 1/3]`, `s = √(1-ρ²)`, and `(X, Y) = (Z₁, ρ Z₁ + s Z₂)`.  For
any `a ≤ b ≤ t` and `u` with `ρ a + s u ≤ t`, the quadrant `{X ≤ t, Y ≤ t}` contains the
rectangle `Z₁ ∈ (a, b], Z₂ ≤ u` (`quadrant_ge_rect`), so `Γ ≥ (Φ(b) - Φ(a)) Φ(u)`.

* `x < e^{-1/p}`: the left side is negative (`c ≤ 1`).
* `t = Φ⁻¹(x) > -1`: the rectangle `(-2, -1] × (-∞, -2]` gives a constant `κ > 0`.
* `t ≤ -1`, `x ≥ e^{-1/p}`: take `a = 2t`, `b = t`, `u = λ t` with `λ = (1+2r)/s`.  Mills'
  ratio gives `Φ(2t) ≤ Φ(t)/2`, `t² ≤ 2/p` and `Φ(λt) ≥ e^{-(λ²-1)t²/2} Φ(t) / (2λ)`, while
  `λ² - 1 ≤ 8.5 p`; so `Γ ≥ e^{-9} x² / 8`.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Sparsify
open Gaussian

open MeasureTheory ProbabilityTheory IndependentSet

theorem stdNormalCDF_eq_real (u : ℝ) : stdNormalCDF u = (gaussianReal 0 1).real (Set.Iic u) := by
  unfold stdNormalCDF
  exact cdf_eq_real _ u

/-- **Rectangle lower bound for a negatively correlated quadrant**: for `ρ ≤ 0`, `a ≤ b ≤ t` and
`ρ a + √(1-ρ²) u ≤ t`, the `ρ`-correlated Gaussian quadrant `{X ≤ t, Y ≤ t}` has probability at
least `(Φ(b) - Φ(a)) Φ(u)`. -/
theorem quadrant_ge_rect {ρ t a b u : ℝ} (hρ : ρ ≤ 0) (hab : a ≤ b) (hbt : b ≤ t)
    (hu : ρ * a + Real.sqrt (1 - ρ ^ 2) * u ≤ t) :
    (stdNormalCDF b - stdNormalCDF a) * stdNormalCDF u ≤
      (bivariateGaussian ρ).real (Set.Iic t ×ˢ Set.Iic t) := by
  have hmeas : MeasurableSet (Set.Iic t ×ˢ Set.Iic t : Set (ℝ × ℝ)) :=
    measurableSet_Iic.prod measurableSet_Iic
  unfold bivariateGaussian
  rw [map_measureReal_apply (gaussianCoupling ρ).continuous.measurable hmeas]
  have hrect : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real (Set.Ioc a b ×ˢ Set.Iic u)
      = (stdNormalCDF b - stdNormalCDF a) * stdNormalCDF u := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, stdNormalCDF_Ioc a b hab, stdNormalCDF_eq_real u]
  rw [← hrect]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
  simp only [Set.mem_Ioc, Set.mem_Iic] at hz₁ hz₂
  simp only [Set.mem_preimage, gaussianCoupling_apply, Set.mem_prod, Set.mem_Iic]
  refine ⟨by linarith [hz₁.2], ?_⟩
  have h1 : ρ * z₁ ≤ ρ * a := mul_le_mul_of_nonpos_left hz₁.1.le hρ
  have h2 : Real.sqrt (1 - ρ ^ 2) * z₂ ≤ Real.sqrt (1 - ρ ^ 2) * u :=
    mul_le_mul_of_nonneg_left hz₂ (Real.sqrt_nonneg _)
  linarith

/-! ## Mills-ratio consequences, at negative arguments -/

theorem stdNormalPDF_eq (w : ℝ) :
    stdNormalPDF w = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2) / 2) := rfl

theorem cdf_neg_le_pdf_div {w : ℝ} (hw : 0 < w) : stdNormalCDF (-w) ≤ stdNormalPDF w / w :=
  Gaussian.gaussianUpperTail_le_stdNormalPDF_div hw

theorem pdf_div_two_le_cdf_neg {w : ℝ} (hw : 1 ≤ w) :
    stdNormalPDF w / (2 * w) ≤ stdNormalCDF (-w) := by
  have hw0 : 0 < w := by linarith
  have h := Gaussian.stdNormalPDF_div_add_inv_le_gaussianUpperTail hw0
  have hinv : w⁻¹ ≤ w := by
    rw [inv_le_iff_one_le_mul₀ hw0]; nlinarith
  refine le_trans ?_ h
  apply div_le_div_of_nonneg_left (stdNormalPDF_nonneg w) (by positivity)
  linarith

theorem sqrt_two_pi_inv_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  rw [Real.one_le_sqrt]
  nlinarith [Real.pi_gt_three]

/-- `Φ(-w) ≤ e^{-w²/2}` for `w ≥ 1`. -/
theorem cdf_neg_le_exp {w : ℝ} (hw : 1 ≤ w) : stdNormalCDF (-w) ≤ Real.exp (-(w ^ 2) / 2) := by
  have hw0 : 0 < w := by linarith
  refine (cdf_neg_le_pdf_div hw0).trans ?_
  rw [div_le_iff₀ hw0, stdNormalPDF_eq]
  have he := Real.exp_pos (-(w ^ 2) / 2)
  have := sqrt_two_pi_inv_le_one
  have hs : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  nlinarith

theorem pdf_mul (μ w : ℝ) :
    stdNormalPDF (μ * w) = stdNormalPDF w * Real.exp (-((μ ^ 2 - 1) * w ^ 2) / 2) := by
  rw [stdNormalPDF_eq, stdNormalPDF_eq, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `Φ(-μ w) ≥ e^{-(μ²-1)w²/2} Φ(-w) / (2μ)` for `μ, w ≥ 1`. -/
theorem cdf_neg_mul_ge {μ w : ℝ} (hμ : 1 ≤ μ) (hw : 1 ≤ w) :
    Real.exp (-((μ ^ 2 - 1) * w ^ 2) / 2) * stdNormalCDF (-w) / (2 * μ)
      ≤ stdNormalCDF (-(μ * w)) := by
  have hw0 : 0 < w := by linarith
  have hμ0 : 0 < μ := by linarith
  have h1 := pdf_div_two_le_cdf_neg (w := μ * w) (by nlinarith)
  refine le_trans ?_ h1
  rw [pdf_mul]
  have h2 := cdf_neg_le_pdf_div hw0
  have he := Real.exp_pos (-((μ ^ 2 - 1) * w ^ 2) / 2)
  rw [le_div_iff₀ hw0] at h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : stdNormalCDF (-w) * w * 2 * μ * Real.exp (-((μ ^ 2 - 1) * w ^ 2) / 2)
      ≤ stdNormalPDF w * 2 * μ * Real.exp (-((μ ^ 2 - 1) * w ^ 2) / 2) := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * μ * Real.exp (-((μ ^ 2 - 1) * w ^ 2) / 2))
    nlinarith
  nlinarith

/-- `Φ(-2w) ≤ Φ(-w) / 2` for `w ≥ 1`. -/
theorem cdf_neg_two_mul_le {w : ℝ} (hw : 1 ≤ w) :
    stdNormalCDF (-(2 * w)) ≤ stdNormalCDF (-w) / 2 := by
  have hw0 : 0 < w := by linarith
  have h1 := cdf_neg_le_pdf_div (w := 2 * w) (by linarith)
  have h2 := pdf_div_two_le_cdf_neg hw
  rw [pdf_mul] at h1
  have hexp : Real.exp (-(((2 : ℝ) ^ 2 - 1) * w ^ 2) / 2) ≤ 1 / 2 := by
    have h3 : Real.exp (-(((2 : ℝ) ^ 2 - 1) * w ^ 2) / 2) ≤ Real.exp (-(3 / 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h4 : Real.exp (-(3 / 2 : ℝ)) * Real.exp (3 / 2) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 := Real.add_one_le_exp (3 / 2 : ℝ)
    have h6 := Real.exp_pos (-(3 / 2 : ℝ))
    nlinarith
  have hp := stdNormalPDF_nonneg w
  calc stdNormalCDF (-(2 * w))
      ≤ stdNormalPDF w * Real.exp (-(((2 : ℝ) ^ 2 - 1) * w ^ 2) / 2) / (2 * w) := h1
    _ ≤ stdNormalPDF w * (1 / 2) / (2 * w) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hexp hp
    _ = stdNormalPDF w / (2 * w) / 2 := by ring
    _ ≤ stdNormalCDF (-w) / 2 := by linarith

/-! ## The correlation `ρ = -p/(1-p)` -/

/-- `r = p/(1-p) ≤ 4p/3` for `p ≤ 1/4`. -/
theorem r_le {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4) : p / (1 - p) ≤ 4 * p / 3 := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

theorem r_nonneg {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4) : 0 ≤ p / (1 - p) :=
  div_nonneg hp0.le (by linarith)

/-- `√(1 - r²) ≥ 9/10` for `0 ≤ r ≤ 1/3`. -/
theorem sqrt_ge {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) : 9 / 10 ≤ Real.sqrt (1 - (-r) ^ 2) := by
  rw [Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith

theorem sqrt_le_one' (r : ℝ) : Real.sqrt (1 - (-r) ^ 2) ≤ 1 := by
  calc Real.sqrt (1 - (-r) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
    _ = 1 := Real.sqrt_one

/-- The constant `κ = (Φ(-1) - Φ(-2)) Φ(-2)` of the bulk regime `t ≥ -1`. -/
def kappa : ℝ := (stdNormalCDF (-1) - stdNormalCDF (-2)) * stdNormalCDF (-2)

theorem kappa_pos : 0 < kappa := by
  unfold kappa
  apply mul_pos
  · have := stdNormalCDF_strictMono (show (-2 : ℝ) < -1 by norm_num); linarith
  · exact stdNormalCDF_pos _

/-- **Bulk regime** `t ≥ -1`. -/
theorem quadrant_ge_kappa {r t : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) (ht : -1 ≤ t) :
    kappa ≤ (bivariateGaussian (-r)).real (Set.Iic t ×ˢ Set.Iic t) := by
  refine quadrant_ge_rect (a := -2) (b := -1) (u := -2) (by linarith) (by norm_num) ht ?_
  have := sqrt_ge hr0 hr
  nlinarith

/-- **Tail regime** `t = -w ≤ -1`, with `Φ(t) ≥ e^{-1/p}`. -/
theorem quadrant_ge_tail {p w : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 4) (hw : 1 ≤ w)
    (hx : Real.exp (-(1 / p)) ≤ stdNormalCDF (-w)) :
    Real.exp (-9) / 8 * stdNormalCDF (-w) ^ 2 ≤
      (bivariateGaussian (-(p / (1 - p)))).real (Set.Iic (-w) ×ˢ Set.Iic (-w)) := by
  set r := p / (1 - p) with hr_def
  have hr0 : 0 ≤ r := r_nonneg hp0 hp
  have hr4 : r ≤ 4 * p / 3 := r_le hp0 hp
  have hr3 : r ≤ 1 / 3 := by linarith
  set s := Real.sqrt (1 - (-r) ^ 2) with hs_def
  have hs9 : 9 / 10 ≤ s := sqrt_ge hr0 hr3
  have hs1 : s ≤ 1 := sqrt_le_one' r
  have hs0 : 0 < s := by linarith
  have hss : s ^ 2 = 1 - r ^ 2 := by
    rw [hs_def, Real.sq_sqrt (by nlinarith)]; ring
  set μ := (1 + 2 * r) / s with hμ_def
  have hμ1 : 1 ≤ μ := by rw [hμ_def, le_div_iff₀ hs0]; linarith
  have hμ2 : μ ≤ 2 := by rw [hμ_def, div_le_iff₀ hs0]; linarith
  have hμs : μ * s = 1 + 2 * r := by rw [hμ_def]; field_simp
  -- `w² ≤ 2/p`
  have hw2 : w ^ 2 ≤ 2 / p := by
    have h := hx.trans (cdf_neg_le_exp hw)
    rw [Real.exp_le_exp] at h
    rw [le_div_iff₀ hp0]
    have : 1 / p * p = 1 := by field_simp
    nlinarith
  -- `(μ² - 1) w² ≤ 17`
  have hμsq : (μ ^ 2 - 1) * s ^ 2 = 4 * r + 5 * r ^ 2 := by
    have : μ ^ 2 * s ^ 2 = (1 + 2 * r) ^ 2 := by rw [← hμs]; ring
    rw [sub_mul, this, hss]; ring
  have hμ' : μ ^ 2 - 1 ≤ 51 / 8 * r := by
    have h89 : 8 / 9 ≤ s ^ 2 := by rw [hss]; nlinarith
    have hpos : 0 ≤ μ ^ 2 - 1 := by nlinarith
    nlinarith
  have hexp : -9 ≤ -((μ ^ 2 - 1) * w ^ 2) / 2 := by
    have h1 : (μ ^ 2 - 1) * w ^ 2 ≤ 51 / 8 * r * w ^ 2 :=
      mul_le_mul_of_nonneg_right hμ' (sq_nonneg w)
    have h2 : r * w ^ 2 ≤ 4 * p / 3 * (2 / p) :=
      mul_le_mul hr4 hw2 (sq_nonneg w) (by positivity)
    have h3 : 4 * p / 3 * (2 / p) = 8 / 3 := by field_simp; ring
    nlinarith
  -- the rectangle
  have hrect := quadrant_ge_rect (ρ := -r) (t := -w) (a := -(2 * w)) (b := -w) (u := -(μ * w))
    (by linarith) (by linarith) le_rfl (by
      rw [← hs_def]
      have : s * (-(μ * w)) = -((μ * s) * w) := by ring
      rw [this, hμs]; nlinarith)
  refine le_trans ?_ hrect
  have hx2 := cdf_neg_two_mul_le hw
  have hxμ := cdf_neg_mul_ge hμ1 hw
  set x := stdNormalCDF (-w)
  have hx0 : 0 < x := stdNormalCDF_pos _
  have he : Real.exp (-9) ≤ Real.exp (-((μ ^ 2 - 1) * w ^ 2) / 2) := Real.exp_le_exp.2 hexp
  have hA : x / 2 ≤ x - stdNormalCDF (-(2 * w)) := by linarith
  have hB : Real.exp (-9) * x / 4 ≤ stdNormalCDF (-(μ * w)) := by
    refine le_trans ?_ hxμ
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h9 : 0 ≤ Real.exp (-9) * x := by positivity
    calc Real.exp (-9) * x * (2 * μ) ≤ Real.exp (-9) * x * 4 :=
          mul_le_mul_of_nonneg_left (by linarith) h9
      _ ≤ Real.exp (-((μ ^ 2 - 1) * w ^ 2) / 2) * x * 4 := by
          have := mul_le_mul_of_nonneg_right he hx0.le
          linarith
  have hB0 : 0 ≤ Real.exp (-9) * x / 4 := by positivity
  calc Real.exp (-9) / 8 * x ^ 2 = (x / 2) * (Real.exp (-9) * x / 4) := by ring
    _ ≤ (x - stdNormalCDF (-(2 * w))) * stdNormalCDF (-(μ * w)) :=
        mul_le_mul hA hB hB0 (by linarith)

/-! ## The bound -/

theorem borellJ_diag_interior {x : ℝ} (ρ : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    borellJ x x ρ = (bivariateGaussian ρ).real
      (Set.Iic (stdNormalQuantile x) ×ˢ Set.Iic (stdNormalQuantile x)) := by
  unfold borellJ
  rw [if_neg (by push Not; exact ⟨hx0, hx0⟩), if_neg (by push Not; intro h; linarith),
    if_neg (by linarith), if_neg (by linarith)]

/-- **A non-asymptotic AKS `Γ` lower bound.**  There is `c ∈ (0, 1]` with
`c x² - e^{-1/p} ≤ Γ_{-p/(1-p)}(x)` for every `p ∈ (0, 1/4]` and `x ∈ [0, 1]`. -/
theorem aksGamma_lower : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ p x : ℝ, 0 < p → p ≤ 1 / 4 → 0 ≤ x → x ≤ 1 →
    c * x ^ 2 - Real.exp (-(1 / p)) ≤ IndependentSet.aksGamma p x := by
  set c := min (Real.exp (-9) / 8) kappa with hc_def
  have hc0 : 0 < c := lt_min (by positivity) kappa_pos
  have hc1 : c ≤ 1 := by
    refine (min_le_left _ _).trans ?_
    have : Real.exp (-9) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith
  refine ⟨c, hc0, hc1, fun p x hp0 hp hx0 hx1 => ?_⟩
  have hE := Real.exp_pos (-(1 / p))
  unfold IndependentSet.aksGamma borelGamma
  rcases hx0.eq_or_lt with h0 | h0
  · subst h0; simp [borellJ]; nlinarith [Real.exp_pos (-p⁻¹)]
  rcases hx1.eq_or_lt with h1 | h1
  · subst h1
    have : borellJ 1 1 (-(p / (1 - p))) = 1 := by simp [borellJ]
    rw [this]; nlinarith
  rw [borellJ_diag_interior _ h0 h1]
  set t := stdNormalQuantile x with ht_def
  have htx : stdNormalCDF t = x := stdNormalQuantile_spec x h0 h1
  have hx2 : x ^ 2 ≤ x := by nlinarith
  by_cases hsmall : x < Real.exp (-(1 / p))
  · have : 0 ≤ (bivariateGaussian (-(p / (1 - p)))).real (Set.Iic t ×ˢ Set.Iic t) :=
      measureReal_nonneg
    nlinarith
  push Not at hsmall
  by_cases hbulk : -1 ≤ t
  · have := quadrant_ge_kappa (r_nonneg hp0 hp) (by linarith [r_le hp0 hp]) hbulk
    have hck : c ≤ kappa := min_le_right _ _
    nlinarith
  · push Not at hbulk
    have hw : 1 ≤ -t := by linarith
    have hneg : -(-t) = t := neg_neg t
    have h := quadrant_ge_tail hp0 hp hw (by rw [hneg, htx]; exact hsmall)
    rw [hneg, htx] at h
    have hce : c ≤ Real.exp (-9) / 8 := min_le_left _ _
    nlinarith [sq_nonneg x]

end Hardness.BhangaleKhot.Sparsify
