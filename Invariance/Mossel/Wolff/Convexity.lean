import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Oleszkiewicz convexity for the sharp two-point inequality

This is the analytic convexity step in the proof of Wolff's sharp two-point hypercontractive
inequality for the asymmetric two-point space. For `1 ≤ p ≤ 2`, it proves convexity on
`0 ≤ z < 1` of

```text
((1 + sqrt z)^p + (1 - sqrt z)^p)^(2/p)
```

(`convexOn_wolffEvenPowerMean_Ico`). The sign of the second derivative is reduced to the sharp
trapezoid inequality for `t^(p-2)`.
-/

namespace Invariance.Mossel

open Set

noncomputable section

/-- The even power sum `(1 + sqrt z)^p + (1 - sqrt z)^p`. -/
def wolffEvenPowerSum (p z : ℝ) : ℝ :=
  (1 + Real.sqrt z) ^ p + (1 - Real.sqrt z) ^ p

/-- The derivative of `wolffEvenPowerSum p` at a point `0 < z < 1`. -/
def wolffEvenPowerSumDeriv (p z : ℝ) : ℝ :=
  p / (2 * Real.sqrt z) *
    ((1 + Real.sqrt z) ^ (p - 1) -
      (1 - Real.sqrt z) ^ (p - 1))

/-- The second derivative of `wolffEvenPowerSum p` at a point `0 < z < 1`. -/
def wolffEvenPowerSumDeriv2 (p z : ℝ) : ℝ :=
  p / (4 * (Real.sqrt z) ^ (3 : ℕ)) *
    (Real.sqrt z * (p - 1) *
        ((1 + Real.sqrt z) ^ (p - 2) +
          (1 - Real.sqrt z) ^ (p - 2)) -
      ((1 + Real.sqrt z) ^ (p - 1) -
        (1 - Real.sqrt z) ^ (p - 1)))

lemma one_add_mul_one_sub_inv_mul_inv_rpow_le_one
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 1 ≤ t) :
    (1 + s * (1 - t⁻¹)) * (t⁻¹) ^ s ≤ 1 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have htinv0 : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have htinv1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hu : -1 ≤ t⁻¹ - 1 := by linarith
  have hconcave := rpow_one_add_le_one_add_mul_self
    (s := t⁻¹ - 1) hu hs0 hs1
  have hpow : (t⁻¹) ^ s ≤ 1 - s * (1 - t⁻¹) := by
    have hbase : 1 + (t⁻¹ - 1) = t⁻¹ := by ring
    have hright : 1 + s * (t⁻¹ - 1) = 1 - s * (1 - t⁻¹) := by ring
    rw [hbase, hright] at hconcave
    exact hconcave
  have hv0 : 0 ≤ s * (1 - t⁻¹) :=
    mul_nonneg hs0 (sub_nonneg.mpr htinv1)
  have hfactor : 0 ≤ 1 + s * (1 - t⁻¹) := by linarith
  calc
    (1 + s * (1 - t⁻¹)) * (t⁻¹) ^ s ≤
        (1 + s * (1 - t⁻¹)) * (1 - s * (1 - t⁻¹)) :=
      mul_le_mul_of_nonneg_left hpow hfactor
    _ ≤ 1 := by nlinarith [sq_nonneg (s * (1 - t⁻¹))]

/--
Twice the error of the trapezoid rule for `∫_1^t r s^(r-1) ds = t^r - 1`:
`r (t - 1) (t^(r-1) + 1) - 2 (t^r - 1)`.
-/
def wolffRpowTrapezoidGap (r t : ℝ) : ℝ :=
  r * (t - 1) * (t ^ (r - 1) + 1) - 2 * (t ^ r - 1)

/-- The derivative of `wolffRpowTrapezoidGap r` in `t`. -/
def wolffRpowTrapezoidGapDeriv (r t : ℝ) : ℝ :=
  r * (1 - t ^ (r - 1) +
    (r - 1) * (t - 1) * t ^ (r - 2))

lemma hasDerivAt_wolffRpowTrapezoidGap {r t : ℝ} (ht : 0 < t) :
    HasDerivAt (wolffRpowTrapezoidGap r) (wolffRpowTrapezoidGapDeriv r t) t := by
  have hpowPrev := Real.hasDerivAt_rpow_const
    (x := t) (p := r - 1) (Or.inl ht.ne')
  have hpow := Real.hasDerivAt_rpow_const
    (x := t) (p := r) (Or.inl ht.ne')
  have hleft := ((hasDerivAt_const t r).mul
    ((hasDerivAt_id t).sub_const 1)).mul
      (hpowPrev.add_const 1)
  have hright := (hasDerivAt_const t 2).mul (hpow.sub_const 1)
  have hgap := hleft.sub hright
  change HasDerivAt (wolffRpowTrapezoidGap r) _ t at hgap
  apply hgap.congr_deriv
  unfold wolffRpowTrapezoidGapDeriv
  simp only [Pi.mul_apply, id_eq, zero_mul, mul_one]
  ring_nf

lemma wolffRpowTrapezoidGapDeriv_nonneg
    {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : 1 ≤ t) :
    0 ≤ wolffRpowTrapezoidGapDeriv r t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hconcave := one_add_mul_one_sub_inv_mul_inv_rpow_le_one
    (s := 1 - r) (t := t) (by linarith) (by linarith) ht
  have hpowNeg : t ^ (r - 1) = (t⁻¹) ^ (1 - r) := by
    rw [show r - 1 = -(1 - r) by ring, Real.rpow_neg_eq_inv_rpow]
  have hpowShift : t ^ (r - 1) = t ^ (r - 2) * t := by
    rw [show r - 1 = (r - 2) + 1 by ring, Real.rpow_add ht0,
      Real.rpow_one]
  have htail : (t - 1) * t ^ (r - 2) =
      t ^ (r - 1) * (1 - t⁻¹) := by
    rw [hpowShift]
    field_simp [ht0.ne']
  unfold wolffRpowTrapezoidGapDeriv
  rw [mul_assoc (r - 1) (t - 1) (t ^ (r - 2)), htail, hpowNeg]
  nlinarith

lemma rpow_trapezoid_gap_nonneg
    {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : 1 ≤ t) :
    0 ≤ wolffRpowTrapezoidGap r t := by
  have hcontinuous : ContinuousOn (wolffRpowTrapezoidGap r) (Ici 1) := by
    unfold wolffRpowTrapezoidGap
    have hpowPrev : ContinuousOn (fun t : ℝ => t ^ (r - 1)) (Ici 1) :=
      continuousOn_id.rpow_const (fun t ht =>
        Or.inl (ne_of_gt (zero_lt_one.trans_le ht)))
    have hpow : ContinuousOn (fun t : ℝ => t ^ r) (Ici 1) :=
      continuousOn_id.rpow_const (fun t ht =>
        Or.inl (ne_of_gt (zero_lt_one.trans_le ht)))
    exact (((continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const)).mul
        (hpowPrev.add continuousOn_const)).sub
          (continuousOn_const.mul (hpow.sub continuousOn_const)))
  have hmono : MonotoneOn (wolffRpowTrapezoidGap r) (Ici 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hcontinuous
      (fun x hx => by
        have hx' : 1 < x := by
          simpa only [interior_Ici, mem_Ioi] using hx
        exact (hasDerivAt_wolffRpowTrapezoidGap
          (zero_lt_one.trans hx')).hasDerivWithinAt)
      (fun x hx => by
        have hx' : 1 < x := by
          simpa only [interior_Ici, mem_Ioi] using hx
        exact wolffRpowTrapezoidGapDeriv_nonneg hr0 hr1 hx'.le)
  have hbase : wolffRpowTrapezoidGap r 1 = 0 := by
    simp [wolffRpowTrapezoidGap]
  rw [← hbase]
  apply hmono
  · exact mem_Ici.mpr (le_refl (1 : ℝ))
  · exact mem_Ici.mpr ht
  · exact ht

lemma wolffEvenPowerSum_secondBracket_nonneg
    {p z : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hz0 : 0 < z) (hz1 : z < 1) :
    0 ≤ Real.sqrt z * (p - 1) *
        ((1 + Real.sqrt z) ^ (p - 2) +
          (1 - Real.sqrt z) ^ (p - 2)) -
      ((1 + Real.sqrt z) ^ (p - 1) -
        (1 - Real.sqrt z) ^ (p - 1)) := by
  let x := Real.sqrt z
  let b := 1 - x
  let t := (1 + x) / b
  change 0 ≤ x * (p - 1) *
      ((1 + x) ^ (p - 2) + b ^ (p - 2)) -
    ((1 + x) ^ (p - 1) - b ^ (p - 1))
  have hx0 : 0 < x := Real.sqrt_pos.2 hz0
  have hx1 : x < 1 := by
    dsimp [x]
    nlinarith [Real.sq_sqrt hz0.le]
  have hb0 : 0 < b := by dsimp [b]; linarith
  have ht1 : 1 ≤ t := by
    dsimp [t, b]
    apply (le_div_iff₀ (by linarith)).2
    linarith
  have hgap := rpow_trapezoid_gap_nonneg
    (r := p - 1) (t := t) (by linarith) (by linarith) ht1
  unfold wolffRpowTrapezoidGap at hgap
  rw [show p - 1 - 1 = p - 2 by ring] at hgap
  have hgap' : 2 * (t ^ (p - 1) - 1) ≤
      (p - 1) * (t - 1) * (t ^ (p - 2) + 1) := by
    nlinarith
  have hbase : 1 + x = b * t := by
    dsimp [b, t]
    field_simp [ne_of_gt (by linarith : 0 < 1 - x)]
  have hpow (e : ℝ) : (1 + x) ^ e = b ^ e * t ^ e := by
    rw [hbase, Real.mul_rpow hb0.le (zero_le_one.trans ht1)]
  have hbr : b ^ (p - 1) = b ^ (p - 2) * b := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hb0,
      Real.rpow_one]
  have hratio : (t - 1) * b = 2 * x := by
    dsimp [t, b]
    field_simp [ne_of_gt (by linarith : 0 < 1 - x)]
    ring
  have hscaled := mul_le_mul_of_nonneg_left hgap'
    (Real.rpow_nonneg hb0.le (p - 1))
  rw [hpow (p - 2), hpow (p - 1)]
  rw [hbr]
  rw [hbr] at hscaled
  have hscaledClean :
      2 * (b ^ (p - 2) * b * (t ^ (p - 1) - 1)) ≤
        2 * (x * (p - 1) * b ^ (p - 2) * (t ^ (p - 2) + 1)) := by
    calc
      2 * (b ^ (p - 2) * b * (t ^ (p - 1) - 1)) =
          b ^ (p - 2) * b * (2 * (t ^ (p - 1) - 1)) := by ring
      _ ≤ b ^ (p - 2) * b *
          ((p - 1) * (t - 1) * (t ^ (p - 2) + 1)) := hscaled
      _ = b ^ (p - 2) * (p - 1) * ((t - 1) * b) *
          (t ^ (p - 2) + 1) := by ring
      _ = b ^ (p - 2) * (p - 1) * (2 * x) *
          (t ^ (p - 2) + 1) := by rw [hratio]
      _ = 2 * (x * (p - 1) * b ^ (p - 2) *
          (t ^ (p - 2) + 1)) := by ring
  nlinarith

lemma hasDerivAt_wolffEvenPowerSum {p z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (wolffEvenPowerSum p) (wolffEvenPowerSumDeriv p z) z := by
  have hsqrt : Real.sqrt z ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hz0)
  have hplus : 1 + Real.sqrt z ≠ 0 := by positivity
  have hminus : 1 - Real.sqrt z ≠ 0 := by
    have hsqrt_lt : Real.sqrt z < 1 := by nlinarith [Real.sq_sqrt hz0.le]
    linarith
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt z)) z := by
    simpa using (hasDerivAt_id z).sqrt hz0.ne'
  have hp := ((hasDerivAt_const z 1).add hs).rpow_const
    (p := p) (Or.inl hplus)
  have hm := ((hasDerivAt_const z 1).sub hs).rpow_const
    (p := p) (Or.inl hminus)
  have hsum := hp.add hm
  change HasDerivAt (wolffEvenPowerSum p) _ z at hsum
  apply hsum.congr_deriv
  unfold wolffEvenPowerSumDeriv
  simp only [Pi.add_apply, Pi.sub_apply, zero_add, zero_sub]
  field_simp [hsqrt]
  ring

lemma hasDerivAt_wolffEvenPowerSumDeriv {p z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (wolffEvenPowerSumDeriv p) (wolffEvenPowerSumDeriv2 p z) z := by
  have hsqrt : Real.sqrt z ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hz0)
  have hplus : 1 + Real.sqrt z ≠ 0 := by positivity
  have hminus : 1 - Real.sqrt z ≠ 0 := by
    have hsqrt_lt : Real.sqrt z < 1 := by nlinarith [Real.sq_sqrt hz0.le]
    linarith
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt z)) z := by
    simpa using (hasDerivAt_id z).sqrt hz0.ne'
  have hpin := ((hasDerivAt_const z 1).add hs).rpow_const
    (p := p - 1) (Or.inl hplus)
  have hmin := ((hasDerivAt_const z 1).sub hs).rpow_const
    (p := p - 1) (Or.inl hminus)
  have hdiff := hpin.sub hmin
  have hfactor : HasDerivAt (fun z : ℝ => p / (2 * Real.sqrt z))
      (-p / (4 * (Real.sqrt z) ^ (3 : ℕ))) z := by
    have hdiv := (hasDerivAt_const z p).div
      ((hasDerivAt_const z 2).mul hs)
        (mul_ne_zero (by norm_num) hsqrt)
    change HasDerivAt (fun z : ℝ => p / (2 * Real.sqrt z)) _ z at hdiv
    apply hdiv.congr_deriv
    simp only [Pi.mul_apply, zero_mul, zero_add]
    field_simp [hsqrt]
    ring
  have hprod := hfactor.mul hdiff
  change HasDerivAt (wolffEvenPowerSumDeriv p) _ z at hprod
  apply hprod.congr_deriv
  unfold wolffEvenPowerSumDeriv2
  have hexp : p - 1 - 1 = p - 2 := by ring
  rw [hexp]
  simp only [Pi.add_apply, Pi.sub_apply, zero_add, zero_sub]
  field_simp [hsqrt]
  ring

lemma wolffEvenPowerSumDeriv2_nonneg
    {p z : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hz0 : 0 < z) (hz1 : z < 1) :
    0 ≤ wolffEvenPowerSumDeriv2 p z := by
  unfold wolffEvenPowerSumDeriv2
  apply mul_nonneg
  · positivity
  · exact wolffEvenPowerSum_secondBracket_nonneg hp1 hp2 hz0 hz1

lemma convexOn_wolffEvenPowerSum_Ico
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ConvexOn ℝ (Ico 0 1) (wolffEvenPowerSum p) := by
  have hcontinuous : ContinuousOn (wolffEvenPowerSum p) (Ico 0 1) := by
    unfold wolffEvenPowerSum
    have hsqrt : ContinuousOn Real.sqrt (Ico (0 : ℝ) 1) :=
      Real.continuous_sqrt.continuousOn
    have hplusBase : ContinuousOn (fun z : ℝ => 1 + Real.sqrt z)
        (Ico 0 1) := continuousOn_const.add hsqrt
    have hminusBase : ContinuousOn (fun z : ℝ => 1 - Real.sqrt z)
        (Ico 0 1) := continuousOn_const.sub hsqrt
    have hplus := hplusBase.rpow_const
      (p := p) (fun _ _ => Or.inr (by linarith))
    have hminus := hminusBase.rpow_const
      (p := p) (fun _ _ => Or.inr (by linarith))
    exact hplus.add hminus
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ico 0 1) hcontinuous
  · intro z hz
    have hz' : z ∈ Ioo (0 : ℝ) 1 := by
      simpa only [interior_Ico] using hz
    exact (hasDerivAt_wolffEvenPowerSum hz'.1 hz'.2).hasDerivWithinAt
  · intro z hz
    have hz' : z ∈ Ioo (0 : ℝ) 1 := by
      simpa only [interior_Ico] using hz
    exact (hasDerivAt_wolffEvenPowerSumDeriv hz'.1 hz'.2).hasDerivWithinAt
  · intro z hz
    have hz' : z ∈ Ioo (0 : ℝ) 1 := by
      simpa only [interior_Ico] using hz
    exact wolffEvenPowerSumDeriv2_nonneg hp1 hp2 hz'.1 hz'.2

/-- Wolff's even power mean `((1 + sqrt z)^p + (1 - sqrt z)^p)^(2/p)`. -/
def wolffEvenPowerMean (p z : ℝ) : ℝ :=
  wolffEvenPowerSum p z ^ (2 / p)

lemma wolffEvenPowerSum_nonneg_of_mem_Ico
    {p z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    0 ≤ wolffEvenPowerSum p z := by
  have hsqrt0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg z
  have hsqrt1 : Real.sqrt z ≤ 1 := Real.sqrt_le_one.mpr hz.2.le
  unfold wolffEvenPowerSum
  exact add_nonneg
    (Real.rpow_nonneg (by linarith) p)
    (Real.rpow_nonneg (by linarith) p)

/-- For `1 ≤ p ≤ 2`, the even power mean is convex on `0 ≤ z < 1`. -/
lemma convexOn_wolffEvenPowerMean_Ico
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ConvexOn ℝ (Ico 0 1) (wolffEvenPowerMean p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hexp1 : 1 ≤ 2 / p := by
    rw [le_div_iff₀ hp0]
    linarith
  have hexp0 : 0 ≤ 2 / p := zero_le_one.trans hexp1
  have hinner := convexOn_wolffEvenPowerSum_Ico hp1 hp2
  constructor
  · exact convex_Ico 0 1
  · intro x hx y hy a b ha hb hab
    have hxy : a • x + b • y ∈ Ico (0 : ℝ) 1 :=
      hinner.1 hx hy ha hb hab
    have hinnerIneq := hinner.2 hx hy ha hb hab
    have hx0 := wolffEvenPowerSum_nonneg_of_mem_Ico (p := p) hx
    have hy0 := wolffEvenPowerSum_nonneg_of_mem_Ico (p := p) hy
    have hxy0 := wolffEvenPowerSum_nonneg_of_mem_Ico (p := p) hxy
    have hcomb0 : 0 ≤ a • wolffEvenPowerSum p x +
        b • wolffEvenPowerSum p y := by
      simp only [smul_eq_mul]
      positivity
    have hfirst := Real.monotoneOn_rpow_Ici_of_exponent_nonneg hexp0
      (mem_Ici.mpr hxy0) (mem_Ici.mpr hcomb0) hinnerIneq
    have hsecond := (convexOn_rpow hexp1).2
      (mem_Ici.mpr hx0) (mem_Ici.mpr hy0) ha hb hab
    unfold wolffEvenPowerMean
    exact hfirst.trans hsecond

/-- The derivative of `wolffEvenPowerMean p` at a point `0 < z < 1`. -/
def wolffEvenPowerMeanDeriv (p z : ℝ) : ℝ :=
  (2 / p) * wolffEvenPowerSum p z ^ (2 / p - 1) *
    wolffEvenPowerSumDeriv p z

lemma hasDerivAt_wolffEvenPowerMean
    {p z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (wolffEvenPowerMean p) (wolffEvenPowerMeanDeriv p z) z := by
  have hsum := hasDerivAt_wolffEvenPowerSum (p := p) hz0 hz1
  have hsqrt_lt : Real.sqrt z < 1 := by
    nlinarith [Real.sq_sqrt hz0.le]
  have hsumPos : 0 < wolffEvenPowerSum p z := by
    unfold wolffEvenPowerSum
    exact add_pos
      (Real.rpow_pos_of_pos (by positivity) p)
      (Real.rpow_pos_of_pos (by linarith) p)
  have hpow := hsum.rpow_const (p := 2 / p) (Or.inl hsumPos.ne')
  change HasDerivAt (wolffEvenPowerMean p) _ z at hpow
  apply hpow.congr_deriv
  unfold wolffEvenPowerMeanDeriv
  ring

/-- The supporting line at any interior point lies below Wolff's power mean. -/
lemma wolffEvenPowerMean_tangent_le
    {p z z₀ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hz : z ∈ Ico (0 : ℝ) 1) (hz₀ : z₀ ∈ Ioo (0 : ℝ) 1) :
    wolffEvenPowerMean p z₀ +
        wolffEvenPowerMeanDeriv p z₀ * (z - z₀) ≤
      wolffEvenPowerMean p z := by
  have hconvex := convexOn_wolffEvenPowerMean_Ico hp1 hp2
  have hz₀mem : z₀ ∈ Ico (0 : ℝ) 1 := ⟨hz₀.1.le, hz₀.2⟩
  have hderiv := hasDerivAt_wolffEvenPowerMean
    (p := p) hz₀.1 hz₀.2
  rcases lt_trichotomy z z₀ with hlt | heq | hgt
  · have hslope := hconvex.slope_le_of_hasDerivAt hz hz₀mem hlt hderiv
    have hmul := mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hlt.le)
    unfold slope at hmul
    simp only [vsub_eq_sub, smul_eq_mul] at hmul
    field_simp [sub_ne_zero.mpr hlt.ne] at hmul
    linarith
  · subst z
    simp
  · have hslope := hconvex.le_slope_of_hasDerivAt hz₀mem hz hgt hderiv
    have hmul := mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hgt.le)
    unfold slope at hmul
    simp only [vsub_eq_sub, smul_eq_mul] at hmul
    field_simp [sub_ne_zero.mpr hgt.ne] at hmul
    linarith

end

end Invariance.Mossel
