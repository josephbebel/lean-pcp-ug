import Invariance.MOO.PropBdd
import Boolean.Cube.Character

/-!
# One-coordinate p-biased hypercontractivity

The p-biased Friedgut junta theorem used in the Khot–Minzer–Safra (KMS) analysis of
*On Independent Sets, 2-to-2 Games and Grassmann Graphs* needs a hypercontractive estimate for a
single p-biased bit whose constant does not depend on the dimension. This file obtains it from
the affine hypercontractive estimate for centered variables on a finite probability space,
`scalarAffineHypercontractive2qReal_of_centered_finite` (module `Invariance.MOO.PropBdd`).

## Main results

* `pBiasedCenteredBool_concrete_affine_hypercontractive`: for `0 < q < 1` and `r ≥ 2`, the
  centered bit `X = 1_{b} - q` under the `q`-biased measure satisfies
  `‖a + η b X‖_r ≤ ‖a + b X‖_2` for all real `a, b`, with
  `η = √(q(1-q)) / (2√(r-1))` (`pBiasedHypercontractiveEta`).
* `pBiasedNormalizedCenteredBool_affine_hypercontractive`: the same estimate, with the same
  `η`, for the normalized coordinate `X / √(q(1-q))`, which is the singleton character of the
  p-biased Fourier basis.
-/

namespace Boolean
namespace PBiasedHypercontractivity


open Invariance.MOO
open Invariance.MOO Probability

noncomputable section

/-- The two-point p-biased mass, with `true` having mass `q`. -/
def pBiasedBoolMass (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    FiniteProbabilityMass Bool where
  weight b := if b then q else 1 - q
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr hq1
    · exact hq0
  total := by
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by
      ext b
      cases b <;> simp
    rw [huniv]
    simp

/-- The centered one-coordinate variable for the p-biased Bernoulli mass. -/
def pBiasedCenteredBool (q : ℝ) (b : Bool) : ℝ :=
  if b then 1 - q else -q

/-- The normalized centered coordinate used by the p-biased Fourier basis. -/
def pBiasedNormalizedCenteredBool (q : ℝ) (b : Bool) : ℝ :=
  pBiasedCenteredBool q b / Real.sqrt (q * (1 - q))

/-- The normalized p-biased coordinate is the singleton Fourier character. -/
lemma cubeCharacter_singleton_eq_pBiasedNormalizedCenteredBool
    {n : ℕ} (q : ℝ) (i : Fin n) (x : Fin n → Bool) :
    Boolean.MultilinearPoly.cubeCharacter n q {i} x =
      pBiasedNormalizedCenteredBool q (x i) := by
  simp only [Boolean.MultilinearPoly.cubeCharacter,
    pBiasedNormalizedCenteredBool, Finset.prod_singleton]
  cases hx : x i <;> simp [pBiasedCenteredBool]

theorem pBiasedBoolMass_avg
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Bool → ℝ) :
    (pBiasedBoolMass q hq0 hq1).avg f =
      (1 - q) * f false + q * f true := by
  unfold pBiasedBoolMass FiniteProbabilityMass.avg
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [huniv]
  simp

@[simp] theorem pBiasedCenteredBool_false (q : ℝ) :
    pBiasedCenteredBool q false = -q := by
  rfl

@[simp] theorem pBiasedCenteredBool_true (q : ℝ) :
    pBiasedCenteredBool q true = 1 - q := by
  rfl

theorem pBiasedCenteredBool_mean
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (pBiasedBoolMass q hq0 hq1).avg (pBiasedCenteredBool q) = 0 := by
  rw [pBiasedBoolMass_avg]
  simp [pBiasedCenteredBool]
  ring

theorem pBiasedCenteredBool_secondMoment
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (pBiasedBoolMass q hq0 hq1).secondMoment (pBiasedCenteredBool q) =
      q * (1 - q) := by
  unfold FiniteProbabilityMass.secondMoment
  rw [pBiasedBoolMass_avg]
  simp [pBiasedCenteredBool]
  ring

lemma abs_pBiasedCenteredBool_le_one
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    |pBiasedCenteredBool q b| ≤ 1 := by
  cases b
  · simp [pBiasedCenteredBool, abs_of_nonneg hq0]
    linarith
  · simp [pBiasedCenteredBool, abs_of_nonneg (sub_nonneg.mpr hq1)]
    linarith

theorem pBiasedCenteredBool_lpNormReal_le_one
    (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) :
    lpNormReal (pBiasedBoolMass q hq0 hq1) r (pBiasedCenteredBool q) ≤ 1 := by
  have hmoment :
      lpMomentReal (pBiasedBoolMass q hq0 hq1) r (pBiasedCenteredBool q) ≤ 1 := by
    unfold lpMomentReal
    calc
      (pBiasedBoolMass q hq0 hq1).avg
          (fun b : Bool => |pBiasedCenteredBool q b| ^ r)
          ≤ (pBiasedBoolMass q hq0 hq1).avg
              (fun _ : Bool => (1 : ℝ)) := by
        apply FiniteProbabilityMass.avg_le_of_pointwise
        intro b
        exact Real.rpow_le_one (abs_nonneg _)
          (abs_pBiasedCenteredBool_le_one q hq0 hq1 b) hr0
      _ = 1 := FiniteProbabilityMass.avg_const _ _
  have hroot :
      Real.rpow
          (lpMomentReal (pBiasedBoolMass q hq0 hq1) r
            (pBiasedCenteredBool q)) r⁻¹ ≤ Real.rpow 1 r⁻¹ :=
    Real.rpow_le_rpow
      (lpMomentReal_nonneg _ _ _)
      hmoment
      (inv_nonneg.mpr hr0)
  simpa [lpNormReal] using hroot

theorem l2Norm_pBiasedCenteredBool
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    l2Norm (pBiasedBoolMass q hq0 hq1) (pBiasedCenteredBool q) =
      Real.sqrt (q * (1 - q)) := by
  unfold l2Norm
  rw [pBiasedCenteredBool_secondMoment q hq0 hq1]

theorem pBiasedNormalizedCenteredBool_mean
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (pBiasedBoolMass q hq0.le hq1.le).avg
        (pBiasedNormalizedCenteredBool q) = 0 := by
  rw [pBiasedBoolMass_avg]
  simp [pBiasedNormalizedCenteredBool, pBiasedCenteredBool]
  have hsqrt : Real.sqrt (q * (1 - q)) ≠ 0 := by
    exact Real.sqrt_ne_zero'.mpr (mul_pos hq0 (sub_pos.mpr hq1))
  field_simp [hsqrt]
  ring

theorem pBiasedNormalizedCenteredBool_secondMoment
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (pBiasedBoolMass q hq0.le hq1.le).secondMoment
        (pBiasedNormalizedCenteredBool q) = 1 := by
  unfold FiniteProbabilityMass.secondMoment
  rw [pBiasedBoolMass_avg]
  simp [pBiasedNormalizedCenteredBool, pBiasedCenteredBool]
  have hprod : 0 ≤ q * (1 - q) :=
    (mul_pos hq0 (sub_pos.mpr hq1)).le
  have hsqrt : Real.sqrt (q * (1 - q)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos hq0 (sub_pos.mpr hq1))
  have hsq : Real.sqrt (q * (1 - q)) ^ (2 : ℕ) =
      q * (1 - q) := Real.sq_sqrt hprod
  field_simp [hsqrt]
  rw [hsq]
  ring

theorem l2Norm_pBiasedNormalizedCenteredBool
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    l2Norm (pBiasedBoolMass q hq0.le hq1.le)
        (pBiasedNormalizedCenteredBool q) = 1 := by
  unfold l2Norm
  rw [pBiasedNormalizedCenteredBool_secondMoment q hq0 hq1]
  norm_num

/--
Affine hypercontractivity of the centered p-biased bit for any `η ≥ 0` with
`η · 2√(r-1) · ‖X‖_r ≤ ‖X‖_2`, where `X = pBiasedCenteredBool q` and `r ≥ 2`: the finite-space
estimate `scalarAffineHypercontractive2qReal_of_centered_finite` applied to `X`.
-/
theorem pBiasedCenteredBool_affine_hypercontractive
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    {r eta : ℝ} (hr : 2 ≤ r) (heta0 : 0 ≤ eta)
    (heta :
      eta * (2 * Real.sqrt (r - 1) *
        lpNormReal
          (pBiasedBoolMass q hq0.le hq1.le) r (pBiasedCenteredBool q)) ≤
        l2Norm (pBiasedBoolMass q hq0.le hq1.le) (pBiasedCenteredBool q)) :
    ScalarAffineHypercontractive2qReal
      (pBiasedBoolMass q hq0.le hq1.le) r eta (pBiasedCenteredBool q) := by
  exact scalarAffineHypercontractive2qReal_of_centered_finite
    (pBiasedBoolMass q hq0.le hq1.le) (pBiasedCenteredBool q) hr
    (pBiasedCenteredBool_mean q hq0.le hq1.le) heta0 heta

/-- The contraction parameter `η = √(q(1-q)) / (2√(r-1))` for the p-biased bit at exponent `r`. -/
def pBiasedHypercontractiveEta (q r : ℝ) : ℝ :=
  Real.sqrt (q * (1 - q)) / (2 * Real.sqrt (r - 1))

lemma pBiasedHypercontractiveEta_nonneg (q r : ℝ) :
    0 ≤ pBiasedHypercontractiveEta q r := by
  unfold pBiasedHypercontractiveEta
  exact div_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/--
One-coordinate p-biased affine hypercontractivity: for `0 < q < 1` and `r ≥ 2`,
`‖a + η b X‖_r ≤ ‖a + b X‖_2` for all real `a, b`, where `X = pBiasedCenteredBool q` and
`η = pBiasedHypercontractiveEta q r`. The condition of
`pBiasedCenteredBool_affine_hypercontractive` holds because `|X| ≤ 1` gives `‖X‖_r ≤ 1` and
`‖X‖_2 = √(q(1-q))`.
-/
theorem pBiasedCenteredBool_concrete_affine_hypercontractive
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {r : ℝ} (hr : 2 ≤ r) :
    ScalarAffineHypercontractive2qReal
      (pBiasedBoolMass q hq0.le hq1.le) r
      (pBiasedHypercontractiveEta q r) (pBiasedCenteredBool q) := by
  have hq0' : 0 ≤ q := hq0.le
  have hq1' : q ≤ 1 := hq1.le
  have hLp :
      lpNormReal (pBiasedBoolMass q hq0' hq1') r (pBiasedCenteredBool q) ≤ 1 :=
    pBiasedCenteredBool_lpNormReal_le_one q r hq0' hq1' (by linarith)
  have hEta0 : 0 ≤ pBiasedHypercontractiveEta q r :=
    pBiasedHypercontractiveEta_nonneg q r
  have hScale0 : 0 ≤ 2 * Real.sqrt (r - 1) := by positivity
  have hScaled :
      2 * Real.sqrt (r - 1) *
          lpNormReal (pBiasedBoolMass q hq0' hq1') r
            (pBiasedCenteredBool q) ≤
        2 * Real.sqrt (r - 1) * 1 :=
    mul_le_mul_of_nonneg_left hLp hScale0
  have hCondition :
      pBiasedHypercontractiveEta q r *
          (2 * Real.sqrt (r - 1) *
            lpNormReal (pBiasedBoolMass q hq0' hq1') r
              (pBiasedCenteredBool q)) ≤
        Real.sqrt (q * (1 - q)) := by
    calc
      pBiasedHypercontractiveEta q r *
          (2 * Real.sqrt (r - 1) *
            lpNormReal (pBiasedBoolMass q hq0' hq1') r
              (pBiasedCenteredBool q))
          ≤ pBiasedHypercontractiveEta q r *
              (2 * Real.sqrt (r - 1) * 1) :=
        mul_le_mul_of_nonneg_left hScaled hEta0
      _ = Real.sqrt (q * (1 - q)) := by
        unfold pBiasedHypercontractiveEta
        have hsqrt : 0 < Real.sqrt (r - 1) :=
          Real.sqrt_pos.2 (by linarith)
        have hden : 2 * Real.sqrt (r - 1) ≠ 0 :=
          ne_of_gt (mul_pos (by norm_num) hsqrt)
        calc
          Real.sqrt (q * (1 - q)) / (2 * Real.sqrt (r - 1)) *
                (2 * Real.sqrt (r - 1) * 1)
              = Real.sqrt (q * (1 - q)) / (2 * Real.sqrt (r - 1)) *
                (2 * Real.sqrt (r - 1)) := by ring
          _ = Real.sqrt (q * (1 - q)) := by
            exact div_mul_cancel₀ _ hden
  apply pBiasedCenteredBool_affine_hypercontractive q hq0 hq1 hr hEta0
  rw [l2Norm_pBiasedCenteredBool q hq0' hq1']
  exact hCondition

/--
The normalized character has the same affine contraction parameter: apply the
unnormalized estimate with the scalar coefficient rescaled by the inverse
normalization.
-/
theorem pBiasedNormalizedCenteredBool_affine_hypercontractive
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    {r : ℝ} (hr : 2 ≤ r) :
    ScalarAffineHypercontractive2qReal
      (pBiasedBoolMass q hq0.le hq1.le) r
      (pBiasedHypercontractiveEta q r)
      (pBiasedNormalizedCenteredBool q) := by
  have h := pBiasedCenteredBool_concrete_affine_hypercontractive q hq0 hq1 hr
  intro a b
  have hscaled := h a (b * (Real.sqrt (q * (1 - q)))⁻¹)
  have hleft :
      (fun ω : Bool =>
        a + pBiasedHypercontractiveEta q r * b *
          pBiasedNormalizedCenteredBool q ω) =
      (fun ω : Bool =>
        a + pBiasedHypercontractiveEta q r *
          (b * (Real.sqrt (q * (1 - q)))⁻¹) *
          pBiasedCenteredBool q ω) := by
    funext ω
    dsimp [pBiasedNormalizedCenteredBool]
    ring
  have hright :
      (fun ω : Bool => a + b * pBiasedNormalizedCenteredBool q ω) =
      (fun ω : Bool =>
        a + b * (Real.sqrt (q * (1 - q)))⁻¹ *
          pBiasedCenteredBool q ω) := by
    funext ω
    dsimp [pBiasedNormalizedCenteredBool]
    ring
  rw [hleft, hright]
  exact hscaled

end
end PBiasedHypercontractivity
end Boolean
