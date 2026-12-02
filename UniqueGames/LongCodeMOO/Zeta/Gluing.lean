import UniqueGames.LongCodeMOO.Zeta.GluingData
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# `C^3` regularity of the explicit `ζ` family

This file proves that the one-sided patch `mooOneSidedZetaPatch lam` is `C^3` for `lam > 0`, by
writing down candidate first, second and third derivatives as piecewise functions and checking that
the pieces match to third order at the transition points `±lam`. Its third derivative is bounded by
`19 / lam`, so `mooExplicitZeta lam`, the sum of the patch and its reflection `x ↦ 1 - x`, is `C^3`
with third derivative at most `40 / lam`. This proves `MooExplicitZetaC3Bound`
(`mooExplicitZetaC3Bound`) and hence the smooth-approximation statement
`MooExplicitZetaSmoothApproximation` (`mooExplicitZetaSmoothApproximation`).
-/

namespace UniqueGames
section

noncomputable section

open Asymptotics Filter Real Topology

/-- The middle and right pieces of the one-sided patch: `lam² · mooSmoothPatchPoly (x / lam)` for
`x ≤ lam`, and `0` for `x > lam`. -/
def mooOneSidedMidRight (lam x : ℝ) : ℝ :=
  if x ≤ lam then lam ^ 2 * mooSmoothPatchPoly (x / lam) else 0

/-- The derivative of `mooOneSidedMidRight lam`, defined piecewise. -/
def mooOneSidedMidRightDeriv1 (lam x : ℝ) : ℝ :=
  if x ≤ lam then lam * mooSmoothPatchPolyDeriv1 (x / lam) else 0

/-- The second derivative of `mooOneSidedMidRight lam`, defined piecewise. -/
def mooOneSidedMidRightDeriv2 (lam x : ℝ) : ℝ :=
  if x ≤ lam then mooSmoothPatchPolyDeriv2 (x / lam) else 0

/-- The third derivative of `mooOneSidedMidRight lam`, defined piecewise. -/
def mooOneSidedMidRightDeriv3 (lam x : ℝ) : ℝ :=
  if x ≤ lam then (1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam) else 0

/-- The derivative of the one-sided patch `mooOneSidedZetaPatch lam`, defined piecewise: `2x` for
`x ≤ -lam`, and `mooOneSidedMidRightDeriv1 lam x` otherwise (`deriv_mooOneSidedZetaPatch`). -/
def mooOneSidedPatchDeriv1 (lam x : ℝ) : ℝ :=
  if x ≤ -lam then 2 * x else mooOneSidedMidRightDeriv1 lam x

/-- The second derivative of the one-sided patch, defined piecewise: `2` for `x ≤ -lam`, and
`mooOneSidedMidRightDeriv2 lam x` otherwise (`deriv_mooOneSidedPatchDeriv1`). -/
def mooOneSidedPatchDeriv2 (lam x : ℝ) : ℝ :=
  if x ≤ -lam then 2 else mooOneSidedMidRightDeriv2 lam x

/-- The third derivative of the one-sided patch, defined piecewise: `0` for `x ≤ -lam`, and
`mooOneSidedMidRightDeriv3 lam x` otherwise (`iteratedDeriv_three_mooOneSidedZetaPatch_eq`). -/
def mooOneSidedPatchDeriv3 (lam x : ℝ) : ℝ :=
  if x ≤ -lam then 0 else mooOneSidedMidRightDeriv3 lam x

lemma hasDerivAt_piecewise_le
    {f g : ℝ → ℝ} {a f' : ℝ}
    (hfg : f a = g a) (hf : HasDerivAt f f' a) (hg : HasDerivAt g f' a) :
    HasDerivAt (fun x : ℝ => if x ≤ a then f x else g x) f' a := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  let rL : ℝ → ℝ := fun h => f (a + h) - f a - h * f'
  let rR : ℝ → ℝ := fun h => g (a + h) - g a - h * f'
  have hsmall : (fun h : ℝ => if h ≤ 0 then rL h else rR h) =o[nhds 0] fun h => h := by
    have hL : rL =o[nhds 0] fun h => h :=
      hasDerivAt_iff_isLittleO_nhds_zero.mp hf
    have hR : rR =o[nhds 0] fun h => h :=
      hasDerivAt_iff_isLittleO_nhds_zero.mp hg
    refine Asymptotics.IsLittleO.of_bound ?_
    intro c hc
    have hL' := hL.bound (show 0 < c / 2 by positivity)
    have hR' := hR.bound (show 0 < c / 2 by positivity)
    filter_upwards [hL', hR'] with h hhL hhR
    have hhalf : (c / 2) * ‖h‖ ≤ c * ‖h‖ := by
      nlinarith [norm_nonneg h, hc]
    by_cases hs : h ≤ 0
    · simpa [rL, rR, hs] using le_trans hhL hhalf
    · simpa [rL, rR, hs] using le_trans hhR hhalf
  refine hsmall.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with h
  by_cases hs : h ≤ 0
  · have hxa : a + h ≤ a := by linarith
    simp [rL, rR, hs, hxa, hfg]
  · have hxa : ¬ a + h ≤ a := by linarith
    simp [rL, rR, hs, hxa, hfg]

lemma continuous_mooSmoothPatchPolyDeriv1 : Continuous mooSmoothPatchPolyDeriv1 := by
  unfold mooSmoothPatchPolyDeriv1
  fun_prop

lemma continuous_mooSmoothPatchPolyDeriv2 : Continuous mooSmoothPatchPolyDeriv2 := by
  unfold mooSmoothPatchPolyDeriv2
  fun_prop

lemma continuous_mooSmoothPatchPolyDeriv3 : Continuous mooSmoothPatchPolyDeriv3 := by
  unfold mooSmoothPatchPolyDeriv3
  fun_prop

lemma hasDerivAt_comp_div_const
    {f : ℝ → ℝ} {f' x lam : ℝ}
    (hf : HasDerivAt f f' (x / lam)) :
    HasDerivAt (fun y : ℝ => f (y / lam)) (f' * (1 / lam)) x := by
  have hraw : HasDerivAt (f ∘ fun y : ℝ => y / lam) (f' * (1 / lam)) x := by
    simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc] using
      hf.comp x ((hasDerivAt_id x).div_const lam)
  simpa [Function.comp_def] using hraw

lemma continuous_comp_div_const {f : ℝ → ℝ} (hf : Continuous f) (lam : ℝ) :
    Continuous (fun x : ℝ => f (x / lam)) :=
  hf.comp (continuous_id.div_const lam)

lemma hasDerivAt_mooScaledPatch
    {lam x : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam))
      (lam * mooSmoothPatchPolyDeriv1 (x / lam)) x := by
  have hmul :=
    (hasDerivAt_comp_div_const
      (lam := lam) (x := x) (f := mooSmoothPatchPoly)
      (f' := mooSmoothPatchPolyDeriv1 (x / lam))
      (hasDerivAt_mooSmoothPatchPoly (x / lam))).const_mul (lam ^ 2)
  have hcancel : lam * lam⁻¹ = 1 :=
    mul_inv_cancel₀ hlam.ne'
  have hderiv :
      (lam ^ 2) * (mooSmoothPatchPolyDeriv1 (x / lam) * lam⁻¹) =
        lam * mooSmoothPatchPolyDeriv1 (x / lam) := by
    calc
      (lam ^ 2) * (mooSmoothPatchPolyDeriv1 (x / lam) * lam⁻¹)
          = mooSmoothPatchPolyDeriv1 (x / lam) * (lam * (lam * lam⁻¹)) := by
            ring
      _ = mooSmoothPatchPolyDeriv1 (x / lam) * (lam * 1) := by rw [hcancel]
      _ = lam * mooSmoothPatchPolyDeriv1 (x / lam) := by ring
  simpa [hderiv] using hmul

lemma hasDerivAt_mooScaledPatchDeriv1
    {lam x : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun y : ℝ => lam * mooSmoothPatchPolyDeriv1 (y / lam))
      (mooSmoothPatchPolyDeriv2 (x / lam)) x := by
  have hmul :=
    (hasDerivAt_comp_div_const
      (lam := lam) (x := x) (f := mooSmoothPatchPolyDeriv1)
      (f' := mooSmoothPatchPolyDeriv2 (x / lam))
      (hasDerivAt_mooSmoothPatchPolyDeriv1 (x / lam))).const_mul lam
  have hcancel : lam * lam⁻¹ = 1 :=
    mul_inv_cancel₀ hlam.ne'
  have hderiv :
      lam * (mooSmoothPatchPolyDeriv2 (x / lam) * lam⁻¹) =
        mooSmoothPatchPolyDeriv2 (x / lam) := by
    calc
      lam * (mooSmoothPatchPolyDeriv2 (x / lam) * lam⁻¹)
          = mooSmoothPatchPolyDeriv2 (x / lam) * (lam * lam⁻¹) := by
            ring
      _ = mooSmoothPatchPolyDeriv2 (x / lam) := by rw [hcancel]; ring
  simpa [hderiv] using hmul

lemma hasDerivAt_mooScaledPatchDeriv2
    {lam x : ℝ} :
    HasDerivAt (fun y : ℝ => mooSmoothPatchPolyDeriv2 (y / lam))
      ((1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam)) x := by
  simpa [mul_comm] using
    hasDerivAt_comp_div_const
      (lam := lam) (x := x) (f := mooSmoothPatchPolyDeriv2)
      (f' := mooSmoothPatchPolyDeriv3 (x / lam))
      (hasDerivAt_mooSmoothPatchPolyDeriv2 (x / lam))

lemma continuous_mooOneSidedMidRight
    {lam : ℝ} (hlam : 0 < lam) : Continuous (mooOneSidedMidRight lam) := by
  have hleft : Continuous (fun x : ℝ => lam ^ 2 * mooSmoothPatchPoly (x / lam)) := by
    exact continuous_const.mul
      (continuous_comp_div_const contDiff_mooSmoothPatchPoly.continuous lam)
  have hpiece :
      mooOneSidedMidRight lam =
        (Set.Iic lam).piecewise
          (fun x : ℝ => lam ^ 2 * mooSmoothPatchPoly (x / lam))
          (fun _ : ℝ => 0) := by
    funext x
    by_cases hx : x ≤ lam
    · simp [mooOneSidedMidRight, Set.piecewise, hx]
    · simp [mooOneSidedMidRight, Set.piecewise, hx]
  rw [hpiece]
  exact Continuous.piecewise
    (s := Set.Iic lam)
    (f := fun x : ℝ => lam ^ 2 * mooSmoothPatchPoly (x / lam))
    (g := fun _ : ℝ => 0)
    (by
      intro x hx
      have hx' : x = lam := by
        simpa using frontier_Iic_subset lam hx
      subst x
      exact mooScaledPatch_value_pos_lambda hlam)
    hleft continuous_const

lemma continuous_mooOneSidedMidRightDeriv1
    {lam : ℝ} (hlam : 0 < lam) : Continuous (mooOneSidedMidRightDeriv1 lam) := by
  have hleft : Continuous (fun x : ℝ => lam * mooSmoothPatchPolyDeriv1 (x / lam)) := by
    exact continuous_const.mul
      (continuous_comp_div_const continuous_mooSmoothPatchPolyDeriv1 lam)
  have hpiece :
      mooOneSidedMidRightDeriv1 lam =
        (Set.Iic lam).piecewise
          (fun x : ℝ => lam * mooSmoothPatchPolyDeriv1 (x / lam))
          (fun _ : ℝ => 0) := by
    funext x
    by_cases hx : x ≤ lam
    · simp [mooOneSidedMidRightDeriv1, Set.piecewise, hx]
    · simp [mooOneSidedMidRightDeriv1, Set.piecewise, hx]
  rw [hpiece]
  exact Continuous.piecewise
    (s := Set.Iic lam)
    (f := fun x : ℝ => lam * mooSmoothPatchPolyDeriv1 (x / lam))
    (g := fun _ : ℝ => 0)
    (by
      intro x hx
      have hx' : x = lam := by
        simpa using frontier_Iic_subset lam hx
      subst x
      exact mooScaledPatch_deriv1_pos_lambda hlam)
    hleft continuous_const

lemma continuous_mooOneSidedMidRightDeriv2
    {lam : ℝ} (hlam : 0 < lam) : Continuous (mooOneSidedMidRightDeriv2 lam) := by
  have hleft : Continuous (fun x : ℝ => mooSmoothPatchPolyDeriv2 (x / lam)) := by
    exact continuous_comp_div_const continuous_mooSmoothPatchPolyDeriv2 lam
  have hpiece :
      mooOneSidedMidRightDeriv2 lam =
        (Set.Iic lam).piecewise
          (fun x : ℝ => mooSmoothPatchPolyDeriv2 (x / lam))
          (fun _ : ℝ => 0) := by
    funext x
    by_cases hx : x ≤ lam
    · simp [mooOneSidedMidRightDeriv2, Set.piecewise, hx]
    · simp [mooOneSidedMidRightDeriv2, Set.piecewise, hx]
  rw [hpiece]
  exact Continuous.piecewise
    (s := Set.Iic lam)
    (f := fun x : ℝ => mooSmoothPatchPolyDeriv2 (x / lam))
    (g := fun _ : ℝ => 0)
    (by
      intro x hx
      have hx' : x = lam := by
        simpa using frontier_Iic_subset lam hx
      subst x
      exact mooScaledPatch_deriv2_pos_lambda hlam)
    hleft continuous_const

lemma continuous_mooOneSidedMidRightDeriv3
    {lam : ℝ} (hlam : 0 < lam) : Continuous (mooOneSidedMidRightDeriv3 lam) := by
  have hleft : Continuous (fun x : ℝ => (1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam)) := by
    exact continuous_const.mul
      (continuous_comp_div_const continuous_mooSmoothPatchPolyDeriv3 lam)
  have hpiece :
      mooOneSidedMidRightDeriv3 lam =
        (Set.Iic lam).piecewise
          (fun x : ℝ => (1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam))
          (fun _ : ℝ => 0) := by
    funext x
    by_cases hx : x ≤ lam
    · simp [mooOneSidedMidRightDeriv3, Set.piecewise, hx, one_div]
    · simp [mooOneSidedMidRightDeriv3, Set.piecewise, hx]
  rw [hpiece]
  exact Continuous.piecewise
    (s := Set.Iic lam)
    (f := fun x : ℝ => (1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam))
    (g := fun _ : ℝ => 0)
    (by
      intro x hx
      have hx' : x = lam := by
        simpa using frontier_Iic_subset lam hx
      subst x
      exact mooScaledPatch_deriv3_pos_lambda hlam)
    hleft continuous_const

lemma hasDerivAt_mooOneSidedMidRight
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (mooOneSidedMidRight lam) (mooOneSidedMidRightDeriv1 lam x) x := by
  by_cases hxlt : x < lam
  · have hEq :
        mooOneSidedMidRight lam =ᶠ[nhds x] fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hxlt] with y hy
      have hylt : y < lam := by
        simpa using hy
      simp [mooOneSidedMidRight, le_of_lt hylt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedMidRightDeriv1, le_of_lt hxlt] using
      hasDerivAt_mooScaledPatch (lam := lam) (x := x) hlam
  by_cases hxgt : lam < x
  · have hEq : mooOneSidedMidRight lam =ᶠ[nhds x] fun _ : ℝ => 0 := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hxgt] with y hy
      have hygt : lam < y := by
        simpa using hy
      simp [mooOneSidedMidRight, not_le.mpr hygt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedMidRightDeriv1, not_le.mpr hxgt] using
      (show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x by
        simpa using hasDerivAt_const x (c := (0 : ℝ)))
  have hx : x = lam := by linarith
  subst x
  have hleft' : HasDerivAt (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam))
      (mooOneSidedMidRightDeriv1 lam lam) lam := by
    simpa [mooOneSidedMidRightDeriv1, le_rfl] using
      hasDerivAt_mooScaledPatch (lam := lam) (x := lam) hlam
  have hright : HasDerivAt (fun _ : ℝ => 0) (mooOneSidedMidRightDeriv1 lam lam) lam := by
    simpa [mooOneSidedMidRightDeriv1, le_rfl, mooScaledPatch_deriv1_pos_lambda hlam] using
      (show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 lam by
        simpa using hasDerivAt_const lam (c := (0 : ℝ)))
  have hpiece :
      mooOneSidedMidRight lam =
        (fun x : ℝ => if x ≤ lam then lam ^ 2 * mooSmoothPatchPoly (x / lam) else 0) := by
    funext x
    by_cases hx : x ≤ lam
    · simp [mooOneSidedMidRight, hx]
    · simp [mooOneSidedMidRight, hx]
  rw [hpiece]
  exact hasDerivAt_piecewise_le
    (hfg := mooScaledPatch_matches_right_value_pos_lambda hlam)
    hleft' hright

lemma hasDerivAt_mooOneSidedMidRightDeriv1
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (mooOneSidedMidRightDeriv1 lam) (mooOneSidedMidRightDeriv2 lam x) x := by
  by_cases hxlt : x < lam
  · have hEq :
        mooOneSidedMidRightDeriv1 lam =ᶠ[nhds x] fun y : ℝ => lam * mooSmoothPatchPolyDeriv1 (y / lam) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hxlt] with y hy
      have hylt : y < lam := by
        simpa using hy
      simp [mooOneSidedMidRightDeriv1, le_of_lt hylt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedMidRightDeriv2, le_of_lt hxlt] using
      hasDerivAt_mooScaledPatchDeriv1 (lam := lam) (x := x) hlam
  by_cases hxgt : lam < x
  · have hEq : mooOneSidedMidRightDeriv1 lam =ᶠ[nhds x] fun _ : ℝ => 0 := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hxgt] with y hy
      have hygt : lam < y := by
        simpa using hy
      simp [mooOneSidedMidRightDeriv1, not_le.mpr hygt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedMidRightDeriv2, not_le.mpr hxgt] using
      (show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x by
        simpa using hasDerivAt_const x (c := (0 : ℝ)))
  have hx : x = lam := by linarith
  subst x
  have hleft : HasDerivAt (fun y : ℝ => lam * mooSmoothPatchPolyDeriv1 (y / lam))
      (mooOneSidedMidRightDeriv2 lam lam) lam := by
    simpa [mooOneSidedMidRightDeriv2, le_rfl] using
      hasDerivAt_mooScaledPatchDeriv1 (lam := lam) (x := lam) hlam
  have hright : HasDerivAt (fun _ : ℝ => 0) (mooOneSidedMidRightDeriv2 lam lam) lam := by
    simpa [mooOneSidedMidRightDeriv2, le_rfl, mooScaledPatch_deriv2_pos_lambda hlam] using
      (show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 lam by
        simpa using hasDerivAt_const lam (c := (0 : ℝ)))
  have hpiece :
      mooOneSidedMidRightDeriv1 lam =
        (fun x : ℝ => if x ≤ lam then lam * mooSmoothPatchPolyDeriv1 (x / lam) else 0) := by
    funext x
    by_cases hx : x ≤ lam
    · simp [mooOneSidedMidRightDeriv1, hx]
    · simp [mooOneSidedMidRightDeriv1, hx]
  rw [hpiece]
  exact hasDerivAt_piecewise_le
    (hfg := mooScaledPatch_deriv1_pos_lambda hlam)
    hleft hright

lemma hasDerivAt_mooOneSidedMidRightDeriv2
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (mooOneSidedMidRightDeriv2 lam) (mooOneSidedMidRightDeriv3 lam x) x := by
  by_cases hxlt : x < lam
  · have hEq :
        mooOneSidedMidRightDeriv2 lam =ᶠ[nhds x] fun y : ℝ => mooSmoothPatchPolyDeriv2 (y / lam) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hxlt] with y hy
      have hylt : y < lam := by
        simpa using hy
      simp [mooOneSidedMidRightDeriv2, le_of_lt hylt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedMidRightDeriv3, le_of_lt hxlt] using
      hasDerivAt_mooScaledPatchDeriv2 (lam := lam) (x := x)
  by_cases hxgt : lam < x
  · have hEq : mooOneSidedMidRightDeriv2 lam =ᶠ[nhds x] fun _ : ℝ => 0 := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hxgt] with y hy
      have hygt : lam < y := by
        simpa using hy
      simp [mooOneSidedMidRightDeriv2, not_le.mpr hygt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedMidRightDeriv3, not_le.mpr hxgt] using
      (show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x by
        simpa using hasDerivAt_const x (c := (0 : ℝ)))
  have hx : x = lam := by linarith
  subst x
  have hleft : HasDerivAt (fun y : ℝ => mooSmoothPatchPolyDeriv2 (y / lam))
      (mooOneSidedMidRightDeriv3 lam lam) lam := by
    simpa [mooOneSidedMidRightDeriv3, le_rfl] using
      hasDerivAt_mooScaledPatchDeriv2 (lam := lam) (x := lam)
  have hright : HasDerivAt (fun _ : ℝ => 0) (mooOneSidedMidRightDeriv3 lam lam) lam := by
    have hval : mooOneSidedMidRightDeriv3 lam lam = 0 := by
      simpa [mooOneSidedMidRightDeriv3, le_rfl, one_div] using
        mooScaledPatch_deriv3_pos_lambda (lam := lam) hlam
    simpa [hval] using
      (show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 lam by
        simpa using hasDerivAt_const lam (c := (0 : ℝ)))
  have hpiece :
      mooOneSidedMidRightDeriv2 lam =
        (fun x : ℝ => if x ≤ lam then mooSmoothPatchPolyDeriv2 (x / lam) else 0) := by
    funext x
    by_cases hx : x ≤ lam
    · simp [mooOneSidedMidRightDeriv2, hx]
    · simp [mooOneSidedMidRightDeriv2, hx]
  rw [hpiece]
  exact hasDerivAt_piecewise_le
    (hfg := mooScaledPatch_deriv2_pos_lambda hlam)
    hleft hright

lemma continuous_mooOneSidedPatchDeriv3
    {lam : ℝ} (hlam : 0 < lam) : Continuous (mooOneSidedPatchDeriv3 lam) := by
  have hpiece :
      mooOneSidedPatchDeriv3 lam =
        (Set.Iic (-lam)).piecewise (fun _ : ℝ => 0) (mooOneSidedMidRightDeriv3 lam) := by
    funext x
    by_cases hx : x ≤ -lam
    · simp [mooOneSidedPatchDeriv3, Set.piecewise, hx]
    · simp [mooOneSidedPatchDeriv3, Set.piecewise, hx]
  rw [hpiece]
  exact Continuous.piecewise
    (s := Set.Iic (-lam))
    (f := fun _ : ℝ => 0)
    (g := mooOneSidedMidRightDeriv3 lam)
    (by
      intro x hx
      have hx' : x = -lam := by
        simpa using frontier_Iic_subset (-lam) hx
      subst x
      have hle : -lam ≤ lam := by linarith
      simpa [mooOneSidedMidRightDeriv3, hle, one_div] using
        (mooScaledPatch_deriv3_neg_lambda (lam := lam) hlam).symm)
    continuous_const
    (continuous_mooOneSidedMidRightDeriv3 hlam)

lemma hasDerivAt_mooOneSidedZetaPatch
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (mooOneSidedZetaPatch lam) (mooOneSidedPatchDeriv1 lam x) x := by
  by_cases hxlt : x < -lam
  · have hEq : mooOneSidedZetaPatch lam =ᶠ[nhds x] fun y : ℝ => y ^ 2 := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hxlt] with y hy
      have hylt : y < -lam := Set.mem_Iio.mp hy
      simp [mooOneSidedZetaPatch, le_of_lt hylt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedPatchDeriv1, le_of_lt hxlt] using
      (show HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x by simpa using hasDerivAt_pow 2 x)
  by_cases hxgt : -lam < x
  · have hEq : mooOneSidedZetaPatch lam =ᶠ[nhds x] mooOneSidedMidRight lam := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hxgt] with y hy
      have hygt : -lam < y := Set.mem_Ioi.mp hy
      simp [mooOneSidedZetaPatch, not_le.mpr hygt, mooOneSidedMidRight]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedPatchDeriv1, not_le.mpr hxgt] using
      hasDerivAt_mooOneSidedMidRight hlam x
  have hx : x = -lam := by linarith
  subst x
  have hleft : HasDerivAt (fun y : ℝ => y ^ 2) (mooOneSidedPatchDeriv1 lam (-lam)) (-lam) := by
    simpa [mooOneSidedPatchDeriv1, le_rfl] using
      (show HasDerivAt (fun y : ℝ => y ^ 2) (2 * (-lam)) (-lam) by
        simpa using hasDerivAt_pow 2 (-lam))
  have hright : HasDerivAt (mooOneSidedMidRight lam) (mooOneSidedPatchDeriv1 lam (-lam)) (-lam) := by
    have hle : -lam ≤ lam := by linarith
    have hmid : mooOneSidedMidRightDeriv1 lam (-lam) = -2 * lam := by
      simpa [mooOneSidedMidRightDeriv1, hle] using mooScaledPatch_deriv1_neg_lambda (lam := lam) hlam
    have hEq :
        mooOneSidedPatchDeriv1 lam (-lam) = mooOneSidedMidRightDeriv1 lam (-lam) := by
      calc
        mooOneSidedPatchDeriv1 lam (-lam) = (2 : ℝ) * (-lam) := by
          simp [mooOneSidedPatchDeriv1]
        _ = -2 * lam := by ring
        _ = mooOneSidedMidRightDeriv1 lam (-lam) := by simpa using hmid.symm
    simpa [hEq] using hasDerivAt_mooOneSidedMidRight hlam (-lam)
  have hpiece :
      mooOneSidedZetaPatch lam =
        (fun x : ℝ => if x ≤ -lam then x ^ 2 else mooOneSidedMidRight lam x) := by
    funext x
    by_cases hx : x ≤ -lam
    · simp [mooOneSidedZetaPatch, hx]
    · simp [mooOneSidedZetaPatch, mooOneSidedMidRight, hx]
  rw [hpiece]
  exact hasDerivAt_piecewise_le
    (hfg := by
      have hle : -lam ≤ lam := by linarith
      simpa [mooOneSidedMidRight, hle] using
        (mooScaledPatch_matches_left_value_neg_lambda (lam := lam) hlam).symm)
    hleft hright

lemma hasDerivAt_mooOneSidedPatchDeriv1
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (mooOneSidedPatchDeriv1 lam) (mooOneSidedPatchDeriv2 lam x) x := by
  by_cases hxlt : x < -lam
  · have hEq : mooOneSidedPatchDeriv1 lam =ᶠ[nhds x] fun y : ℝ => 2 * y := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hxlt] with y hy
      have hylt : y < -lam := Set.mem_Iio.mp hy
      simp [mooOneSidedPatchDeriv1, le_of_lt hylt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedPatchDeriv2, le_of_lt hxlt] using
      (show HasDerivAt (fun y : ℝ => (2 : ℝ) * y) 2 x by
        simpa [two_mul] using (hasDerivAt_id x).const_mul (2 : ℝ))
  by_cases hxgt : -lam < x
  · have hEq : mooOneSidedPatchDeriv1 lam =ᶠ[nhds x] mooOneSidedMidRightDeriv1 lam := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hxgt] with y hy
      have hygt : -lam < y := Set.mem_Ioi.mp hy
      simp [mooOneSidedPatchDeriv1, not_le.mpr hygt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedPatchDeriv2, not_le.mpr hxgt] using
      hasDerivAt_mooOneSidedMidRightDeriv1 hlam x
  have hx : x = -lam := by linarith
  subst x
  have hleft : HasDerivAt (fun y : ℝ => 2 * y) (mooOneSidedPatchDeriv2 lam (-lam)) (-lam) := by
    simpa [mooOneSidedPatchDeriv2, le_rfl] using
      (show HasDerivAt (fun y : ℝ => (2 : ℝ) * y) 2 (-lam) by
        simpa [two_mul] using (hasDerivAt_id (-lam)).const_mul (2 : ℝ))
  have hright : HasDerivAt (mooOneSidedMidRightDeriv1 lam) (mooOneSidedPatchDeriv2 lam (-lam)) (-lam) := by
    have hle : -lam ≤ lam := by linarith
    have hmid : mooOneSidedMidRightDeriv2 lam (-lam) = (2 : ℝ) := by
      simpa [mooOneSidedMidRightDeriv2, hle] using mooScaledPatch_deriv2_neg_lambda (lam := lam) hlam
    have hEq :
        mooOneSidedPatchDeriv2 lam (-lam) = mooOneSidedMidRightDeriv2 lam (-lam) := by
      calc
        mooOneSidedPatchDeriv2 lam (-lam) = (2 : ℝ) := by
          simp [mooOneSidedPatchDeriv2]
        _ = mooOneSidedMidRightDeriv2 lam (-lam) := by simpa using hmid.symm
    simpa [hEq] using hasDerivAt_mooOneSidedMidRightDeriv1 hlam (-lam)
  have hpiece :
      mooOneSidedPatchDeriv1 lam =
        (fun x : ℝ => if x ≤ -lam then 2 * x else mooOneSidedMidRightDeriv1 lam x) := by
    funext x
    by_cases hx : x ≤ -lam
    · simp [mooOneSidedPatchDeriv1, hx]
    · simp [mooOneSidedPatchDeriv1, hx]
  rw [hpiece]
  exact hasDerivAt_piecewise_le
    (hfg := by
      have hle : -lam ≤ lam := by linarith
      have hmid : mooOneSidedMidRightDeriv1 lam (-lam) = -2 * lam := by
        simpa [mooOneSidedMidRightDeriv1, hle] using
          mooScaledPatch_deriv1_neg_lambda (lam := lam) hlam
      calc
        (2 : ℝ) * (-lam) = -2 * lam := by ring
        _ = mooOneSidedMidRightDeriv1 lam (-lam) := by simpa using hmid.symm)
    hleft hright

lemma hasDerivAt_mooOneSidedPatchDeriv2
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (mooOneSidedPatchDeriv2 lam) (mooOneSidedPatchDeriv3 lam x) x := by
  by_cases hxlt : x < -lam
  · have hEq : mooOneSidedPatchDeriv2 lam =ᶠ[nhds x] fun _ : ℝ => (2 : ℝ) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hxlt] with y hy
      have hylt : y < -lam := Set.mem_Iio.mp hy
      simp [mooOneSidedPatchDeriv2, le_of_lt hylt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedPatchDeriv3, le_of_lt hxlt] using
      (show HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 x by
        simpa using hasDerivAt_const x (c := (2 : ℝ)))
  by_cases hxgt : -lam < x
  · have hEq : mooOneSidedPatchDeriv2 lam =ᶠ[nhds x] mooOneSidedMidRightDeriv2 lam := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hxgt] with y hy
      have hygt : -lam < y := Set.mem_Ioi.mp hy
      simp [mooOneSidedPatchDeriv2, not_le.mpr hygt]
    refine (Filter.EventuallyEq.hasDerivAt_iff hEq).2 ?_
    simpa [mooOneSidedPatchDeriv3, not_le.mpr hxgt] using
      hasDerivAt_mooOneSidedMidRightDeriv2 hlam x
  have hx : x = -lam := by linarith
  subst x
  have hleft : HasDerivAt (fun _ : ℝ => (2 : ℝ)) (mooOneSidedPatchDeriv3 lam (-lam)) (-lam) := by
    simpa [mooOneSidedPatchDeriv3, le_rfl] using
      (show HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 (-lam) by
        simpa using hasDerivAt_const (-lam) (c := (2 : ℝ)))
  have hright : HasDerivAt (mooOneSidedMidRightDeriv2 lam) (mooOneSidedPatchDeriv3 lam (-lam)) (-lam) := by
    have hle : -lam ≤ lam := by linarith
    have hmid : mooOneSidedMidRightDeriv3 lam (-lam) = (0 : ℝ) := by
      simpa [mooOneSidedMidRightDeriv3, hle, one_div] using
        mooScaledPatch_deriv3_neg_lambda (lam := lam) hlam
    have hEq :
        mooOneSidedPatchDeriv3 lam (-lam) = mooOneSidedMidRightDeriv3 lam (-lam) := by
      calc
        mooOneSidedPatchDeriv3 lam (-lam) = (0 : ℝ) := by
          simp [mooOneSidedPatchDeriv3]
        _ = mooOneSidedMidRightDeriv3 lam (-lam) := by simpa using hmid.symm
    simpa [hEq] using hasDerivAt_mooOneSidedMidRightDeriv2 hlam (-lam)
  have hpiece :
      mooOneSidedPatchDeriv2 lam =
        (fun x : ℝ => if x ≤ -lam then 2 else mooOneSidedMidRightDeriv2 lam x) := by
    funext x
    by_cases hx : x ≤ -lam
    · simp [mooOneSidedPatchDeriv2, hx]
    · simp [mooOneSidedPatchDeriv2, hx]
  rw [hpiece]
  exact hasDerivAt_piecewise_le
    (hfg := by
      have hle : -lam ≤ lam := by linarith
      have hmid : mooOneSidedMidRightDeriv2 lam (-lam) = (2 : ℝ) := by
        simpa [mooOneSidedMidRightDeriv2, hle] using
          mooScaledPatch_deriv2_neg_lambda (lam := lam) hlam
      simpa using hmid.symm)
    hleft hright

lemma deriv_mooOneSidedZetaPatch
    {lam : ℝ} (hlam : 0 < lam) :
    deriv (mooOneSidedZetaPatch lam) = mooOneSidedPatchDeriv1 lam := by
  funext x
  exact (hasDerivAt_mooOneSidedZetaPatch hlam x).deriv

lemma deriv_mooOneSidedPatchDeriv1
    {lam : ℝ} (hlam : 0 < lam) :
    deriv (mooOneSidedPatchDeriv1 lam) = mooOneSidedPatchDeriv2 lam := by
  funext x
  exact (hasDerivAt_mooOneSidedPatchDeriv1 hlam x).deriv

lemma deriv_mooOneSidedPatchDeriv2
    {lam : ℝ} (hlam : 0 < lam) :
    deriv (mooOneSidedPatchDeriv2 lam) = mooOneSidedPatchDeriv3 lam := by
  funext x
  exact (hasDerivAt_mooOneSidedPatchDeriv2 hlam x).deriv

lemma contDiff_mooOneSidedPatchDeriv2
    {lam : ℝ} (hlam : 0 < lam) : ContDiff ℝ 1 (mooOneSidedPatchDeriv2 lam) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨?_, ?_⟩
  intro x
  exact (hasDerivAt_mooOneSidedPatchDeriv2 hlam x).differentiableAt
  simpa [deriv_mooOneSidedPatchDeriv2 hlam] using continuous_mooOneSidedPatchDeriv3 hlam

lemma contDiff_mooOneSidedPatchDeriv1
    {lam : ℝ} (hlam : 0 < lam) : ContDiff ℝ 2 (mooOneSidedPatchDeriv1 lam) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (hasDerivAt_mooOneSidedPatchDeriv1 hlam x).differentiableAt
  · intro htop
    cases htop
  · simpa [deriv_mooOneSidedPatchDeriv1 hlam] using contDiff_mooOneSidedPatchDeriv2 hlam

/-- The one-sided patch `mooOneSidedZetaPatch lam` is `C^3` for `lam > 0`. -/
theorem contDiff_mooOneSidedZetaPatch
    {lam : ℝ} (hlam : 0 < lam) : ContDiff ℝ 3 (mooOneSidedZetaPatch lam) := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (hasDerivAt_mooOneSidedZetaPatch hlam x).differentiableAt
  · intro htop
    cases htop
  · simpa [deriv_mooOneSidedZetaPatch hlam] using contDiff_mooOneSidedPatchDeriv1 hlam

lemma iteratedDeriv_three_mooOneSidedZetaPatch_eq
    {lam x : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 3 (mooOneSidedZetaPatch lam) x = mooOneSidedPatchDeriv3 lam x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
  simp [deriv_mooOneSidedZetaPatch hlam, deriv_mooOneSidedPatchDeriv1 hlam,
    deriv_mooOneSidedPatchDeriv2 hlam]

lemma abs_iteratedDeriv_three_mooOneSidedZetaPatch_le_nineteen_div_lambda
    {lam x : ℝ} (hlam : 0 < lam) :
    |iteratedDeriv 3 (mooOneSidedZetaPatch lam) x| ≤ 19 / lam := by
  rw [iteratedDeriv_three_mooOneSidedZetaPatch_eq hlam]
  have hnonneg : 0 ≤ 19 / lam := by
    positivity
  by_cases hleft : x ≤ -lam
  · simpa [mooOneSidedPatchDeriv3, hleft] using hnonneg
  · by_cases hmid : x ≤ lam
    · have habs : |x| ≤ lam := by
        rw [abs_le]
        constructor <;> linarith
      have hlt : |(1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam)| < 19 / lam :=
        abs_scaled_mooSmoothPatchPolyDeriv3_lt_nineteen_div_lambda hlam habs
      have hxmid : mooOneSidedPatchDeriv3 lam x = (1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam) := by
        simp [mooOneSidedPatchDeriv3, hleft, mooOneSidedMidRightDeriv3, hmid]
      rw [hxmid]
      exact le_of_lt hlt
    · simpa [mooOneSidedPatchDeriv3, hleft, mooOneSidedMidRightDeriv3, hmid] using hnonneg

/-- Proof of `MooExplicitZetaC3Bound`: for `lam > 0`, `mooExplicitZeta lam` is `C^3` and its third
derivative is at most `2 · 19 / lam ≤ 40 / lam` in absolute value. -/
theorem MooExplicitZetaC3Bound.proof : MooExplicitZetaC3Bound := by
  intro lam hlam
  refine ⟨?_, ?_⟩
  · have hone : ContDiff ℝ 3 (mooOneSidedZetaPatch lam) := contDiff_mooOneSidedZetaPatch hlam
    have hreflect : ContDiff ℝ 3 (fun z : ℝ => mooOneSidedZetaPatch lam (1 - z)) := by
      change ContDiff ℝ 3 (mooOneSidedZetaPatch lam ∘ fun z : ℝ => 1 - z)
      exact hone.comp (contDiff_const.sub contDiff_id)
    have hsum :
        mooExplicitZeta lam =
          mooOneSidedZetaPatch lam + fun z : ℝ => mooOneSidedZetaPatch lam (1 - z) := by
      funext z
      rfl
    rw [hsum]
    exact hone.add hreflect
  · intro x
    have hone : ContDiff ℝ 3 (mooOneSidedZetaPatch lam) := contDiff_mooOneSidedZetaPatch hlam
    have hreflect : ContDiff ℝ 3 (fun z : ℝ => mooOneSidedZetaPatch lam (1 - z)) := by
      change ContDiff ℝ 3 (mooOneSidedZetaPatch lam ∘ fun z : ℝ => 1 - z)
      exact hone.comp (contDiff_const.sub contDiff_id)
    have hsum :
        mooExplicitZeta lam =
          mooOneSidedZetaPatch lam + fun z : ℝ => mooOneSidedZetaPatch lam (1 - z) := by
      funext z
      rfl
    have hreflect_eq :
        iteratedDeriv 3 (fun z : ℝ => mooOneSidedZetaPatch lam (1 - z)) x =
          -iteratedDeriv 3 (mooOneSidedZetaPatch lam) (1 - x) := by
      have htmp :=
        congrFun
          (iteratedDeriv_comp_const_sub (𝕜 := ℝ) (n := 3) (f := mooOneSidedZetaPatch lam) 1) x
      rw [show ((-1 : ℝ) ^ 3) = (-1 : ℝ) by norm_num, smul_eq_mul] at htmp
      simpa [sub_eq_add_neg] using htmp
    calc
      |iteratedDeriv 3 (mooExplicitZeta lam) x|
        = |iteratedDeriv 3
            (mooOneSidedZetaPatch lam + fun z : ℝ => mooOneSidedZetaPatch lam (1 - z)) x| := by
              rw [hsum]
      _ = |iteratedDeriv 3 (mooOneSidedZetaPatch lam) x
            + iteratedDeriv 3 (fun z : ℝ => mooOneSidedZetaPatch lam (1 - z)) x| := by
              exact congrArg abs
                (iteratedDeriv_add (n := 3) hone.contDiffAt hreflect.contDiffAt)
      _ ≤ |iteratedDeriv 3 (mooOneSidedZetaPatch lam) x|
            + |iteratedDeriv 3 (fun z : ℝ => mooOneSidedZetaPatch lam (1 - z)) x| := by
              exact abs_add_le _ _
      _ = |iteratedDeriv 3 (mooOneSidedZetaPatch lam) x|
            + |iteratedDeriv 3 (mooOneSidedZetaPatch lam) (1 - x)| := by
              rw [hreflect_eq, abs_neg]
      _ ≤ 19 / lam + 19 / lam := by
            gcongr
            · exact abs_iteratedDeriv_three_mooOneSidedZetaPatch_le_nineteen_div_lambda hlam
            · exact abs_iteratedDeriv_three_mooOneSidedZetaPatch_le_nineteen_div_lambda hlam
      _ = 38 / lam := by ring
      _ ≤ 40 / lam := by
            have hnum : (38 : ℝ) ≤ 40 := by norm_num
            exact div_le_div_of_nonneg_right hnum (le_of_lt hlam)

/-- `MooExplicitZetaC3Bound` holds. -/
theorem mooExplicitZetaC3Bound : MooExplicitZetaC3Bound :=
  MooExplicitZetaC3Bound.proof

/-- `MooExplicitZetaSmoothApproximation` holds: the explicit family is `C^3` with third derivative
at most `40 / lam` and approximates `dist(·, [0, 1])²` within `6 lam²`. -/
theorem mooExplicitZetaSmoothApproximation : MooExplicitZetaSmoothApproximation :=
  mooExplicitZetaSmoothApproximation_of_c3Bound mooExplicitZetaC3Bound
