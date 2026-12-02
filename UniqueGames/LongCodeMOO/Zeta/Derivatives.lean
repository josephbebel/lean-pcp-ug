import UniqueGames.LongCodeMOO.Zeta.Explicit
import Boolean.Polynomial.LindebergSwapProduct

/-!
# Derivatives of the one-sided `zeta` patch

The one-sided patch `mooOneSidedZetaPatch lam` equals `x²` for `x < -lam`, the rescaled polynomial
`lam² · mooSmoothPatchPoly (x / lam)` on `(-lam, lam)`, and `0` for `x > lam`. This file computes
its first three derivatives on each of these open intervals and shows that the third derivative is
bounded by `40 / lam` away from the two transition points `±lam`. It is part of the construction of
the smooth test functions used in the Mossel–O'Donnell–Oleszkiewicz (MOO) analysis of the long-code
test; the global `C^3` regularity across `±lam` is proved separately.
-/

namespace UniqueGames
section

noncomputable section

open Real

lemma contDiff_mooSmoothPatchPoly : ContDiff ℝ 3 mooSmoothPatchPoly := by
  unfold mooSmoothPatchPoly
  fun_prop

lemma hasDerivAt_mooSmoothPatchPoly (t : ℝ) :
    HasDerivAt mooSmoothPatchPoly (mooSmoothPatchPolyDeriv1 t) t := by
  have hraw :=
      (((hasDerivAt_pow 7 t).const_mul (-(1 : ℝ) / 32)).add
        (((hasDerivAt_pow 5 t).const_mul ((5 : ℝ) / 32)).add
          (((hasDerivAt_pow 3 t).const_mul (-(15 : ℝ) / 32)).add
            (((hasDerivAt_pow 2 t).const_mul ((1 : ℝ) / 2)).add
              ((hasDerivAt_id t).const_mul (-(5 : ℝ) / 32))))))
  have hfun :
      ((fun y : ℝ => (-(1 : ℝ) / 32) * y ^ 7) +
          ((fun y : ℝ => (5 : ℝ) / 32 * y ^ 5) +
            ((fun y : ℝ => (-(15 : ℝ) / 32) * y ^ 3) +
              ((fun y : ℝ => (1 : ℝ) / 2 * y ^ 2) +
                (fun y : ℝ => (-(5 : ℝ) / 32) * id y))))) =
        mooSmoothPatchPoly := by
    funext y
    unfold mooSmoothPatchPoly
    simp [Pi.add_apply, id_eq]
    ring_nf
  have hderiv :
      (-(1 : ℝ) / 32 * (↑7 * t ^ (7 - 1)) +
          (5 / 32 * (↑5 * t ^ (5 - 1)) +
            (-(15 : ℝ) / 32 * (↑3 * t ^ (3 - 1)) +
              (1 / 2 * (↑2 * t ^ (2 - 1)) + -(5 : ℝ) / 32 * 1)))) =
        mooSmoothPatchPolyDeriv1 t := by
    unfold mooSmoothPatchPolyDeriv1
    norm_num
    ring
  rw [hfun] at hraw
  rw [← hderiv]
  exact hraw

lemma hasDerivAt_mooSmoothPatchPolyDeriv1 (t : ℝ) :
    HasDerivAt mooSmoothPatchPolyDeriv1 (mooSmoothPatchPolyDeriv2 t) t := by
  have hraw :=
      (((hasDerivAt_pow 6 t).const_mul (-(7 : ℝ) / 32)).add
        (((hasDerivAt_pow 4 t).const_mul ((25 : ℝ) / 32)).add
          (((hasDerivAt_pow 2 t).const_mul (-(45 : ℝ) / 32)).add
            ((hasDerivAt_id t).const_add (-(5 : ℝ) / 32)))))
  have hfun :
      ((fun y : ℝ => (-(7 : ℝ) / 32) * y ^ 6) +
          ((fun y : ℝ => (25 : ℝ) / 32 * y ^ 4) +
            ((fun y : ℝ => (-(45 : ℝ) / 32) * y ^ 2) +
              (fun x : ℝ => (-(5 : ℝ) / 32) + id x)))) =
        mooSmoothPatchPolyDeriv1 := by
    funext y
    unfold mooSmoothPatchPolyDeriv1
    simp [Pi.add_apply, id_eq]
    ring_nf
  have hderiv :
      (-(7 : ℝ) / 32 * (↑6 * t ^ (6 - 1)) +
          (25 / 32 * (↑4 * t ^ (4 - 1)) +
            (-(45 : ℝ) / 32 * (↑2 * t ^ (2 - 1)) + 1))) =
        mooSmoothPatchPolyDeriv2 t := by
    unfold mooSmoothPatchPolyDeriv2
    norm_num
    ring
  rw [hfun] at hraw
  rw [← hderiv]
  exact hraw

lemma hasDerivAt_mooSmoothPatchPolyDeriv2 (t : ℝ) :
    HasDerivAt mooSmoothPatchPolyDeriv2 (mooSmoothPatchPolyDeriv3 t) t := by
  have hraw :=
      ((((hasDerivAt_pow 5 t).const_mul (-(21 : ℝ) / 16)).add
        (((hasDerivAt_pow 3 t).const_mul ((25 : ℝ) / 8)).add
          ((hasDerivAt_id t).const_mul (-(45 : ℝ) / 16)))).const_add (1 : ℝ))
  have hfun :
      (fun x : ℝ =>
          (1 : ℝ) +
            (((fun y : ℝ => (-(21 : ℝ) / 16) * y ^ 5) +
              ((fun y : ℝ => (25 : ℝ) / 8 * y ^ 3) +
                (fun y : ℝ => (-(45 : ℝ) / 16) * id y)) : ℝ → ℝ) x)) =
        mooSmoothPatchPolyDeriv2 := by
    funext y
    unfold mooSmoothPatchPolyDeriv2
    simp [id_eq]
    ring_nf
  have hderiv :
      (-(21 : ℝ) / 16 * (↑5 * t ^ (5 - 1)) +
          (25 / 8 * (↑3 * t ^ (3 - 1)) + -(45 : ℝ) / 16 * 1)) =
        mooSmoothPatchPolyDeriv3 t := by
    unfold mooSmoothPatchPolyDeriv3
    norm_num
    ring
  rw [hfun] at hraw
  rw [← hderiv]
  exact hraw

lemma deriv_mooSmoothPatchPoly : deriv mooSmoothPatchPoly = mooSmoothPatchPolyDeriv1 := by
  funext t
  exact (hasDerivAt_mooSmoothPatchPoly t).deriv

lemma deriv_mooSmoothPatchPolyDeriv1 :
    deriv mooSmoothPatchPolyDeriv1 = mooSmoothPatchPolyDeriv2 := by
  funext t
  exact (hasDerivAt_mooSmoothPatchPolyDeriv1 t).deriv

lemma deriv_mooSmoothPatchPolyDeriv2 :
    deriv mooSmoothPatchPolyDeriv2 = mooSmoothPatchPolyDeriv3 := by
  funext t
  exact (hasDerivAt_mooSmoothPatchPolyDeriv2 t).deriv

lemma iteratedDeriv_three_mooSmoothPatchPoly (t : ℝ) :
    iteratedDeriv 3 mooSmoothPatchPoly t = mooSmoothPatchPolyDeriv3 t := by
  simp [iteratedDeriv_succ, deriv_mooSmoothPatchPoly, deriv_mooSmoothPatchPolyDeriv1,
    deriv_mooSmoothPatchPolyDeriv2]

lemma iteratedDeriv_three_mooScaledPatch
    {lam x : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 3 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) x =
      (1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam) := by
  calc
    iteratedDeriv 3 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) x =
        lam ^ 2 * iteratedDeriv 3 (fun y : ℝ => mooSmoothPatchPoly (y / lam)) x := by
          simp
    _ = lam ^ 2 * ((1 / lam) ^ 3 * iteratedDeriv 3 mooSmoothPatchPoly (x / lam)) := by
          have hcomp :=
            Boolean.Lindeberg.iteratedDeriv_affine_comp
              (ψ := mooSmoothPatchPoly) contDiff_mooSmoothPatchPoly 3 (by decide)
              0 (1 / lam) x
          have hcomp' := congrArg (fun z => lam ^ 2 * z) hcomp
          simpa [div_eq_mul_inv, add_comm, add_left_comm, add_assoc,
            mul_comm, mul_left_comm, mul_assoc] using hcomp'
    _ = (1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam) := by
          rw [iteratedDeriv_three_mooSmoothPatchPoly]
          field_simp [hlam.ne']

lemma iteratedDeriv_one_mooScaledPatch
    {lam x : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 1 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) x =
      lam * mooSmoothPatchPolyDeriv1 (x / lam) := by
  calc
    iteratedDeriv 1 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) x
      = lam ^ 2 * iteratedDeriv 1 (fun y : ℝ => mooSmoothPatchPoly (y / lam)) x := by
          simp
    _ = lam ^ 2 * ((1 / lam) ^ 1 * iteratedDeriv 1 mooSmoothPatchPoly (x / lam)) := by
          have hcomp :=
            Boolean.Lindeberg.iteratedDeriv_affine_comp
              (ψ := mooSmoothPatchPoly) contDiff_mooSmoothPatchPoly 1 (by decide)
              0 (1 / lam) x
          have hcomp' := congrArg (fun z => lam ^ 2 * z) hcomp
          simpa [div_eq_mul_inv, add_comm, add_left_comm, add_assoc,
            mul_comm, mul_left_comm, mul_assoc] using hcomp'
    _ = lam * mooSmoothPatchPolyDeriv1 (x / lam) := by
          rw [iteratedDeriv_one, deriv_mooSmoothPatchPoly]
          field_simp [hlam.ne']

lemma iteratedDeriv_two_mooScaledPatch
    {lam x : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 2 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) x =
      mooSmoothPatchPolyDeriv2 (x / lam) := by
  calc
    iteratedDeriv 2 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) x
      = lam ^ 2 * iteratedDeriv 2 (fun y : ℝ => mooSmoothPatchPoly (y / lam)) x := by
          simp
    _ = lam ^ 2 * ((1 / lam) ^ 2 * iteratedDeriv 2 mooSmoothPatchPoly (x / lam)) := by
          have hcomp :=
            Boolean.Lindeberg.iteratedDeriv_affine_comp
              (ψ := mooSmoothPatchPoly) contDiff_mooSmoothPatchPoly 2 (by decide)
              0 (1 / lam) x
          have hcomp' := congrArg (fun z => lam ^ 2 * z) hcomp
          simpa [div_eq_mul_inv, add_comm, add_left_comm, add_assoc,
            mul_comm, mul_left_comm, mul_assoc] using hcomp'
    _ = mooSmoothPatchPolyDeriv2 (x / lam) := by
          simp [iteratedDeriv_succ, deriv_mooSmoothPatchPoly, deriv_mooSmoothPatchPolyDeriv1,
            div_eq_mul_inv, hlam.ne']

lemma eqOn_mooOneSidedZetaPatch_sq_left {lam : ℝ} :
    Set.EqOn (mooOneSidedZetaPatch lam) (fun x : ℝ => x ^ 2) (Set.Iio (-lam)) := by
  intro x hx
  exact mooOneSidedZetaPatch_eq_sq_of_le_neg (le_of_lt hx)

lemma eqOn_mooOneSidedZetaPatch_scaled_middle {lam : ℝ} :
    Set.EqOn (mooOneSidedZetaPatch lam) (fun x : ℝ => lam ^ 2 * mooSmoothPatchPoly (x / lam))
      (Set.Ioo (-lam) lam) := by
  intro x hx
  exact mooOneSidedZetaPatch_eq_scaledPoly_of_mem hx.1 hx.2.le

lemma eqOn_mooOneSidedZetaPatch_zero_right {lam : ℝ} (hlam : 0 < lam) :
    Set.EqOn (mooOneSidedZetaPatch lam) (fun _ : ℝ => 0) (Set.Ioi lam) := by
  intro x hx
  exact mooOneSidedZetaPatch_eq_zero_of_lt hlam hx

lemma iteratedDeriv_three_mooOneSidedZetaPatch_of_lt_neg
    {lam x : ℝ} (hx : x < -lam) :
    iteratedDeriv 3 (mooOneSidedZetaPatch lam) x = 0 := by
  have hEqOn :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := mooOneSidedZetaPatch lam) (g := fun y : ℝ => y ^ 2)
      eqOn_mooOneSidedZetaPatch_sq_left isOpen_Iio 3
  rw [hEqOn hx]
  norm_num [iteratedDeriv_succ]

lemma iteratedDeriv_one_mooOneSidedZetaPatch_of_lt_neg
    {lam x : ℝ} (hx : x < -lam) :
    iteratedDeriv 1 (mooOneSidedZetaPatch lam) x = 2 * x := by
  have hEqOn :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := mooOneSidedZetaPatch lam) (g := fun y : ℝ => y ^ 2)
      eqOn_mooOneSidedZetaPatch_sq_left isOpen_Iio 1
  rw [hEqOn hx]
  norm_num [iteratedDeriv_succ]

lemma iteratedDeriv_two_mooOneSidedZetaPatch_of_lt_neg
    {lam x : ℝ} (hx : x < -lam) :
    iteratedDeriv 2 (mooOneSidedZetaPatch lam) x = 2 := by
  have hEqOn :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := mooOneSidedZetaPatch lam) (g := fun y : ℝ => y ^ 2)
      eqOn_mooOneSidedZetaPatch_sq_left isOpen_Iio 2
  rw [hEqOn hx]
  norm_num [iteratedDeriv_succ]

lemma iteratedDeriv_three_mooOneSidedZetaPatch_of_mem
    {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Ioo (-lam) lam) :
    iteratedDeriv 3 (mooOneSidedZetaPatch lam) x =
      (1 / lam) * mooSmoothPatchPolyDeriv3 (x / lam) := by
  have hEqOn :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := mooOneSidedZetaPatch lam)
      (g := fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam))
      eqOn_mooOneSidedZetaPatch_scaled_middle isOpen_Ioo 3
  rw [hEqOn hx]
  exact iteratedDeriv_three_mooScaledPatch hlam

lemma iteratedDeriv_one_mooOneSidedZetaPatch_of_mem
    {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Ioo (-lam) lam) :
    iteratedDeriv 1 (mooOneSidedZetaPatch lam) x =
      lam * mooSmoothPatchPolyDeriv1 (x / lam) := by
  have hEqOn :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := mooOneSidedZetaPatch lam)
      (g := fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam))
      eqOn_mooOneSidedZetaPatch_scaled_middle isOpen_Ioo 1
  rw [hEqOn hx]
  exact iteratedDeriv_one_mooScaledPatch hlam

lemma iteratedDeriv_two_mooOneSidedZetaPatch_of_mem
    {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Ioo (-lam) lam) :
    iteratedDeriv 2 (mooOneSidedZetaPatch lam) x =
      mooSmoothPatchPolyDeriv2 (x / lam) := by
  have hEqOn :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := mooOneSidedZetaPatch lam)
      (g := fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam))
      eqOn_mooOneSidedZetaPatch_scaled_middle isOpen_Ioo 2
  rw [hEqOn hx]
  exact iteratedDeriv_two_mooScaledPatch hlam

lemma iteratedDeriv_three_mooOneSidedZetaPatch_of_lt
    {lam x : ℝ} (hlam : 0 < lam) (hx : lam < x) :
    iteratedDeriv 3 (mooOneSidedZetaPatch lam) x = 0 := by
  have hEqOn :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := mooOneSidedZetaPatch lam) (g := fun _ : ℝ => 0)
      (eqOn_mooOneSidedZetaPatch_zero_right hlam) isOpen_Ioi 3
  rw [hEqOn hx]
  simp

lemma iteratedDeriv_one_mooOneSidedZetaPatch_of_lt
    {lam x : ℝ} (hlam : 0 < lam) (hx : lam < x) :
    iteratedDeriv 1 (mooOneSidedZetaPatch lam) x = 0 := by
  have hEqOn :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := mooOneSidedZetaPatch lam) (g := fun _ : ℝ => 0)
      (eqOn_mooOneSidedZetaPatch_zero_right hlam) isOpen_Ioi 1
  rw [hEqOn hx]
  simp

lemma iteratedDeriv_two_mooOneSidedZetaPatch_of_lt
    {lam x : ℝ} (hlam : 0 < lam) (hx : lam < x) :
    iteratedDeriv 2 (mooOneSidedZetaPatch lam) x = 0 := by
  have hEqOn :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := mooOneSidedZetaPatch lam) (g := fun _ : ℝ => 0)
      (eqOn_mooOneSidedZetaPatch_zero_right hlam) isOpen_Ioi 2
  rw [hEqOn hx]
  simp

lemma abs_iteratedDeriv_three_mooOneSidedZetaPatch_le_forty_div_lambda_of_mem
    {lam x : ℝ} (hlam : 0 < lam) (hx : x ∈ Set.Ioo (-lam) lam) :
    |iteratedDeriv 3 (mooOneSidedZetaPatch lam) x| ≤ 40 / lam := by
  rw [iteratedDeriv_three_mooOneSidedZetaPatch_of_mem hlam hx]
  have habs : |x| ≤ lam := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  exact abs_scaled_mooSmoothPatchPolyDeriv3_le_forty_div_lambda hlam habs

/-- Away from the transition points `±lam`, the third derivative of the one-sided patch is at most
`40 / lam` in absolute value. -/
lemma abs_iteratedDeriv_three_mooOneSidedZetaPatch_le_forty_div_lambda_of_offTransition
    {lam x : ℝ} (hlam : 0 < lam) (hx : x < -lam ∨ x ∈ Set.Ioo (-lam) lam ∨ lam < x) :
    |iteratedDeriv 3 (mooOneSidedZetaPatch lam) x| ≤ 40 / lam := by
  rcases hx with hx | hx | hx
  · rw [iteratedDeriv_three_mooOneSidedZetaPatch_of_lt_neg hx]
    have hnonneg : 0 ≤ 40 / lam := by positivity
    simpa using hnonneg
  · exact abs_iteratedDeriv_three_mooOneSidedZetaPatch_le_forty_div_lambda_of_mem hlam hx
  · rw [iteratedDeriv_three_mooOneSidedZetaPatch_of_lt hlam hx]
    have hnonneg : 0 ≤ 40 / lam := by positivity
    simpa using hnonneg

end

end
end UniqueGames
