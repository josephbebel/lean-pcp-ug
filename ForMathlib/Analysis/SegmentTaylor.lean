import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Taylor and concavity estimates from derivative data on a segment

Scalar estimates for `f : ℝ → ℝ` whose hypotheses are local to the segment `Set.uIcc x t`
(differentiability there and pointwise derivative bounds there), rather than global `C^n`
assumptions:

* `ForMathlib.abs_sub_le_of_deriv_abs_le_on_convex`: the mean-value bound
  `|f y - f x| ≤ M |y - x|` on a convex set where `|f'| ≤ M`;
* `ForMathlib.linearDerivativeRemainder_abs_le_of_deriv_lipschitz_on_segment`: a quadratic bound on
  the first-order Taylor remainder when `f'` is Lipschitz at `x` along the segment;
* `ForMathlib.secondOrderTaylor_le_of_deriv_lipschitz_on_segment`: the second-order Taylor upper
  bound with a cubic error when `f''` is Lipschitz at `x` along the segment;
* `ForMathlib.strongConcavityPointwise_le_of_secondDeriv_upper_on_segment`: the tangent-line
  inequality `f t - f x ≤ f'(x)(t - x) - (c/2)(t - x)²` when `f'' ≤ -c` on the segment.
-/

namespace UniqueGames
section

noncomputable section

open Set

/-- A point `z` of the segment `Set.uIcc x y` satisfies `|z - x| ≤ |y - x|`. -/
lemma _root_.ForMathlib.abs_sub_left_le_abs_sub_right_of_mem_uIcc
    {x y z : ℝ} (hz : z ∈ Set.uIcc x y) :
    |z - x| ≤ |y - x| := by
  rcases le_total x y with hxy | hyx
  · have hz' : z ∈ Set.Icc x y := by
      simpa [Set.uIcc_of_le hxy] using hz
    rw [abs_of_nonneg (sub_nonneg.mpr hz'.1),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact sub_le_sub_right hz'.2 x
  · have hz' : z ∈ Set.Icc y x := by
      simpa [Set.uIcc_of_ge hyx] using hz
    rw [abs_of_nonpos (sub_nonpos.mpr hz'.2),
      abs_of_nonpos (sub_nonpos.mpr hyx)]
    exact neg_le_neg (sub_le_sub_right hz'.1 x)

/--
Mean-value bound on a convex set `D ⊆ ℝ`: if `f` is continuous on `D`, differentiable on its
interior, and `|f'| ≤ M` there, then `|f y - f x| ≤ M * |y - x|` for `x, y ∈ D`.
-/
theorem _root_.ForMathlib.abs_sub_le_of_deriv_abs_le_on_convex
    {D : Set ℝ} {f : ℝ → ℝ} {x y M : ℝ}
    (hD : Convex ℝ D)
    (hf : ContinuousOn f D)
    (hfd : DifferentiableOn ℝ f (interior D))
    (hderiv : ∀ z : ℝ, z ∈ interior D → |deriv f z| ≤ M)
    (hx : x ∈ D) (hy : y ∈ D) :
    |f y - f x| ≤ M * |y - x| := by
  by_cases hxy : x ≤ y
  · have hupper :
        f y - f x ≤ M * (y - x) :=
      hD.image_sub_le_mul_sub_of_deriv_le
        hf hfd
        (fun z hz => (abs_le.mp (hderiv z hz)).2)
        x hx y hy hxy
    have hlower :
        -M * (y - x) ≤ f y - f x :=
      hD.mul_sub_le_image_sub_of_le_deriv
        hf hfd
        (fun z hz => (abs_le.mp (hderiv z hz)).1)
        x hx y hy hxy
    rw [abs_le]
    constructor
    · simpa [abs_of_nonneg (sub_nonneg.mpr hxy), neg_mul] using hlower
    · simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using hupper
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hupper :
        f x - f y ≤ M * (x - y) :=
      hD.image_sub_le_mul_sub_of_deriv_le
        hf hfd
        (fun z hz => (abs_le.mp (hderiv z hz)).2)
        y hy x hx hyx
    have hlower :
        -M * (x - y) ≤ f x - f y :=
      hD.mul_sub_le_image_sub_of_le_deriv
        hf hfd
        (fun z hz => (abs_le.mp (hderiv z hz)).1)
        y hy x hx hyx
    rw [abs_sub_comm (f y) (f x),
      show |y - x| = |x - y| by rw [abs_sub_comm y x], abs_le]
    constructor
    · simpa [abs_of_nonneg (sub_nonneg.mpr hyx), neg_mul] using hlower
    · simpa [abs_of_nonneg (sub_nonneg.mpr hyx)] using hupper

/--
If `d` is differentiable on the segment from `x` to `z` and
`|d'(w) - d'(x)| ≤ M |w - x|` there (`M ≥ 0`), then the linearization error of `d` at `x`
satisfies `|d z - d x - d'(x)(z - x)| ≤ M |z - x|²`.
-/
theorem _root_.ForMathlib.linearDerivativeRemainder_abs_le_of_deriv_lipschitz_on_segment
    {d : ℝ → ℝ} {x z M : ℝ}
    (hM : 0 ≤ M)
    (hdiff : ∀ w : ℝ, w ∈ Set.uIcc x z → DifferentiableAt ℝ d w)
    (hlip :
      ∀ w : ℝ, w ∈ Set.uIcc x z →
        |deriv d w - deriv d x| ≤ M * |w - x|) :
    |(d z - d x) - deriv d x * (z - x)| ≤ M * |z - x| ^ (2 : ℕ) := by
  let g : ℝ → ℝ := fun w : ℝ => d w - deriv d x * w
  have hxseg : x ∈ Set.uIcc x z := Set.left_mem_uIcc
  have hzseg : z ∈ Set.uIcc x z := Set.right_mem_uIcc
  have hg_cont : ContinuousOn g (Set.uIcc x z) := by
    intro w hw
    have hdw := hdiff w hw
    exact (hdw.continuousAt.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.uIcc x z)) := by
    intro w hw
    have hwseg : w ∈ Set.uIcc x z := interior_subset hw
    have hdw := hdiff w hwseg
    exact
      (hdw.sub
        ((differentiableAt_const (c := deriv d x)).mul differentiableAt_id)).differentiableWithinAt
  have hg_deriv :
      ∀ w : ℝ, w ∈ interior (Set.uIcc x z) →
        |deriv g w| ≤ M * |z - x| := by
    intro w hw
    have hwseg : w ∈ Set.uIcc x z := interior_subset hw
    have hderiv :
        deriv g w = deriv d w - deriv d x := by
      have hdw := hdiff w hwseg
      have hg :
          HasDerivAt g (deriv d w - deriv d x) w := by
        change HasDerivAt (fun y : ℝ => d y - deriv d x * y) (deriv d w - deriv d x) w
        exact hdw.hasDerivAt.sub (hasDerivAt_const_mul (x := w) (deriv d x))
      exact hg.deriv
    rw [hderiv]
    have hstep := hlip w hwseg
    have hdist := ForMathlib.abs_sub_left_le_abs_sub_right_of_mem_uIcc
      (x := x) (y := z) hwseg
    exact hstep.trans (mul_le_mul_of_nonneg_left hdist hM)
  have hmain :=
    ForMathlib.abs_sub_le_of_deriv_abs_le_on_convex
      (D := Set.uIcc x z) (f := g) (x := z) (y := x)
      (M := M * |z - x|)
      (convex_uIcc x z)
      hg_cont hg_diff hg_deriv hzseg hxseg
  have hrewrite :
      g x - g z =
        -((d z - d x) - deriv d x * (z - x)) := by
    simp [g]
    ring
  calc
    |(d z - d x) - deriv d x * (z - x)|
        = |g x - g z| := by
          rw [hrewrite, abs_neg]
    _ ≤ (M * |z - x|) * |x - z| := hmain
    _ = M * |z - x| ^ (2 : ℕ) := by
          rw [abs_sub_comm x z]
          ring

/--
Second-order Taylor upper bound on a segment: if `φ` and `φ'` are differentiable on the segment
from `x` to `t` and `|φ''(w) - φ''(x)| ≤ M |w - x|` there (`M ≥ 0`), then
`φ t - φ x ≤ φ'(x)(t - x) + (1/2) φ''(x)(t - x)² + M |t - x|³`.
-/
theorem _root_.ForMathlib.secondOrderTaylor_le_of_deriv_lipschitz_on_segment
    {φ : ℝ → ℝ} {x t M : ℝ}
    (hM : 0 ≤ M)
    (hφdiff : ∀ w : ℝ, w ∈ Set.uIcc x t → DifferentiableAt ℝ φ w)
    (hderivdiff :
      ∀ w : ℝ, w ∈ Set.uIcc x t → DifferentiableAt ℝ (fun s : ℝ => deriv φ s) w)
    (hlip :
      ∀ w : ℝ, w ∈ Set.uIcc x t →
        |deriv (fun s : ℝ => deriv φ s) w -
            deriv (fun s : ℝ => deriv φ s) x|
          ≤ M * |w - x|) :
    φ t - φ x
      ≤ deriv φ x * (t - x) +
        (1 / 2) * deriv (fun s : ℝ => deriv φ s) x * (t - x) ^ (2 : ℕ) +
          M * |t - x| ^ (3 : ℕ) := by
  let R : ℝ → ℝ :=
    fun w : ℝ =>
      φ w - φ x - deriv φ x * (w - x) -
        (1 / 2) * deriv (fun s : ℝ => deriv φ s) x * (w - x) ^ (2 : ℕ)
  have hxseg : x ∈ Set.uIcc x t := Set.left_mem_uIcc
  have htseg : t ∈ Set.uIcc x t := Set.right_mem_uIcc
  have hR_cont : ContinuousOn R (Set.uIcc x t) := by
    intro w hw
    have hφw := hφdiff w hw
    exact
      (((hφw.continuousAt.sub continuousAt_const).sub
          (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).sub
        (continuousAt_const.mul
          ((continuousAt_id.sub continuousAt_const).pow (2 : ℕ)))).continuousWithinAt
  have hR_diff : DifferentiableOn ℝ R (interior (Set.uIcc x t)) := by
    intro w hw
    have hwseg : w ∈ Set.uIcc x t := interior_subset hw
    have hφw := hφdiff w hwseg
    have hid : DifferentiableAt ℝ (fun r : ℝ => r) w := differentiableAt_id
    have hsubid : DifferentiableAt ℝ (fun r : ℝ => r - x) w :=
      hid.sub (differentiableAt_const (c := x))
    have hsqdiff : DifferentiableAt ℝ (fun r : ℝ => (r - x) ^ (2 : ℕ)) w := by
      fun_prop
    exact
      (((hφw.sub (differentiableAt_const (c := φ x))).sub
          ((differentiableAt_const (c := deriv φ x)).mul
            hsubid)).sub
        ((differentiableAt_const
            (c := (1 / 2) * deriv (fun s : ℝ => deriv φ s) x)).mul
          hsqdiff)).differentiableWithinAt
  have hR_deriv :
      ∀ w : ℝ, w ∈ interior (Set.uIcc x t) →
        |deriv R w| ≤ M * |t - x| ^ (2 : ℕ) := by
    intro w hw
    have hwseg : w ∈ Set.uIcc x t := interior_subset hw
    have hderivR :
        deriv R w =
          (deriv φ w - deriv φ x) -
            deriv (fun s : ℝ => deriv φ s) x * (w - x) := by
      have hφw := hφdiff w hwseg
      let dx : ℝ := deriv φ x
      let ddx : ℝ := deriv (fun s : ℝ => deriv φ s) x
      have hsub : HasDerivAt (fun r : ℝ => r - x) 1 w :=
        (hasDerivAt_id w).sub_const x
      have hlinear : HasDerivAt (fun r : ℝ => dx * (r - x)) dx w := by
        simpa [dx] using hsub.const_mul dx
      have hsq :
          HasDerivAt (fun r : ℝ => (r - x) ^ (2 : ℕ))
            ((w - x) + (w - x)) w := by
        have hpow :
            HasDerivAt (fun y : ℝ => y ^ (2 : ℕ)) (2 * (w - x)) (w - x) := by
          simpa using hasDerivAt_pow (2 : ℕ) (w - x)
        simpa [Function.comp_def, mul_two, mul_comm, mul_left_comm, mul_assoc] using
          hpow.comp w hsub
      have hquad :
          HasDerivAt
            (fun r : ℝ => (1 / 2) * ddx * (r - x) ^ (2 : ℕ))
            ((1 / 2) * ddx * ((w - x) + (w - x))) w := by
        simpa [mul_assoc] using hsq.const_mul ((1 / 2) * ddx)
      have hRhas :
          HasDerivAt R
            (((deriv φ w - 0) - dx) -
              ((1 / 2) * ddx * ((w - x) + (w - x)))) w := by
        have hbase :=
          ((hφw.hasDerivAt.sub (hasDerivAt_const (x := w) (c := φ x))).sub
            hlinear).sub hquad
        exact hbase
      have hRderiv := hRhas.deriv
      rw [hRderiv]
      simp [dx, ddx]
      ring
    rw [hderivR]
    have hsubseg : Set.uIcc x w ⊆ Set.uIcc x t :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc hwseg
    have hlin :=
      ForMathlib.linearDerivativeRemainder_abs_le_of_deriv_lipschitz_on_segment
        (d := fun s : ℝ => deriv φ s) (x := x) (z := w) (M := M)
        hM
        (fun s hs => hderivdiff s (hsubseg hs))
        (fun s hs => hlip s (hsubseg hs))
    have hdist := ForMathlib.abs_sub_left_le_abs_sub_right_of_mem_uIcc
      (x := x) (y := t) hwseg
    have hpow :
        M * |w - x| ^ (2 : ℕ) ≤ M * |t - x| ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hdist (2 : ℕ)) hM
    exact hlin.trans hpow
  have hmain :=
    ForMathlib.abs_sub_le_of_deriv_abs_le_on_convex
      (D := Set.uIcc x t) (f := R) (x := t) (y := x)
      (M := M * |t - x| ^ (2 : ℕ))
      (convex_uIcc x t)
      hR_cont hR_diff hR_deriv htseg hxseg
  have hRx : R x = 0 := by
    simp [R]
  have hRt :
      R t ≤ M * |t - x| ^ (3 : ℕ) := by
    calc
      R t ≤ |R t| := le_abs_self _
      _ = |R x - R t| := by simp [hRx, abs_neg]
      _ ≤ (M * |t - x| ^ (2 : ℕ)) * |x - t| := hmain
      _ = M * |t - x| ^ (3 : ℕ) := by
            rw [abs_sub_comm x t]
            ring
  have hRdef :
      R t =
        φ t - φ x - deriv φ x * (t - x) -
          (1 / 2) * deriv (fun s : ℝ => deriv φ s) x * (t - x) ^ (2 : ℕ) := by
    rfl
  linarith

/--
Tangent-line inequality from a second-derivative upper bound: if `φ` and `φ'` are differentiable
on the segment from `x` to `t` and `φ'' ≤ -c` there, then
`φ t - φ x ≤ φ'(x)(t - x) - (c/2)(t - x)²`.
-/
theorem _root_.ForMathlib.strongConcavityPointwise_le_of_secondDeriv_upper_on_segment
    {φ : ℝ → ℝ} {x t c : ℝ}
    (hφdiff : ∀ w : ℝ, w ∈ Set.uIcc x t → DifferentiableAt ℝ φ w)
    (hderivdiff :
      ∀ w : ℝ, w ∈ Set.uIcc x t → DifferentiableAt ℝ (fun s : ℝ => deriv φ s) w)
    (hupper :
      ∀ w : ℝ, w ∈ Set.uIcc x t →
        deriv (fun s : ℝ => deriv φ s) w ≤ -c) :
    φ t - φ x ≤ deriv φ x * (t - x) - (c / 2) * (t - x) ^ (2 : ℕ) := by
  let S : ℝ → ℝ :=
    fun w : ℝ =>
      φ w - φ x - deriv φ x * (w - x) + (c / 2) * (w - x) ^ (2 : ℕ)
  let H : ℝ → ℝ := fun w : ℝ => deriv φ w + c * w
  have hxseg : x ∈ Set.uIcc x t := Set.left_mem_uIcc
  have htseg : t ∈ Set.uIcc x t := Set.right_mem_uIcc
  have hH_cont : ContinuousOn H (Set.uIcc x t) := by
    intro w hw
    have hdw := hderivdiff w hw
    exact (hdw.continuousAt.add (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hH_diff : DifferentiableOn ℝ H (interior (Set.uIcc x t)) := by
    intro w hw
    have hwseg : w ∈ Set.uIcc x t := interior_subset hw
    have hdw := hderivdiff w hwseg
    exact
      (hdw.add
        ((differentiableAt_const (c := c)).mul differentiableAt_id)).differentiableWithinAt
  have hH_deriv_nonpos :
      ∀ w : ℝ, w ∈ interior (Set.uIcc x t) → deriv H w ≤ 0 := by
    intro w hw
    have hwseg : w ∈ Set.uIcc x t := interior_subset hw
    have hderivH :
        deriv H w = deriv (fun s : ℝ => deriv φ s) w + c := by
      have hdw := hderivdiff w hwseg
      have hH :
          HasDerivAt H (deriv (fun s : ℝ => deriv φ s) w + c) w := by
        change HasDerivAt (fun y : ℝ => deriv φ y + c * y)
          (deriv (fun s : ℝ => deriv φ s) w + c) w
        exact hdw.hasDerivAt.add (hasDerivAt_const_mul (x := w) c)
      exact hH.deriv
    rw [hderivH]
    linarith [hupper w hwseg]
  have hH_anti :
      AntitoneOn H (Set.uIcc x t) :=
    antitoneOn_of_deriv_nonpos
      (convex_uIcc x t) hH_cont hH_diff hH_deriv_nonpos
  have hS_cont : ContinuousOn S (Set.uIcc x t) := by
    intro w hw
    have hφw := hφdiff w hw
    exact
      (((hφw.continuousAt.sub continuousAt_const).sub
          (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).add
        (continuousAt_const.mul
          ((continuousAt_id.sub continuousAt_const).pow (2 : ℕ)))).continuousWithinAt
  have hS_diff : DifferentiableOn ℝ S (interior (Set.uIcc x t)) := by
    intro w hw
    have hwseg : w ∈ Set.uIcc x t := interior_subset hw
    have hφw := hφdiff w hwseg
    have hid : DifferentiableAt ℝ (fun r : ℝ => r) w := differentiableAt_id
    have hsubid : DifferentiableAt ℝ (fun r : ℝ => r - x) w :=
      hid.sub (differentiableAt_const (c := x))
    have hsqdiff : DifferentiableAt ℝ (fun r : ℝ => (r - x) ^ (2 : ℕ)) w := by
      fun_prop
    exact
      (((hφw.sub (differentiableAt_const (c := φ x))).sub
          ((differentiableAt_const (c := deriv φ x)).mul
            hsubid)).add
        ((differentiableAt_const (c := c / 2)).mul
          hsqdiff)).differentiableWithinAt
  have hS_deriv_sign_pos :
      ∀ w : ℝ, w ∈ interior (Set.uIcc x t) →
        x ≤ w → deriv S w ≤ 0 := by
    intro w hw hxw
    have hwseg : w ∈ Set.uIcc x t := interior_subset hw
    have hderivS :
        deriv S w = H w - H x := by
      have hφw := hφdiff w hwseg
      let dx : ℝ := deriv φ x
      have hsub : HasDerivAt (fun r : ℝ => r - x) 1 w :=
        (hasDerivAt_id w).sub_const x
      have hlinear : HasDerivAt (fun r : ℝ => dx * (r - x)) dx w := by
        simpa [dx] using hsub.const_mul dx
      have hsq :
          HasDerivAt (fun r : ℝ => (r - x) ^ (2 : ℕ))
            ((w - x) + (w - x)) w := by
        have hpow :
            HasDerivAt (fun y : ℝ => y ^ (2 : ℕ)) (2 * (w - x)) (w - x) := by
          simpa using hasDerivAt_pow (2 : ℕ) (w - x)
        simpa [Function.comp_def, mul_two, mul_comm, mul_left_comm, mul_assoc] using
          hpow.comp w hsub
      have hquad :
          HasDerivAt (fun r : ℝ => (c / 2) * (r - x) ^ (2 : ℕ))
            ((c / 2) * ((w - x) + (w - x))) w := by
        simpa [mul_assoc] using hsq.const_mul (c / 2)
      have hShas :
          HasDerivAt S
            (((deriv φ w - 0) - dx) + (c / 2) * ((w - x) + (w - x))) w := by
        have hbase :=
          ((hφw.hasDerivAt.sub (hasDerivAt_const (x := w) (c := φ x))).sub
            hlinear).add hquad
        exact hbase
      have hSderiv := hShas.deriv
      rw [hSderiv]
      simp [H, dx]
      ring
    rw [hderivS]
    exact sub_nonpos.mpr (hH_anti hxseg hwseg hxw)
  have hS_deriv_sign_neg :
      ∀ w : ℝ, w ∈ interior (Set.uIcc x t) →
        w ≤ x → 0 ≤ deriv S w := by
    intro w hw hwx
    have hwseg : w ∈ Set.uIcc x t := interior_subset hw
    have hderivS :
        deriv S w = H w - H x := by
      have hφw := hφdiff w hwseg
      let dx : ℝ := deriv φ x
      have hsub : HasDerivAt (fun r : ℝ => r - x) 1 w :=
        (hasDerivAt_id w).sub_const x
      have hlinear : HasDerivAt (fun r : ℝ => dx * (r - x)) dx w := by
        simpa [dx] using hsub.const_mul dx
      have hsq :
          HasDerivAt (fun r : ℝ => (r - x) ^ (2 : ℕ))
            ((w - x) + (w - x)) w := by
        have hpow :
            HasDerivAt (fun y : ℝ => y ^ (2 : ℕ)) (2 * (w - x)) (w - x) := by
          simpa using hasDerivAt_pow (2 : ℕ) (w - x)
        simpa [Function.comp_def, mul_two, mul_comm, mul_left_comm, mul_assoc] using
          hpow.comp w hsub
      have hquad :
          HasDerivAt (fun r : ℝ => (c / 2) * (r - x) ^ (2 : ℕ))
            ((c / 2) * ((w - x) + (w - x))) w := by
        simpa [mul_assoc] using hsq.const_mul (c / 2)
      have hShas :
          HasDerivAt S
            (((deriv φ w - 0) - dx) + (c / 2) * ((w - x) + (w - x))) w := by
        have hbase :=
          ((hφw.hasDerivAt.sub (hasDerivAt_const (x := w) (c := φ x))).sub
            hlinear).add hquad
        exact hbase
      have hSderiv := hShas.deriv
      rw [hSderiv]
      simp [H, dx]
      ring
    rw [hderivS]
    exact sub_nonneg.mpr (hH_anti hwseg hxseg hwx)
  have hSx : S x = 0 := by
    simp [S]
  by_cases hxt : x ≤ t
  · have hle :
        S t - S x ≤ 0 * (t - x) :=
      (convex_uIcc x t).image_sub_le_mul_sub_of_deriv_le
        hS_cont hS_diff
        (fun w hw => hS_deriv_sign_pos w hw
          (by
            have hwseg : w ∈ Set.uIcc x t := interior_subset hw
            have hwI : w ∈ Set.Icc x t := by
              simpa [Set.uIcc_of_le hxt] using hwseg
            exact hwI.1))
        x hxseg t htseg hxt
    have hSt : S t ≤ 0 := by
      simpa [hSx] using hle
    have hSdef :
        S t =
          φ t - φ x - deriv φ x * (t - x) +
            (c / 2) * (t - x) ^ (2 : ℕ) := by
      rfl
    linarith
  · have htx : t ≤ x := le_of_not_ge hxt
    have hle :
        0 * (x - t) ≤ S x - S t :=
      (convex_uIcc x t).mul_sub_le_image_sub_of_le_deriv
        hS_cont hS_diff
        (fun w hw => hS_deriv_sign_neg w hw
          (by
            have hwseg : w ∈ Set.uIcc x t := interior_subset hw
            have hwI : w ∈ Set.Icc t x := by
              simpa [Set.uIcc_of_ge htx] using hwseg
            exact hwI.2))
        t htseg x hxseg htx
    have hSt : S t ≤ 0 := by
      simpa [hSx] using hle
    have hSdef :
        S t =
          φ t - φ x - deriv φ x * (t - x) +
            (c / 2) * (t - x) ^ (2 : ℕ) := by
      rfl
    linarith

end

end
end UniqueGames
