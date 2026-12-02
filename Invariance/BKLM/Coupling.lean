import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The coupling error identity

The coupling error identity of Section 3.2 of Braverman–Khot–Lifshitz–Minzer, *An invariance
principle for the multi-slice, with applications*. For a finite nonnegative joint mass `C` on
`X × Y`, conditional expectation `lift C` (the paper's `T_C`) is an L2 contraction
(`lift_sq_le`). For two couplings `C`, `C'` with the same marginals, the squared error of
sampling with `C'` against lifting with `C` satisfies an exact identity
(`coupling_error_identity`) and is at most twice `⟨f, (I - T_{C'}^* T_C) f⟩`
(`coupling_error_le`).

The masses need not be normalized, since all statements are homogeneous. Conditional
expectations at zero-mass points are defined to be zero.
-/

namespace Invariance.BKLM

open scoped BigOperators

variable {X Y : Type*}

/-- First marginal of a finite joint mass. -/
def rowMarginal [Fintype Y] (C : X → Y → ℝ) (x : X) : ℝ := ∑ y, C x y

/-- Second marginal of a finite joint mass. -/
def colMarginal [Fintype X] (C : X → Y → ℝ) (y : Y) : ℝ := ∑ x, C x y

/-- The paper's `T_C`: conditional expectation of a source function given `y` (zero when the
fiber over `y` has zero mass). -/
noncomputable def lift [Fintype X] (C : X → Y → ℝ) (f : X → ℝ) (y : Y) : ℝ :=
  (∑ x, C x y * f x) / colMarginal C y

/-- The paper's `T_C^*`: conditional expectation of a target function given `x`. -/
noncomputable def pull [Fintype Y] (C : X → Y → ℝ) (g : Y → ℝ) (x : X) : ℝ :=
  (∑ y, C x y * g y) / rowMarginal C x

/-- `colMarginal C y * lift C f y = ∑ x, C x y * f x`, including on zero-mass fibers. -/
lemma colMarginal_mul_lift [Fintype X] (C : X → Y → ℝ) (hC : ∀ x y, 0 ≤ C x y)
    (f : X → ℝ) (y : Y) :
    colMarginal C y * lift C f y = ∑ x, C x y * f x := by
  by_cases h : colMarginal C y = 0
  · have hz : ∀ x, C x y = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hC z y)).mp h x
        (Finset.mem_univ x)
    simp [h, hz]
  · unfold lift
    exact mul_div_cancel₀ _ h

variable [Fintype X] [Fintype Y]

/-- Weighted adjoint identity for the two conditional-expectation operators. -/
theorem lift_pull_adjoint (C : X → Y → ℝ) (hC : ∀ x y, 0 ≤ C x y)
    (f : X → ℝ) (g : Y → ℝ) :
    (∑ y, colMarginal C y * lift C f y * g y) =
      ∑ x, rowMarginal C x * f x * pull C g x := by
  calc
    _ = ∑ y, ∑ x, C x y * f x * g y := by
      simp_rw [colMarginal_mul_lift C hC, Finset.sum_mul]
    _ = ∑ x, ∑ y, C x y * f x * g y := Finset.sum_comm
    _ = ∑ x, rowMarginal C x * f x * pull C g x := by
      apply Finset.sum_congr rfl
      intro x _
      have h := colMarginal_mul_lift (fun y x => C x y) (fun y x => hC x y) g x
      change rowMarginal C x * pull C g x = ∑ y, C x y * g y at h
      rw [mul_right_comm, h, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring

/-- The squared residual is the loss of squared L2 norm under conditioning. -/
theorem lift_residual_identity (C : X → Y → ℝ) (hC : ∀ x y, 0 ≤ C x y)
    (f : X → ℝ) :
    (∑ x, ∑ y, C x y * (f x - lift C f y) ^ 2) =
      (∑ x, rowMarginal C x * f x ^ 2) -
        ∑ y, colMarginal C y * lift C f y ^ 2 := by
  rw [Finset.sum_comm]
  have hfiber (y : Y) :
      (∑ x, C x y * (f x - lift C f y) ^ 2) =
        (∑ x, C x y * f x ^ 2) - colMarginal C y * lift C f y ^ 2 := by
    calc
      _ = (∑ x, C x y * f x ^ 2) -
          2 * (∑ x, C x y * f x) * lift C f y +
          colMarginal C y * lift C f y ^ 2 := by
        simp only [colMarginal, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [← colMarginal_mul_lift C hC f y]; ring
  simp_rw [hfiber, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [rowMarginal, Finset.sum_mul]

/-- Conditional expectation contracts the squared L2 norm, with marginal weights. -/
theorem lift_sq_le (C : X → Y → ℝ) (hC : ∀ x y, 0 ≤ C x y)
    (f : X → ℝ) :
    (∑ y, colMarginal C y * lift C f y ^ 2) ≤
      ∑ x, rowMarginal C x * f x ^ 2 := by
  have h : 0 ≤ ∑ x, ∑ y, C x y * (f x - lift C f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hC x y) (sq_nonneg _)
  rw [lift_residual_identity C hC f] at h
  exact sub_nonneg.mp h

/-- The coupling error identity of Section 3.2: for couplings `C` (lifting) and `C'` (sampling)
with the same marginals, `∑ C' (f - T_C f)² = ‖f‖² + ‖T_C f‖² - 2⟨f, T_{C'}^* T_C f⟩`, with the
norms weighted by the marginals. -/
theorem coupling_error_identity (C C' : X → Y → ℝ)
    (hC' : ∀ x y, 0 ≤ C' x y)
    (hrow : ∀ x, rowMarginal C' x = rowMarginal C x)
    (hcol : ∀ y, colMarginal C' y = colMarginal C y) (f : X → ℝ) :
    (∑ x, ∑ y, C' x y * (f x - lift C f y) ^ 2) =
      (∑ x, rowMarginal C x * f x ^ 2) +
      (∑ y, colMarginal C y * lift C f y ^ 2) -
      2 * ∑ x, rowMarginal C x * f x * pull C' (lift C f) x := by
  have hfirst : (∑ x, ∑ y, C' x y * f x ^ 2) =
      ∑ x, rowMarginal C x * f x ^ 2 := by
    simp_rw [← hrow]
    simp only [rowMarginal, Finset.sum_mul]
  have hsecond : (∑ x, ∑ y, C' x y * lift C f y ^ 2) =
      ∑ y, colMarginal C y * lift C f y ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [← hcol]
    simp only [colMarginal, Finset.sum_mul]
  have hcross : (∑ x, ∑ y, C' x y * f x * lift C f y) =
      ∑ x, rowMarginal C x * f x * pull C' (lift C f) x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← colMarginal_mul_lift C' hC']
    rw [lift_pull_adjoint C' hC']
    simp_rw [hrow]
  calc
    _ = (∑ x, ∑ y, C' x y * f x ^ 2) +
        (∑ x, ∑ y, C' x y * lift C f y ^ 2) -
        2 * ∑ x, ∑ y, C' x y * f x * lift C f y := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by rw [hfirst, hsecond, hcross]

/-- Section 3.2: the two-coupling squared error is at most twice `⟨f, (I - T_{C'}^* T_C) f⟩`,
with the source marginal as weight. -/
theorem coupling_error_le (C C' : X → Y → ℝ)
    (hC : ∀ x y, 0 ≤ C x y) (hC' : ∀ x y, 0 ≤ C' x y)
    (hrow : ∀ x, rowMarginal C' x = rowMarginal C x)
    (hcol : ∀ y, colMarginal C' y = colMarginal C y) (f : X → ℝ) :
    (∑ x, ∑ y, C' x y * (f x - lift C f y) ^ 2) ≤
      2 * ∑ x, rowMarginal C x * f x * (f x - pull C' (lift C f) x) := by
  rw [coupling_error_identity C C' hC' hrow hcol f]
  have h := lift_sq_le C hC f
  have hrhs : (∑ x, rowMarginal C x * f x * (f x - pull C' (lift C f) x)) =
      (∑ x, rowMarginal C x * f x ^ 2) -
        ∑ x, rowMarginal C x * f x * pull C' (lift C f) x := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hrhs]
  linarith

end Invariance.BKLM
