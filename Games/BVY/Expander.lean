import Games.Fortification.Fortifier
import Probability.FDist.Uniform
import Games.General.Basic

/-!
# Averages, variances, and spectral expanders

This file sets up the analytic notions used in the proof of Theorem 1.2 of Bavarian–Vidick–Yuen,
*Parallel repetition via fortification: analytic view and the quantum case* (arXiv:1603.05349):
expectations and variances, spectral expanders (Section 2.4 and Proposition 2.13), and bi-regular
question laws (Section 2.3).

* `expect μ u` is the expectation of `u` against a finite law `μ`, and `mean f` is the special
  case of the uniform law.  The estimates below all follow from one weighted Cauchy–Schwarz
  inequality, `sum_weight_mul_le`.
* A bipartite graph enters only through its **walk kernel**, `Games.Fortification.WalkKernel X W`:
  `step x w` is the probability that a random neighbour of the inner vertex `x` is the outer
  vertex `w`.  Its `col_sum` field is the bi-regularity the paper requires: the walk from the
  uniform law on `X` lands on the uniform law on `W` (`mean_pull`).
* `pull H h x = E_{w ∼ N(x)} h w` is the induced function on the inner side, the paper's
  `f : X → ℝ`.
* `HasVarianceContraction H lam` is the conclusion of Proposition 2.13: the walk contracts
  variance by `lam²`.  As with `Games.Fortification.HasSpectralContraction`, `λ`-expansion is
  defined by this inequality rather than by the singular values of the normalized adjacency
  matrix.  The two differ in normalization: `HasSpectralContraction` measures both sides with
  counting measure (so it is stated for `|X| = |W|`), whereas `HasVarianceContraction` normalizes
  each side by its own cardinality, as the laws `μ`, `μ'` of Proposition 2.13 do.
  `Games.BVY.SpectralBridge` compares the two.

`HasVarianceContraction H 1` holds for every walk kernel (`hasVarianceContraction_one`), so the
hypothesis is satisfiable at the top of its range; at `lam = 0` it says the walk mixes perfectly in
one step.

## References

* [BVY] M. Bavarian, T. Vidick, H. Yuen, *Parallel repetition via fortification: analytic view
  and the quantum case*, arXiv:1603.05349.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

/-! ## Weighted Cauchy–Schwarz -/

section CauchySchwarz

variable {ι : Type*} [Fintype ι]

/-- **Cauchy–Schwarz against a nonnegative weight.** -/
theorem sum_weight_mul_le (q U V : ι → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, q i * (U i * V i)) ≤
      Real.sqrt (∑ i, q i * U i ^ 2) * Real.sqrt (∑ i, q i * V i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
    (fun i => Real.sqrt (q i) * U i) (fun i => Real.sqrt (q i) * V i)
  have e1 : ∀ i : ι, (Real.sqrt (q i) * U i) * (Real.sqrt (q i) * V i) = q i * (U i * V i) := by
    intro i
    calc (Real.sqrt (q i) * U i) * (Real.sqrt (q i) * V i)
        = (Real.sqrt (q i) * Real.sqrt (q i)) * (U i * V i) := by ring
      _ = q i * (U i * V i) := by rw [Real.mul_self_sqrt (hq i)]
  have e2 : ∀ i : ι, (Real.sqrt (q i) * U i) ^ 2 = q i * U i ^ 2 := by
    intro i
    rw [mul_pow, Real.sq_sqrt (hq i)]
  have e3 : ∀ i : ι, (Real.sqrt (q i) * V i) ^ 2 = q i * V i ^ 2 := by
    intro i
    rw [mul_pow, Real.sq_sqrt (hq i)]
  rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_congr rfl (fun i _ => e2 i),
    Finset.sum_congr rfl (fun i _ => e3 i)] at h
  exact h

end CauchySchwarz

/-! ## Expectation against a finite law -/

section Expect

variable {Ω : Type*} [Fintype Ω]

/-- The expectation of a real function against a finite law. -/
def expect (μ : FDist Ω) (u : Ω → ℝ) : ℝ := ∑ o, (μ.p o : ℝ) * u o

theorem expect_nonneg (μ : FDist Ω) {u : Ω → ℝ} (hu : ∀ o, 0 ≤ u o) : 0 ≤ expect μ u :=
  Finset.sum_nonneg fun o _ => mul_nonneg (NNReal.coe_nonneg _) (hu o)

theorem expect_mono (μ : FDist Ω) {u v : Ω → ℝ} (h : ∀ o, u o ≤ v o) :
    expect μ u ≤ expect μ v :=
  Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h o) (NNReal.coe_nonneg _)

theorem sum_coe_p (μ : FDist Ω) : (∑ o, (μ.p o : ℝ)) = 1 := by
  rw [show (∑ o, (μ.p o : ℝ)) = ((∑ o, μ.p o : NNReal) : ℝ) from (NNReal.coe_sum _ _).symm,
    μ.mass_one]
  norm_num

@[simp]
theorem expect_const (μ : FDist Ω) (c : ℝ) : expect μ (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, sum_coe_p, one_mul]

theorem expect_add (μ : FDist Ω) (u v : Ω → ℝ) :
    expect μ (fun o => u o + v o) = expect μ u + expect μ v := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => by ring

theorem expect_sub (μ : FDist Ω) (u v : Ω → ℝ) :
    expect μ (fun o => u o - v o) = expect μ u - expect μ v := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun o _ => by ring

theorem expect_const_mul (μ : FDist Ω) (c : ℝ) (u : Ω → ℝ) :
    expect μ (fun o => c * u o) = c * expect μ u := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => by ring

/-- Cauchy–Schwarz for an expectation. -/
theorem expect_mul_le (μ : FDist Ω) (u v : Ω → ℝ) :
    expect μ (fun o => u o * v o) ≤
      Real.sqrt (expect μ (fun o => u o ^ 2)) * Real.sqrt (expect μ (fun o => v o ^ 2)) :=
  sum_weight_mul_le (fun o => (μ.p o : ℝ)) u v (fun _ => NNReal.coe_nonneg _)

/-- The absolute value of an expectation is at most the expectation of the absolute value. -/
theorem abs_expect_le (μ : FDist Ω) (u : Ω → ℝ) : |expect μ u| ≤ expect μ (fun o => |u o|) := by
  unfold expect
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun o _ => ?_
  rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg (μ.p o))]

/-- `E|u| ≤ √(E u²)`: Cauchy–Schwarz against the constant function `1`. -/
theorem expect_abs_le_sqrt (μ : FDist Ω) (u : Ω → ℝ) :
    expect μ (fun o => |u o|) ≤ Real.sqrt (expect μ (fun o => u o ^ 2)) := by
  have h := expect_mul_le μ (fun o => |u o|) (fun _ => (1 : ℝ))
  have e1 : expect μ (fun o => |u o| * 1) = expect μ (fun o => |u o|) := by
    unfold expect
    exact Finset.sum_congr rfl fun o _ => by ring
  have e2 : expect μ (fun o => |u o| ^ 2) = expect μ (fun o => u o ^ 2) := by
    unfold expect
    exact Finset.sum_congr rfl fun o _ => by dsimp only; rw [sq_abs]
  have e3 : expect μ (fun _ : Ω => (1 : ℝ) ^ 2) = 1 := by
    simp
  rw [e1, e2, e3, Real.sqrt_one, mul_one] at h
  exact h

/-- A product of expectations of absolute values, bounded by Cauchy–Schwarz. -/
theorem expect_abs_mul_le (μ : FDist Ω) (u v : Ω → ℝ) :
    expect μ (fun o => |u o * v o|) ≤
      Real.sqrt (expect μ (fun o => u o ^ 2)) * Real.sqrt (expect μ (fun o => v o ^ 2)) := by
  have h := expect_mul_le μ (fun o => |u o|) (fun o => |v o|)
  have e1 : expect μ (fun o => |u o| * |v o|) = expect μ (fun o => |u o * v o|) := by
    unfold expect
    exact Finset.sum_congr rfl fun o _ => by dsimp only; rw [abs_mul]
  have e2 : expect μ (fun o => |u o| ^ 2) = expect μ (fun o => u o ^ 2) := by
    unfold expect
    exact Finset.sum_congr rfl fun o _ => by dsimp only; rw [sq_abs]
  have e3 : expect μ (fun o => |v o| ^ 2) = expect μ (fun o => v o ^ 2) := by
    unfold expect
    exact Finset.sum_congr rfl fun o _ => by dsimp only; rw [sq_abs]
  rw [e1, e2, e3] at h
  exact h

end Expect

/-! ## The uniform average -/

section Mean

variable {T : Type*} [Fintype T] [Nonempty T]

/-- The uniform average of a real function on a finite type. -/
def mean (f : T → ℝ) : ℝ := expect (FDist.uniform T) f

theorem mean_eq_sum_div (f : T → ℝ) : mean f = (∑ t, f t) / (Fintype.card T : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold mean expect
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [FDist.uniform_apply]
  push_cast
  rw [inv_mul_eq_div]

theorem sum_eq_card_mul_mean (f : T → ℝ) : (∑ t, f t) = (Fintype.card T : ℝ) * mean f := by
  have hcard : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mean_eq_sum_div]
  field_simp

theorem mean_nonneg {f : T → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ mean f := expect_nonneg _ hf

theorem mean_mono {f g : T → ℝ} (h : ∀ t, f t ≤ g t) : mean f ≤ mean g := expect_mono _ h

@[simp] theorem mean_const (c : ℝ) : mean (fun _ : T => c) = c := expect_const _ c

theorem mean_sub (f g : T → ℝ) : mean (fun t => f t - g t) = mean f - mean g := expect_sub _ f g

theorem mean_const_mul (c : ℝ) (f : T → ℝ) : mean (fun t => c * f t) = c * mean f :=
  expect_const_mul _ c f

theorem mean_abs_le_sqrt (f : T → ℝ) :
    mean (fun t => |f t|) ≤ Real.sqrt (mean (fun t => f t ^ 2)) := expect_abs_le_sqrt _ f

theorem abs_mean_le_sqrt (f : T → ℝ) : |mean f| ≤ Real.sqrt (mean (fun t => f t ^ 2)) :=
  (abs_expect_le _ f).trans (mean_abs_le_sqrt f)

theorem mean_sq_nonneg (f : T → ℝ) : 0 ≤ mean (fun t => f t ^ 2) :=
  mean_nonneg fun _ => sq_nonneg _

/-- The variance of a function under the uniform law. -/
def var (f : T → ℝ) : ℝ := mean (fun t => (f t - mean f) ^ 2)

theorem var_nonneg (f : T → ℝ) : 0 ≤ var f := mean_nonneg fun _ => sq_nonneg _

/-- `Var f = E f² − (E f)²`. -/
theorem var_eq (f : T → ℝ) : var f = mean (fun t => f t ^ 2) - (mean f) ^ 2 := by
  have hexp : ∀ t : T, (f t - mean f) ^ 2 = f t ^ 2 - 2 * mean f * f t + (mean f) ^ 2 := by
    intro t; ring
  unfold var
  rw [mean_eq_sum_div, Finset.sum_congr rfl fun t _ => hexp t]
  have hcard : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [sum_eq_card_mul_mean (fun t => f t ^ 2), sum_eq_card_mul_mean f]
  field_simp
  ring

/-- The variance is at most the second moment. -/
theorem var_le_mean_sq (f : T → ℝ) : var f ≤ mean (fun t => f t ^ 2) := by
  rw [var_eq]
  nlinarith [sq_nonneg (mean f)]

end Mean

/-! ## Walk kernels: the induced function on the inner side -/

section Pull

variable {X W : Type*} [Fintype X] [Fintype W]

/-- **The function induced on the inner side by a walk kernel**: `pull H h x = E_{w ∼ N(x)} h w`.
This is the paper's abuse of notation `f : x ↦ E_{x' ∼ N(x)} f(x')`. -/
def pull (H : WalkKernel X W) (h : W → ℝ) : X → ℝ := fun x => ∑ w, H.step x w * h w

theorem pull_const (H : WalkKernel X W) (c : ℝ) (x : X) : pull H (fun _ => c) x = c := by
  unfold pull
  rw [← Finset.sum_mul, H.row_sum x, one_mul]

theorem pull_sub (H : WalkKernel X W) (h : W → ℝ) (c : ℝ) (x : X) :
    pull H (fun w => h w - c) x = pull H h x - c := by
  unfold pull
  have hexp : ∀ w : W, H.step x w * (h w - c) = H.step x w * h w - H.step x w * c := by
    intro w; ring
  rw [Finset.sum_congr rfl fun w _ => hexp w, Finset.sum_sub_distrib, ← Finset.sum_mul,
    H.row_sum x, one_mul]

variable [Nonempty X] [Nonempty W]

/-- **Bi-regularity of the walk kernel, in the form the estimates use**: the uniform average of an
induced function is the uniform average of the original.  (This follows from
`WalkKernel.col_sum`, the paper's requirement that `μ'` be the uniform law on the outer side.) -/
theorem mean_pull (H : WalkKernel X W) (h : W → ℝ) : mean (pull H h) = mean h := by
  classical
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hW : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ x : X, pull H h x) = ((Fintype.card X : ℝ) / (Fintype.card W : ℝ)) * ∑ w, h w := by
    unfold pull
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, H.col_sum w]
  rw [mean_eq_sum_div, mean_eq_sum_div, hsum]
  field_simp

/-- **Jensen for the walk**: pulling back never increases the second moment.  Equivalently,
`HasVarianceContraction H 1` holds for every walk kernel. -/
theorem pull_sq_le (H : WalkKernel X W) (h : W → ℝ) :
    mean (fun x => (pull H h x) ^ 2) ≤ mean (fun w => (h w) ^ 2) := by
  classical
  have hpt : ∀ x : X, (pull H h x) ^ 2 ≤ pull H (fun w => (h w) ^ 2) x := by
    intro x
    have hcs := sum_weight_mul_le (fun w => H.step x w) h (fun _ => (1 : ℝ))
      (fun w => H.nonneg x w)
    have e1 : (∑ w, H.step x w * (h w * 1)) = pull H h x := by
      unfold pull
      exact Finset.sum_congr rfl fun w _ => by ring
    have e2 : (∑ w, H.step x w * (1 : ℝ) ^ 2) = 1 := by
      rw [Finset.sum_congr rfl fun w _ => by ring, H.row_sum x]
    have e3 : (∑ w, H.step x w * (h w) ^ 2) = pull H (fun w => (h w) ^ 2) x := rfl
    rw [e1, e2, e3, Real.sqrt_one, mul_one] at hcs
    have habs : |pull H h x| ≤ Real.sqrt (pull H (fun w => (h w) ^ 2) x) := by
      rw [abs_le]
      constructor
      · have hcs' := sum_weight_mul_le (fun w => H.step x w) (fun w => -h w) (fun _ => (1 : ℝ))
          (fun w => H.nonneg x w)
        have f1 : (∑ w, H.step x w * (-h w * 1)) = -pull H h x := by
          unfold pull
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun w _ => by ring
        have f2 : (∑ w, H.step x w * (-h w) ^ 2) = pull H (fun w => (h w) ^ 2) x := by
          refine Finset.sum_congr rfl fun w _ => by ring
        have f3 : (∑ w, H.step x w * (1 : ℝ) ^ 2) = 1 := by
          rw [Finset.sum_congr rfl fun w _ => by ring, H.row_sum x]
        rw [f1, f2, f3, Real.sqrt_one, mul_one] at hcs'
        linarith
      · exact hcs
    have hnn : 0 ≤ pull H (fun w => (h w) ^ 2) x :=
      Finset.sum_nonneg fun w _ => mul_nonneg (H.nonneg x w) (sq_nonneg _)
    calc (pull H h x) ^ 2 = |pull H h x| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (pull H (fun w => (h w) ^ 2) x)) ^ 2 := by
          have := abs_nonneg (pull H h x)
          nlinarith [habs, Real.sqrt_nonneg (pull H (fun w => (h w) ^ 2) x)]
      _ = pull H (fun w => (h w) ^ 2) x := Real.sq_sqrt hnn
  calc mean (fun x => (pull H h x) ^ 2) ≤ mean (pull H (fun w => (h w) ^ 2)) := mean_mono hpt
    _ = mean (fun w => (h w) ^ 2) := mean_pull H _

/-- **`λ`-expansion in the form of Proposition 2.13 of [BVY]**: for every mean-zero `h : W → ℝ`,
`E_x (pull H h x)² ≤ λ² E_w (h w)²`, with each side normalized by its own cardinality.

As with `Games.Fortification.HasSpectralContraction`, this inequality is the definition of
expansion; it is not derived from the singular values of the normalized adjacency matrix. -/
def HasVarianceContraction (H : WalkKernel X W) (lam : ℝ) : Prop :=
  ∀ h : W → ℝ, mean h = 0 →
    mean (fun x => (pull H h x) ^ 2) ≤ lam ^ 2 * mean (fun w => (h w) ^ 2)

/-- Every walk kernel contracts variance by `1`, so `HasVarianceContraction` is satisfiable. -/
theorem hasVarianceContraction_one (H : WalkKernel X W) : HasVarianceContraction H 1 := by
  intro h _
  simpa using pull_sq_le H h

/-- **Proposition 2.13 of [BVY], for arbitrary functions**: the variance of the induced function is
at most `λ²` times the variance of the original. -/
theorem var_pull_le {H : WalkKernel X W} {lam : ℝ} (hc : HasVarianceContraction H lam)
    (h : W → ℝ) : var (pull H h) ≤ lam ^ 2 * var h := by
  classical
  set m := mean h with hm
  have hzero : mean (fun w => h w - m) = 0 := by
    rw [mean_sub, mean_const, hm]; ring
  have hkey := hc (fun w => h w - m) hzero
  have e1 : (fun x => (pull H (fun w => h w - m) x) ^ 2) =
      fun x => (pull H h x - m) ^ 2 := by
    funext x
    rw [pull_sub H h m x]
  have e2 : mean (pull H h) = m := mean_pull H h
  rw [e1] at hkey
  unfold var
  rw [e2]
  exact hkey

end Pull

/-! ## Bi-regular games -/

section Biregular

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- **A bi-regular question law** (Section 2.3 of [BVY]): both marginals are uniform. -/
def IsBiregular (μ : FDist (X × Y)) : Prop :=
  (∀ x : X, (∑ y, (μ.p (x, y) : ℝ)) = 1 / (Fintype.card X : ℝ)) ∧
    (∀ y : Y, (∑ x, (μ.p (x, y) : ℝ)) = 1 / (Fintype.card Y : ℝ))

omit [Nonempty Y] in
/-- Against a bi-regular law, a function of Alice's question has its uniform average. -/
theorem expect_left {μ : FDist (X × Y)} (hμ : IsBiregular μ) (h : X → ℝ) :
    expect μ (fun z => h z.1) = mean h := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold expect
  rw [Fintype.sum_prod_type, mean_eq_sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (∑ y : Y, (μ.p (x, y) : ℝ) * h x) = (∑ y : Y, (μ.p (x, y) : ℝ)) * h x from by
    rw [Finset.sum_mul], hμ.1 x]
  ring

omit [Nonempty X] in
/-- Against a bi-regular law, a function of Bob's question has its uniform average. -/
theorem expect_right {μ : FDist (X × Y)} (hμ : IsBiregular μ) (h : Y → ℝ) :
    expect μ (fun z => h z.2) = mean h := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold expect
  rw [Fintype.sum_prod_type, Finset.sum_comm, mean_eq_sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show (∑ x : X, (μ.p (x, y) : ℝ) * h y) = (∑ x : X, (μ.p (x, y) : ℝ)) * h y from by
    rw [Finset.sum_mul], hμ.2 y]
  ring

end Biregular

end

end Games.BVY
