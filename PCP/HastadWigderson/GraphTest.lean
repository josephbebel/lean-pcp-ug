import PCP.Hastad.Fourier
import Boolean.Fourier.Walsh
import Boolean.Fourier.Basis

/-!
# Håstad–Wigderson graph tests for linearity over `𝔽₂`

This file formalizes Section 3 of Håstad and Wigderson, "Simple analysis of graph tests for
linearity and PCP" (2006), for Boolean functions on the cube.

The starting point is Lemma 3.1: for three real-valued functions `f, g, h` on the Boolean cube,
the uniform expectation of `f(x · y) · g(x) · h(y)` is the diagonal sum of products of Fourier
coefficients

```
E_{x,y} [f(x · y) · g(x) · h(y)] = ∑_S f̂(S) · ĝ(S) · ĥ(S)
```

(`cube_avg_three_eq_sum_fhat`). The proof substitutes the Fourier expansion
`f = ∑_S f̂(S) χ_S` (`Boolean.Cube.fourier_expand`), uses multiplicativity of Walsh characters
(`χ_S(x · y) = χ_S(x) · χ_S(y)`, `PCP.Hastad.Fourier.chi_mul_cube`), and collapses the
`y`-average with `PCP.Hastad.Fourier.cube_avg_mul_chi_eq_fhat`. Cauchy–Schwarz and Parseval then
give `|E_{x,y} [f(xy) g(x) h(y)]| ≤ max_S |f̂(S)| · ‖g‖₂ · ‖h‖₂` (`abs_cube_avg_three_le`).

## Main results

* `blr_acceptance_le`: the single-edge BLR test accepts with probability at most `1/2 + d/2`.
* `abs_kCubeAvg_blr_prod_le_of_pm_one`: the multi-variable form of Lemma 3.1.
* `graphTestAcceptance_le`: Theorem 3.2, the graph test accepts with probability at most
  `2^{-|E|} + d(f)`.
* `abs_kCubeAvg_blr_prod_with_matching_le`: Lemma 3.4, the bound `d(f)^m` for edge sets
  containing an induced matching of size `m`.
* `graphTestAcceptance_le_via_matching_threshold`: a form of Lemma 3.6, with the Chernoff
  count replaced by an elementary binomial estimate (`chernoff_binomial_partial_sum`).

## References

* [HW06] J. Håstad and A. Wigderson, *Simple analysis of graph tests for linearity and PCP*.
-/

namespace PCP.HastadWigderson
section
namespace GraphTest
open PCP.Hastad

open scoped BigOperators

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
**Håstad–Wigderson 3-function Fourier identity** (Lemma 3.1 of [HW06]).

For three real-valued functions on the Boolean cube `Ω α`,
```
E_{x,y} [f(x · y) · g(x) · h(y)] = ∑_S f̂(S) · ĝ(S) · ĥ(S).
```

When `g, h` are `±1`-valued, `‖g‖₂ = ‖h‖₂ = 1`, and Cauchy–Schwarz with Parseval bounds the
right side by `max_S |f̂(S)| = d(f)` (`abs_cube_avg_three_le_of_pm_one`).
-/
theorem cube_avg_three_eq_sum_fhat (f g h : Boolean.Cube.Ω α → ℝ) :
    Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
          f (BoolCube.mul x y) * g x * h y)) =
      ∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.fhat g S * Boolean.Cube.fhat h S := by
  classical
  -- Step 1.  Replace `f(x · y)` by its Fourier expansion
  -- `∑_S f̂(S) · χ_S(x · y) = ∑_S f̂(S) · χ_S(x) · χ_S(y)`.
  have hf_expand :
      ∀ x y : Boolean.Cube.Ω α,
        f (BoolCube.mul x y) =
          ∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.χ S x * Boolean.Cube.χ S y := by
    intro x y
    have hpoint : f (BoolCube.mul x y)
        = ∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.χ S (BoolCube.mul x y) :=
      congrFun (Boolean.Cube.fourier_expand f) (BoolCube.mul x y)
    have hmul :
        (∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.χ S (BoolCube.mul x y))
          = ∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.χ S x * Boolean.Cube.χ S y := by
      refine Finset.sum_congr rfl ?_
      intro S _hS
      rw [Fourier.chi_mul_cube]; ring
    exact hpoint.trans hmul
  -- Step 2.  Use the expansion pointwise, then move sums and constants
  --         through the cube averages.
  -- Inner expectation: `E_y [f(xy) g(x) h(y)] = g(x) * ∑_S f̂(S) χ_S(x) * ĥ(S)`.
  have hinner : ∀ x : Boolean.Cube.Ω α,
      Boolean.Cube.avg (ι := α) (fun y => f (BoolCube.mul x y) * g x * h y) =
        g x *
          ∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.fhat h S * Boolean.Cube.χ S x := by
    intro x
    have hrw :
        (fun y : Boolean.Cube.Ω α => f (BoolCube.mul x y) * g x * h y)
          = (fun y =>
              g x *
                ∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.χ S x * (Boolean.Cube.χ S y * h y)) := by
      funext y
      rw [hf_expand x y]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro S _hS
      ring
    rw [hrw]
    rw [Fourier.cube_avg_const_mul]
    rw [Fourier.cube_avg_sum]
    -- For each S, the y-average factors as `(fhat f S * χ S x) * fhat h S`.
    have hsum :
        (∑ S : Finset α,
            Boolean.Cube.avg (ι := α)
              (fun y : Boolean.Cube.Ω α =>
                Boolean.Cube.fhat f S * Boolean.Cube.χ S x * (Boolean.Cube.χ S y * h y))) =
          ∑ S : Finset α,
            Boolean.Cube.fhat f S * Boolean.Cube.fhat h S * Boolean.Cube.χ S x := by
      refine Finset.sum_congr rfl ?_
      intro S _hS
      rw [show
        (fun y : Boolean.Cube.Ω α =>
          Boolean.Cube.fhat f S * Boolean.Cube.χ S x * (Boolean.Cube.χ S y * h y))
          = (fun y =>
              (Boolean.Cube.fhat f S * Boolean.Cube.χ S x) * (h y * Boolean.Cube.χ S y)) from by
        funext y; ring]
      rw [Fourier.cube_avg_const_mul]
      rw [Fourier.cube_avg_mul_chi_eq_fhat]
      ring
    rw [hsum]
  -- Step 3.  Substitute the inner expectation into the outer cube average.
  rw [show
    (fun x : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
          f (BoolCube.mul x y) * g x * h y))
      = (fun x =>
          g x *
            ∑ S : Finset α,
              Boolean.Cube.fhat f S * Boolean.Cube.fhat h S * Boolean.Cube.χ S x) from by
    funext x; exact hinner x]
  -- Step 4.  Pull the sum through the outer x-average; each S-term is
  --          `(fhat f S * fhat h S) * fhat g S`.
  rw [show
    (fun x : Boolean.Cube.Ω α =>
        g x *
          ∑ S : Finset α,
            Boolean.Cube.fhat f S * Boolean.Cube.fhat h S * Boolean.Cube.χ S x)
      = (fun x =>
          ∑ S : Finset α,
            Boolean.Cube.fhat f S * Boolean.Cube.fhat h S * (g x * Boolean.Cube.χ S x)) from by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro S _hS
    ring]
  rw [Fourier.cube_avg_sum]
  -- Each summand: `avg (g · χ S) = fhat g S`.
  refine Finset.sum_congr rfl ?_
  intro S _hS
  rw [show
    (fun x : Boolean.Cube.Ω α =>
      Boolean.Cube.fhat f S * Boolean.Cube.fhat h S * (g x * Boolean.Cube.χ S x))
      = (fun x =>
          (Boolean.Cube.fhat f S * Boolean.Cube.fhat h S) * (g x * Boolean.Cube.χ S x)) from by
    funext x; ring]
  rw [Fourier.cube_avg_const_mul]
  rw [Fourier.cube_avg_mul_chi_eq_fhat]
  ring

/--
**Håstad–Wigderson Lemma 3.1** (absolute-value form).

If every Fourier coefficient of `f` is bounded by `d` in absolute value, then
the 3-function expectation is bounded by `d · ‖g‖₂ · ‖h‖₂`.

Combined with the linearity-test reduction (fixing all but two cube coordinates
in the graph-test product), this yields the bound `2^{-|E|} + d(f)` on the
acceptance probability of the BLR graph test (Theorem 3.2 of [HW06]).
-/
theorem abs_cube_avg_three_le {d : ℝ} (f g h : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ S : Finset α, |Boolean.Cube.fhat f S| ≤ d) :
    |Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
          f (BoolCube.mul x y) * g x * h y))| ≤
      d * Real.sqrt (Boolean.Cube.ip g g) * Real.sqrt (Boolean.Cube.ip h h) := by
  classical
  rw [cube_avg_three_eq_sum_fhat]
  -- Step 1: pass absolute value inside the sum.
  have habs_sum :
      |∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.fhat g S * Boolean.Cube.fhat h S| ≤
        ∑ S : Finset α, |Boolean.Cube.fhat f S * Boolean.Cube.fhat g S * Boolean.Cube.fhat h S| :=
    Finset.abs_sum_le_sum_abs _ _
  -- Step 2: bound `|fhat f S| ≤ d` pointwise.
  have hbound :
      ∑ S : Finset α, |Boolean.Cube.fhat f S * Boolean.Cube.fhat g S * Boolean.Cube.fhat h S| ≤
        ∑ S : Finset α, d * |Boolean.Cube.fhat g S * Boolean.Cube.fhat h S| := by
    refine Finset.sum_le_sum ?_
    intro S _hS
    -- Reassociate: |a*b*c| = |a| * |b*c|, then bound |a| ≤ d.
    have hreassoc :
        Boolean.Cube.fhat f S * Boolean.Cube.fhat g S * Boolean.Cube.fhat h S =
          Boolean.Cube.fhat f S * (Boolean.Cube.fhat g S * Boolean.Cube.fhat h S) := by ring
    rw [hreassoc, abs_mul]
    have hg_abs : 0 ≤ |Boolean.Cube.fhat g S * Boolean.Cube.fhat h S| := abs_nonneg _
    exact mul_le_mul_of_nonneg_right (hf S) hg_abs
  -- Step 3: factor out `d` and bound `Σ |fhat g · fhat h| ≤ √(Σ (fhat g)²) · √(Σ (fhat h)²)`
  -- via finite Cauchy–Schwarz.
  have hcs :
      ∑ S : Finset α, |Boolean.Cube.fhat g S * Boolean.Cube.fhat h S| ≤
        Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2) *
          Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2) := by
    -- Cauchy–Schwarz: (Σ |a_S * b_S|)² ≤ (Σ a_S²)(Σ b_S²).
    have hSq :
        (∑ S : Finset α, |Boolean.Cube.fhat g S * Boolean.Cube.fhat h S|) ^ 2 ≤
          (∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2) *
            (∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2) := by
      have hAbs :
          (∑ S : Finset α, |Boolean.Cube.fhat g S * Boolean.Cube.fhat h S|) =
            ∑ S : Finset α, |Boolean.Cube.fhat g S| * |Boolean.Cube.fhat h S| := by
        refine Finset.sum_congr rfl ?_
        intro S _hS
        rw [abs_mul]
      rw [hAbs]
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset α))
        (fun S => |Boolean.Cube.fhat g S|) (fun S => |Boolean.Cube.fhat h S|)
      have hsq_g :
          ∑ S : Finset α, (|Boolean.Cube.fhat g S|) ^ 2 =
            ∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro S _hS
        exact sq_abs _
      have hsq_h :
          ∑ S : Finset α, (|Boolean.Cube.fhat h S|) ^ 2 =
            ∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro S _hS
        exact sq_abs _
      rw [hsq_g, hsq_h] at this
      exact this
    have hsum_nonneg :
        0 ≤ ∑ S : Finset α, |Boolean.Cube.fhat g S * Boolean.Cube.fhat h S| :=
      Finset.sum_nonneg (fun S _ => abs_nonneg _)
    have hg_sq_nonneg :
        0 ≤ ∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2 :=
      Finset.sum_nonneg (fun S _ => sq_nonneg _)
    have hh_sq_nonneg :
        0 ≤ ∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2 :=
      Finset.sum_nonneg (fun S _ => sq_nonneg _)
    have hsqrt_prod_nonneg :
        0 ≤ Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2) *
              Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    -- From the squared bound, deduce the linear one.
    have hsq_rhs :
        (Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2) *
            Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2)) ^ 2 =
          (∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2) *
            (∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hg_sq_nonneg, Real.sq_sqrt hh_sq_nonneg]
    have hSq' :
        (∑ S : Finset α, |Boolean.Cube.fhat g S * Boolean.Cube.fhat h S|) ^ 2 ≤
          (Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2) *
              Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2)) ^ 2 := by
      rw [hsq_rhs]; exact hSq
    have := abs_le_of_sq_le_sq' hSq' hsqrt_prod_nonneg
    exact (abs_of_nonneg hsum_nonneg).symm ▸ this.2
  -- Step 4: identify `Σ_S (fhat g S)² = ip g g` (Parseval).
  have hparseval_g :
      ∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2 = Boolean.Cube.ip g g := by
    simpa [Boolean.Cube.fhat] using Boolean.Cube.parseval g
  have hparseval_h :
      ∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2 = Boolean.Cube.ip h h := by
    simpa [Boolean.Cube.fhat] using Boolean.Cube.parseval h
  have hd_nonneg : 0 ≤ d := by
    have h0 : (0 : ℝ) ≤ |Boolean.Cube.fhat f ∅| := abs_nonneg _
    exact h0.trans (hf ∅)
  have hsqrt_prod_nonneg :
      0 ≤ Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2) *
            Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    |∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.fhat g S * Boolean.Cube.fhat h S|
        ≤ ∑ S : Finset α, |Boolean.Cube.fhat f S * Boolean.Cube.fhat g S * Boolean.Cube.fhat h S| :=
          habs_sum
    _ ≤ ∑ S : Finset α, d * |Boolean.Cube.fhat g S * Boolean.Cube.fhat h S| := hbound
    _ = d * ∑ S : Finset α, |Boolean.Cube.fhat g S * Boolean.Cube.fhat h S| := by
          rw [← Finset.mul_sum]
    _ ≤ d *
          (Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat g S) ^ 2) *
            Real.sqrt (∑ S : Finset α, (Boolean.Cube.fhat h S) ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hcs hd_nonneg
    _ = d * Real.sqrt (Boolean.Cube.ip g g) * Real.sqrt (Boolean.Cube.ip h h) := by
          rw [hparseval_g, hparseval_h]; ring

/-- A `±1`-valued function on the cube has unit `L²`-norm: `⟪f, f⟫ = 1`. -/
theorem ip_self_eq_one_of_sq_eq_one {f : Boolean.Cube.Ω α → ℝ}
    (hf : ∀ x, f x * f x = 1) : Boolean.Cube.ip f f = 1 := by
  classical
  unfold Boolean.Cube.ip Boolean.Cube.avg
  have hsum : (∑ x : Boolean.Cube.Ω α, f x * f x) = (Fintype.card (Boolean.Cube.Ω α) : ℝ) := by
    have hpt : (fun x : Boolean.Cube.Ω α => f x * f x) = (fun _ => (1 : ℝ)) := by
      funext x; exact hf x
    rw [hpt]; simp
  have hcard_ne : (Fintype.card (Boolean.Cube.Ω α) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Boolean.Cube.Ω α) ≠ 0)
  rw [hsum]; field_simp [hcard_ne]

/--
**Håstad–Wigderson Lemma 3.1** (`±1`-valued form, as stated in [HW06]).

For three `±1`-valued functions `f, g, h : Ω α → ℝ` on the Boolean cube, with
`d(f) := max_S |f̂(S)|`,
```
|E_{x,y} [f(x · y) · g(x) · h(y)]| ≤ d(f).
```

This is the form used in the paper's graph-test analysis: after fixing all
but two coordinates of the graph product, the residual expectation has
exactly this shape with `f` the original Boolean function and `g, h` products
of `f`-values that are themselves `±1`-valued.
-/
theorem abs_cube_avg_three_le_of_pm_one {d : ℝ} (f g h : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ S : Finset α, |Boolean.Cube.fhat f S| ≤ d)
    (hg : ∀ x, g x * g x = 1) (hh : ∀ x, h x * h x = 1) :
    |Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
          f (BoolCube.mul x y) * g x * h y))| ≤ d := by
  have hmain := abs_cube_avg_three_le f g h hf
  rw [ip_self_eq_one_of_sq_eq_one hg, ip_self_eq_one_of_sq_eq_one hh,
      Real.sqrt_one] at hmain
  simpa using hmain

/-- Average of a constant function is the constant. -/
private lemma cube_avg_const (c : ℝ) :
    Boolean.Cube.avg (ι := α) (fun _ : Boolean.Cube.Ω α => c) = c := by
  unfold Boolean.Cube.avg
  have hcard_ne : (Fintype.card (Boolean.Cube.Ω α) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Boolean.Cube.Ω α) ≠ 0)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `avg (c + f x) = c + avg f`. -/
private lemma cube_avg_const_add (c : ℝ) (f : Boolean.Cube.Ω α → ℝ) :
    Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α => c + f x) = c + Boolean.Cube.avg (ι := α) f := by
  have := Boolean.Cube.avg_linear (1 : ℝ) f (fun _ : Boolean.Cube.Ω α => c)
  simp only [one_mul] at this
  have hpt :
      (fun x : Boolean.Cube.Ω α => c + f x) = (fun x => f x + c) := by
    funext x; ring
  rw [hpt, this, cube_avg_const]; ring

/-- Binary linearity of the cube average: `avg (f + g) = avg f + avg g`. -/
private lemma cube_avg_add (f g : Boolean.Cube.Ω α → ℝ) :
    Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α => f x + g x) =
      Boolean.Cube.avg (ι := α) f + Boolean.Cube.avg (ι := α) g := by
  have h := Boolean.Cube.avg_linear (1 : ℝ) f g
  simpa using h

/-- Triply iterated average of a constant is the constant. -/
private lemma cube_avg_iter3_const (c : ℝ) :
    Boolean.Cube.avg (ι := α) (fun _x1 : Boolean.Cube.Ω α =>
      Boolean.Cube.avg (ι := α) (fun _x2 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun _x3 : Boolean.Cube.Ω α => c))) = c := by
  have h3 : Boolean.Cube.avg (ι := α) (fun _x3 : Boolean.Cube.Ω α => c) = c := cube_avg_const c
  have h2 : Boolean.Cube.avg (ι := α) (fun _x2 : Boolean.Cube.Ω α =>
      Boolean.Cube.avg (ι := α) (fun _x3 : Boolean.Cube.Ω α => c)) = c := by
    rw [show (fun _x2 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun _x3 : Boolean.Cube.Ω α => c)) =
          (fun _x2 : Boolean.Cube.Ω α => c) from by funext; exact h3]
    exact cube_avg_const c
  rw [show (fun _x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun _x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun _x3 : Boolean.Cube.Ω α => c))) =
          (fun _x1 : Boolean.Cube.Ω α => c) from by funext; exact h2]
  exact cube_avg_const c

/-- Triply iterated average distributes over binary addition. -/
private lemma cube_avg_iter3_add
    (F G : Boolean.Cube.Ω α → Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ) :
    Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
      Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α => F x1 x2 x3 + G x1 x2 x3))) =
      Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3))) +
      Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => G x1 x2 x3))) := by
  -- Inner: avg over x3 distributes
  have inner : ∀ x1 x2 : Boolean.Cube.Ω α,
      Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α => F x1 x2 x3 + G x1 x2 x3) =
        Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3) +
          Boolean.Cube.avg (ι := α) (fun x3 => G x1 x2 x3) := fun x1 x2 =>
    cube_avg_add (fun x3 => F x1 x2 x3) (fun x3 => G x1 x2 x3)
  -- Middle: avg over x2 distributes (applied after rewriting inner)
  have hmid_pt :
      (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3 + G x1 x2 x3))) =
      (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3) +
          Boolean.Cube.avg (ι := α) (fun x3 => G x1 x2 x3))) := by
    funext x1; apply congrArg; funext x2; exact inner x1 x2
  rw [hmid_pt]
  have middle : ∀ x1 : Boolean.Cube.Ω α,
      Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3) +
          Boolean.Cube.avg (ι := α) (fun x3 => G x1 x2 x3)) =
        Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3)) +
          Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 => G x1 x2 x3)) := fun x1 =>
    cube_avg_add
      (fun x2 => Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3))
      (fun x2 => Boolean.Cube.avg (ι := α) (fun x3 => G x1 x2 x3))
  have houter_pt :
      (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3) +
            Boolean.Cube.avg (ι := α) (fun x3 => G x1 x2 x3))) =
      (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3)) +
          Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 => G x1 x2 x3))) := by
    funext x1; exact middle x1
  rw [houter_pt]
  exact cube_avg_add
    (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
      Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3)))
    (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
      Boolean.Cube.avg (ι := α) (fun x3 => G x1 x2 x3)))

/-- Triply iterated average pulls a real constant out of a leading product. -/
private lemma cube_avg_iter3_const_mul (c : ℝ)
    (F : Boolean.Cube.Ω α → Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ) :
    Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
      Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α => c * F x1 x2 x3))) =
      c *
        Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3))) := by
  have hinner : ∀ x1 x2 : Boolean.Cube.Ω α,
      Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α => c * F x1 x2 x3) =
        c * Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3) := fun x1 x2 =>
    Fourier.cube_avg_const_mul _ _
  have hmid_pt :
      (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => c * F x1 x2 x3))) =
      (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
        c * Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3))) := by
    funext x1; apply congrArg; funext x2; exact hinner x1 x2
  rw [hmid_pt]
  have hmiddle : ∀ x1 : Boolean.Cube.Ω α,
      Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
        c * Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3)) =
        c * Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3)) := fun x1 =>
    Fourier.cube_avg_const_mul _ _
  have houter_pt :
      (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
        c * Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3))) =
      (fun x1 => c * Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => F x1 x2 x3))) := by
    funext x1; exact hmiddle x1
  rw [houter_pt]
  exact Fourier.cube_avg_const_mul _ _

/--
**Single-edge linearity test soundness**: the Fourier analysis, due to
Bellare–Coppersmith–Håstad–Kiwi–Sudan, of the Blum–Luby–Rubinfeld (BLR) test.

For a `±1`-valued function `f : Ω α → ℝ` with Fourier distance `d(f) ≤ d`,
the BLR test "pick uniform `x, y` and check `f(xy) = f(x) f(y)`" accepts
with probability at most `1/2 + d/2`.

The acceptance indicator is `(1 + f(xy)·f(x)·f(y))/2`, which is `1` iff the
test passes and `0` otherwise.  Its expectation is the acceptance
probability.

Proof: linearity of expectation gives
`E[(1 + f(xy) f(x) f(y))/2] = 1/2 + (1/2) E[f(xy) f(x) f(y)]`.
The cross-term `E[f(xy) f(x) f(y)]` is bounded by `d` via
`abs_cube_avg_three_le_of_pm_one` with `g = h = f`.
-/
theorem blr_acceptance_le {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ S : Finset α, |Boolean.Cube.fhat f S| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) :
    Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
          (1 + f (BoolCube.mul x y) * f x * f y) / 2)) ≤
      1 / 2 + d / 2 := by
  classical
  -- Rewrite `(1 + t) / 2 = 1/2 + (1/2) * t`, then use linearity of `avg`.
  have hrewrite :
      Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
            (1 + f (BoolCube.mul x y) * f x * f y) / 2)) =
        1 / 2 +
          (1 / 2) *
            Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
              Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
                f (BoolCube.mul x y) * f x * f y)) := by
    -- Inner average: pull out `1/2 +`.
    have hinner_eq : ∀ x : Boolean.Cube.Ω α,
        Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
          (1 + f (BoolCube.mul x y) * f x * f y) / 2) =
          1 / 2 +
            (1 / 2) *
              Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
                f (BoolCube.mul x y) * f x * f y) := by
      intro x
      have hpt :
          (fun y : Boolean.Cube.Ω α => (1 + f (BoolCube.mul x y) * f x * f y) / 2)
            = fun y => 1 / 2 + (1 / 2) * (f (BoolCube.mul x y) * f x * f y) := by
        funext y; ring
      rw [hpt, cube_avg_const_add]
      rw [Fourier.cube_avg_const_mul]
    have hpt :
        (fun x : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
            (1 + f (BoolCube.mul x y) * f x * f y) / 2)) =
        (fun x =>
          1 / 2 +
            (1 / 2) *
              Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
                f (BoolCube.mul x y) * f x * f y)) := by
      funext x; exact hinner_eq x
    rw [hpt]
    rw [cube_avg_const_add]
    rw [Fourier.cube_avg_const_mul]
  rw [hrewrite]
  -- Bound the cross term by `d` using the ±1-valued 3-function inequality.
  have hcross :=
    abs_cube_avg_three_le_of_pm_one (d := d) f f f hf hfpm hfpm
  have hcross_le :
      Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
            f (BoolCube.mul x y) * f x * f y)) ≤ d :=
    (abs_le.mp hcross).2
  have hhalf_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
  linarith [mul_le_mul_of_nonneg_left hcross_le hhalf_nonneg]

/-! ## Factorization of iterated cube averages

The induced-matching arguments below factor four-variable iterated cube
averages into products of two-variable cube averages when the integrand
splits across disjoint variable pairs (`cube_avg_four_factor`).
-/

/--
**Fubini-style factorization** for an iterated cube average of a product
whose factors depend on disjoint variable pairs.
-/
theorem cube_avg_four_factor (F G : Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ) :
    Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x4 : Boolean.Cube.Ω α => F x1 x2 * G x3 x4)))) =
      (Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 => F x1 x2))) *
      (Boolean.Cube.avg (ι := α) (fun x3 => Boolean.Cube.avg (ι := α) (fun x4 => G x3 x4))) := by
  classical
  set avgG : ℝ :=
    Boolean.Cube.avg (ι := α) (fun x3 => Boolean.Cube.avg (ι := α) (fun x4 => G x3 x4)) with havgG_def
  have hstep4 : ∀ x1 x2 x3 : Boolean.Cube.Ω α,
      Boolean.Cube.avg (ι := α) (fun x4 : Boolean.Cube.Ω α => F x1 x2 * G x3 x4) =
        F x1 x2 * Boolean.Cube.avg (ι := α) (fun x4 => G x3 x4) := by
    intro x1 x2 x3; exact Fourier.cube_avg_const_mul _ _
  have hstep3 : ∀ x1 x2 : Boolean.Cube.Ω α,
      Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x4 => F x1 x2 * G x3 x4)) =
        F x1 x2 * avgG := by
    intro x1 x2
    have hpt :
        (fun x3 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x4 => F x1 x2 * G x3 x4))
          = (fun x3 => F x1 x2 * Boolean.Cube.avg (ι := α) (fun x4 => G x3 x4)) := by
      funext x3; exact hstep4 x1 x2 x3
    rw [hpt]; exact Fourier.cube_avg_const_mul _ _
  have hstep2 : ∀ x1 : Boolean.Cube.Ω α,
      Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x3 =>
          Boolean.Cube.avg (ι := α) (fun x4 => F x1 x2 * G x3 x4))) =
        avgG * Boolean.Cube.avg (ι := α) (fun x2 => F x1 x2) := by
    intro x1
    have hpt :
        (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            Boolean.Cube.avg (ι := α) (fun x4 => F x1 x2 * G x3 x4)))
          = (fun x2 => F x1 x2 * avgG) := by
      funext x2; exact hstep3 x1 x2
    rw [hpt, Fourier.cube_avg_mul_const]; ring
  have hpt :
      (fun x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            Boolean.Cube.avg (ι := α) (fun x4 => F x1 x2 * G x3 x4))))
        = (fun x1 => avgG * Boolean.Cube.avg (ι := α) (fun x2 => F x1 x2)) := by
    funext x1; exact hstep2 x1
  rw [hpt, Fourier.cube_avg_const_mul]
  ring

/--
A product of three `±1`-valued real numbers lies in `[-1, 1]`.

Concretely, if `a * a = 1`, `b * b = 1`, `c * c = 1` then `|a * b * c| ≤ 1`
(equivalently, `-1 ≤ a * b * c ≤ 1`).
-/
theorem abs_mul_three_le_one_of_sq_eq_one
    {a b c : ℝ} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) :
    -1 ≤ a * b * c ∧ a * b * c ≤ 1 := by
  have habc_sq : (a * b * c) * (a * b * c) = 1 :=
    calc (a * b * c) * (a * b * c)
        = (a * a) * (b * b) * (c * c) := by ring
      _ = 1 * 1 * 1 := by rw [ha, hb, hc]
      _ = 1 := by ring
  refine ⟨?_, ?_⟩
  · nlinarith [habc_sq, sq_nonneg (a * b * c + 1)]
  · nlinarith [habc_sq, sq_nonneg (a * b * c - 1)]

/-! ## Induced-matching factorization (Lemma 3.4 of [HW06])

For a set `S` of edges that forms an *induced matching*, i.e. a collection of
pairwise-vertex-disjoint edges, the BLR product expectation factorizes by
independence of the cube samples at the disjoint vertices.  Each factor is
bounded by `d(f)` via Lemma 3.1, so the product is bounded by `d(f)^m`
(where `m` is the matching size).

This section treats `m = 2` directly; the general case is
`abs_kCubeAvg_blr_prod_with_matching_le` below.
-/

/--
**Håstad–Wigderson Lemma 3.4 for `m = 2`** (induced matching of size 2).

For a `±1`-valued `f` with `|f̂(S)| ≤ d` and four independent cube samples,
the expectation of the product of the two BLR 3-function terms is bounded
by `d²` in absolute value.

This is the smallest case of the induced-matching strengthening of Lemma 3.1.
The two edges share no vertex, so pulling the `(x3, x4)` factor out of the `(x1, x2)`
averages decouples them.
-/
theorem blr_two_disjoint_edges_product_le {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ S : Finset α, |Boolean.Cube.fhat f S| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) :
    |Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x4 : Boolean.Cube.Ω α =>
              (f (BoolCube.mul x1 x2) * f x1 * f x2) *
              (f (BoolCube.mul x3 x4) * f x3 * f x4)))))| ≤
      d ^ 2 := by
  classical
  -- Step 1: factor the iterated average as a product of two 3-function averages,
  -- using `cube_avg_const_mul` / `cube_avg_mul_const` to move the disjoint factor.
  set A : Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ :=
    fun x1 x2 => f (BoolCube.mul x1 x2) * f x1 * f x2 with hA_def
  set B : Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ :=
    fun x3 x4 => f (BoolCube.mul x3 x4) * f x3 * f x4 with hB_def
  set avgA : ℝ :=
    Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 => A x1 x2)) with havgA_def
  set avgB : ℝ :=
    Boolean.Cube.avg (ι := α) (fun x3 => Boolean.Cube.avg (ι := α) (fun x4 => B x3 x4)) with havgB_def
  -- The iterated cube average of `A x1 x2 * B x3 x4` equals `avgA * avgB`.
  have hfactor :
      Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
              Boolean.Cube.avg (ι := α) (fun x4 : Boolean.Cube.Ω α => A x1 x2 * B x3 x4)))) =
        avgA * avgB := by
    -- Inner: avg₄ [A(x1,x2) * B(x3,x4)] = A(x1,x2) * avg₄ B(x3,·).
    have hstep4 : ∀ x1 x2 x3 : Boolean.Cube.Ω α,
        Boolean.Cube.avg (ι := α) (fun x4 : Boolean.Cube.Ω α => A x1 x2 * B x3 x4) =
          A x1 x2 * Boolean.Cube.avg (ι := α) (fun x4 => B x3 x4) := by
      intro x1 x2 x3; exact Fourier.cube_avg_const_mul _ _
    -- avg₃ [A(x1,x2) * avg₄ B(x3,·)] = A(x1,x2) * avg₃ (avg₄ B).
    have hstep3 : ∀ x1 x2 : Boolean.Cube.Ω α,
        Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x4 => A x1 x2 * B x3 x4)) =
          A x1 x2 * Boolean.Cube.avg (ι := α) (fun x3 =>
            Boolean.Cube.avg (ι := α) (fun x4 => B x3 x4)) := by
      intro x1 x2
      have hpt :
          (fun x3 : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x4 => A x1 x2 * B x3 x4))
            = (fun x3 => A x1 x2 * Boolean.Cube.avg (ι := α) (fun x4 => B x3 x4)) := by
        funext x3; exact hstep4 x1 x2 x3
      rw [hpt]
      exact Fourier.cube_avg_const_mul _ _
    -- avg₂ [A(x1,x2) * avgB] = avgB * avg₂ A(x1,·)  (pull constant `avgB`).
    have hstep2 : ∀ x1 : Boolean.Cube.Ω α,
        Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            Boolean.Cube.avg (ι := α) (fun x4 => A x1 x2 * B x3 x4))) =
          avgB * Boolean.Cube.avg (ι := α) (fun x2 => A x1 x2) := by
      intro x1
      have hpt :
          (fun x2 : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x3 =>
              Boolean.Cube.avg (ι := α) (fun x4 => A x1 x2 * B x3 x4)))
            = (fun x2 => A x1 x2 * avgB) := by
        funext x2; rw [hstep3 x1 x2]
      rw [hpt]
      have h1 :
          Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α => A x1 x2 * avgB) =
            Boolean.Cube.avg (ι := α) (fun x2 => A x1 x2) * avgB :=
        Fourier.cube_avg_mul_const _ _
      rw [h1]; ring
    -- avg₁ [...] = avgB * avgA.
    have hpt :
        (fun x1 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 =>
              Boolean.Cube.avg (ι := α) (fun x4 => A x1 x2 * B x3 x4))))
          = (fun x1 => avgB * Boolean.Cube.avg (ι := α) (fun x2 => A x1 x2)) := by
      funext x1; exact hstep2 x1
    rw [hpt]
    rw [Fourier.cube_avg_const_mul]
  rw [hfactor]
  -- Step 2: bound `|avgA| ≤ d` and `|avgB| ≤ d` via the ±1-valued 3-function lemma.
  have habsA : |avgA| ≤ d :=
    abs_cube_avg_three_le_of_pm_one (d := d) f f f hf hfpm hfpm
  have habsB : |avgB| ≤ d :=
    abs_cube_avg_three_le_of_pm_one (d := d) f f f hf hfpm hfpm
  have hd_nonneg : 0 ≤ d := (abs_nonneg _).trans (hf ∅)
  -- Step 3: combine via `|a * b| = |a| * |b|`.
  rw [abs_mul]
  calc
    |avgA| * |avgB| ≤ d * d := by
      exact mul_le_mul habsA habsB (abs_nonneg _) hd_nonneg
    _ = d ^ 2 := by ring

/--
**BLR acceptance probability for two vertex-disjoint edges**.

Joint acceptance of two BLR tests on a `±1`-valued `f` with `|f̂(S)| ≤ d`
over four independent cube samples is bounded by `(1/2 + d/2)²`.

For `d ≤ 2` this is at most the Håstad–Wigderson Theorem 3.2 bound `2^{-2} + d = 1/4 + d`,
since independence gives an exact factorization of the joint acceptance probability:

  E_{x1,x2,x3,x4} [(1 + f(x1 x2) f(x1) f(x2))/2 · (1 + f(x3 x4) f(x3) f(x4))/2]
    = E_{x1,x2} [(1 + f(x1 x2) f(x1) f(x2))/2]
    · E_{x3,x4} [(1 + f(x3 x4) f(x3) f(x4))/2]
    ≤ (1/2 + d/2) · (1/2 + d/2).

Each factor is bounded by `blr_acceptance_le`.
-/
theorem blr_two_disjoint_edges_acceptance_le {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ S : Finset α, |Boolean.Cube.fhat f S| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) :
    Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x4 : Boolean.Cube.Ω α =>
              ((1 + f (BoolCube.mul x1 x2) * f x1 * f x2) / 2) *
              ((1 + f (BoolCube.mul x3 x4) * f x3 * f x4) / 2))))) ≤
      (1 / 2 + d / 2) ^ 2 := by
  classical
  -- Notation: F is the (x1,x2)-edge accept indicator; G is the (x3,x4)-edge.
  set F : Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ :=
    fun x1 x2 => (1 + f (BoolCube.mul x1 x2) * f x1 * f x2) / 2 with hF_def
  set G : Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ :=
    fun x3 x4 => (1 + f (BoolCube.mul x3 x4) * f x3 * f x4) / 2 with hG_def
  set avgF : ℝ :=
    Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 => F x1 x2)) with havgF_def
  set avgG : ℝ :=
    Boolean.Cube.avg (ι := α) (fun x3 => Boolean.Cube.avg (ι := α) (fun x4 => G x3 x4)) with havgG_def
  -- Factorization step (analogous to `blr_two_disjoint_edges_product_le`).
  have hfactor :
      Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
              Boolean.Cube.avg (ι := α) (fun x4 : Boolean.Cube.Ω α => F x1 x2 * G x3 x4)))) =
        avgF * avgG := by
    have hstep4 : ∀ x1 x2 x3 : Boolean.Cube.Ω α,
        Boolean.Cube.avg (ι := α) (fun x4 : Boolean.Cube.Ω α => F x1 x2 * G x3 x4) =
          F x1 x2 * Boolean.Cube.avg (ι := α) (fun x4 => G x3 x4) := by
      intro x1 x2 x3; exact Fourier.cube_avg_const_mul _ _
    have hstep3 : ∀ x1 x2 : Boolean.Cube.Ω α,
        Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x4 => F x1 x2 * G x3 x4)) =
          F x1 x2 * Boolean.Cube.avg (ι := α) (fun x3 =>
            Boolean.Cube.avg (ι := α) (fun x4 => G x3 x4)) := by
      intro x1 x2
      have hpt :
          (fun x3 : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x4 => F x1 x2 * G x3 x4))
            = (fun x3 => F x1 x2 * Boolean.Cube.avg (ι := α) (fun x4 => G x3 x4)) := by
        funext x3; exact hstep4 x1 x2 x3
      rw [hpt]
      exact Fourier.cube_avg_const_mul _ _
    have hstep2 : ∀ x1 : Boolean.Cube.Ω α,
        Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            Boolean.Cube.avg (ι := α) (fun x4 => F x1 x2 * G x3 x4))) =
          avgG * Boolean.Cube.avg (ι := α) (fun x2 => F x1 x2) := by
      intro x1
      have hpt :
          (fun x2 : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x3 =>
              Boolean.Cube.avg (ι := α) (fun x4 => F x1 x2 * G x3 x4)))
            = (fun x2 => F x1 x2 * avgG) := by
        funext x2; rw [hstep3 x1 x2]
      rw [hpt]
      rw [Fourier.cube_avg_mul_const]; ring
    have hpt :
        (fun x1 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 =>
              Boolean.Cube.avg (ι := α) (fun x4 => F x1 x2 * G x3 x4))))
          = (fun x1 => avgG * Boolean.Cube.avg (ι := α) (fun x2 => F x1 x2)) := by
      funext x1; exact hstep2 x1
    rw [hpt]
    rw [Fourier.cube_avg_const_mul]
  rw [hfactor]
  -- Each factor ≤ 1/2 + d/2 by single-edge BLR.
  have hF_le : avgF ≤ 1 / 2 + d / 2 := blr_acceptance_le (d := d) f hf hfpm
  have hG_le : avgG ≤ 1 / 2 + d / 2 := blr_acceptance_le (d := d) f hf hfpm
  -- Each factor is also nonneg (it's an expectation of [0,1]-valued indicators).
  have hF_indicator_nonneg : ∀ x1 x2 : Boolean.Cube.Ω α, 0 ≤ F x1 x2 := by
    intro x1 x2
    show 0 ≤ (1 + f (BoolCube.mul x1 x2) * f x1 * f x2) / 2
    have hsq : f (BoolCube.mul x1 x2) * f (BoolCube.mul x1 x2) = 1 :=
      hfpm (BoolCube.mul x1 x2)
    have hsq1 : f x1 * f x1 = 1 := hfpm x1
    have hsq2 : f x2 * f x2 = 1 := hfpm x2
    -- Show (f(xy) * f(x) * f(y))² = 1 by multiplicativity of squares.
    have hp_sq :
        (f (BoolCube.mul x1 x2) * f x1 * f x2) *
          (f (BoolCube.mul x1 x2) * f x1 * f x2) = 1 :=
      calc (f (BoolCube.mul x1 x2) * f x1 * f x2) *
            (f (BoolCube.mul x1 x2) * f x1 * f x2)
          = (f (BoolCube.mul x1 x2) * f (BoolCube.mul x1 x2)) *
              (f x1 * f x1) * (f x2 * f x2) := by ring
        _ = 1 * 1 * 1 := by rw [hsq, hsq1, hsq2]
        _ = 1 := by ring
    -- A real number whose square is 1 is at least -1.
    have hge : -1 ≤ f (BoolCube.mul x1 x2) * f x1 * f x2 := by
      nlinarith [hp_sq,
        sq_nonneg (f (BoolCube.mul x1 x2) * f x1 * f x2 + 1)]
    linarith
  have havg_nonneg : ∀ g : Boolean.Cube.Ω α → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ Boolean.Cube.avg (ι := α) g := by
    intro g hg
    unfold Boolean.Cube.avg
    have hsum : 0 ≤ ∑ x : Boolean.Cube.Ω α, g x := Finset.sum_nonneg (fun x _ => hg x)
    have hN_pos : (0 : ℝ) < Fintype.card (Boolean.Cube.Ω α) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Boolean.Cube.Ω α))
    have hinv_nonneg : (0 : ℝ) ≤ 1 / Fintype.card (Boolean.Cube.Ω α) := by positivity
    exact mul_nonneg hinv_nonneg hsum
  have hF_nonneg : 0 ≤ avgF := by
    apply havg_nonneg
    intro x1
    exact havg_nonneg _ (fun x2 => hF_indicator_nonneg x1 x2)
  have hG_nonneg : 0 ≤ avgG := by
    apply havg_nonneg
    intro x3
    exact havg_nonneg _ (fun x4 => by
      show 0 ≤ (1 + f (BoolCube.mul x3 x4) * f x3 * f x4) / 2
      have hsq : f (BoolCube.mul x3 x4) * f (BoolCube.mul x3 x4) = 1 :=
        hfpm (BoolCube.mul x3 x4)
      have hsq3 : f x3 * f x3 = 1 := hfpm x3
      have hsq4 : f x4 * f x4 = 1 := hfpm x4
      have hp_sq :
          (f (BoolCube.mul x3 x4) * f x3 * f x4) *
            (f (BoolCube.mul x3 x4) * f x3 * f x4) = 1 :=
        calc (f (BoolCube.mul x3 x4) * f x3 * f x4) *
              (f (BoolCube.mul x3 x4) * f x3 * f x4)
            = (f (BoolCube.mul x3 x4) * f (BoolCube.mul x3 x4)) *
                (f x3 * f x3) * (f x4 * f x4) := by ring
          _ = 1 * 1 * 1 := by rw [hsq, hsq3, hsq4]
          _ = 1 := by ring
      have hge : -1 ≤ f (BoolCube.mul x3 x4) * f x3 * f x4 := by
        nlinarith [hp_sq, sq_nonneg (f (BoolCube.mul x3 x4) * f x3 * f x4 + 1)]
      linarith)
  have hhalf_d_nonneg : 0 ≤ 1 / 2 + d / 2 := by
    have hd_nonneg : 0 ≤ d := (abs_nonneg _).trans (hf ∅)
    linarith
  calc avgF * avgG ≤ (1 / 2 + d / 2) * (1 / 2 + d / 2) :=
        mul_le_mul hF_le hG_le hG_nonneg hhalf_d_nonneg
    _ = (1 / 2 + d / 2) ^ 2 := by ring

/-! ## Single-variable Fourier identities

For the correlated-edge (shared-vertex) BLR analysis, we need
single-variable Fourier identities that go beyond the two-variable
`cube_avg_three_eq_sum_fhat`.
-/

/--
**Single-variable Fourier identity** (translation form).

For real-valued `f, g : Ω α → ℝ` and any fixed `c : Ω α`, the cube
average of `f(x · c) · g(x)` is the diagonal Fourier inner product
weighted by the character `χ_S(c)`:

```
E_x [f(x · c) · g(x)] = ∑_S f̂(S) · ĝ(S) · χ_S(c).
```

This is the analogue of `cube_avg_three_eq_sum_fhat` with one of the two variables held fixed
instead of averaged.  Equivalently: the discrete
convolution `(f ⋆ g)(c) = E_x [f(x · c) · g(x)]` is the inverse Fourier
transform of the diagonal pointwise product `f̂ · ĝ`.
-/
theorem cube_avg_one_var_fhat_chi (f g : Boolean.Cube.Ω α → ℝ) (c : Boolean.Cube.Ω α) :
    Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α => f (BoolCube.mul x c) * g x) =
      ∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.fhat g S * Boolean.Cube.χ S c := by
  classical
  -- Step 1: Replace `f(x · c)` by its Fourier expansion (factoring out c).
  have hf_expand : ∀ x : Boolean.Cube.Ω α,
      f (BoolCube.mul x c) =
        ∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.χ S c * Boolean.Cube.χ S x := by
    intro x
    have hpoint : f (BoolCube.mul x c)
        = ∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.χ S (BoolCube.mul x c) :=
      congrFun (Boolean.Cube.fourier_expand f) (BoolCube.mul x c)
    have hmul :
        (∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.χ S (BoolCube.mul x c))
          = ∑ S : Finset α, Boolean.Cube.fhat f S * Boolean.Cube.χ S c * Boolean.Cube.χ S x := by
      refine Finset.sum_congr rfl ?_
      intro S _hS
      rw [Fourier.chi_mul_cube]; ring
    exact hpoint.trans hmul
  -- Step 2: integrate over x, pulling `χ_S(c) · f̂(S)` constants out.
  have hrw :
      (fun x : Boolean.Cube.Ω α => f (BoolCube.mul x c) * g x)
        = (fun x =>
            ∑ S : Finset α,
              (Boolean.Cube.fhat f S * Boolean.Cube.χ S c) * (Boolean.Cube.χ S x * g x)) := by
    funext x
    rw [hf_expand x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro S _hS; ring
  rw [hrw, Fourier.cube_avg_sum]
  refine Finset.sum_congr rfl ?_
  intro S _hS
  rw [Fourier.cube_avg_const_mul]
  -- The surviving average: `avg (χ S x * g x) = ĝ(S)`.
  have hswap :
      (fun x : Boolean.Cube.Ω α => Boolean.Cube.χ S x * g x) = (fun x => g x * Boolean.Cube.χ S x) := by
    funext x; ring
  rw [hswap, Fourier.cube_avg_mul_chi_eq_fhat]; ring

/--
**Single-variable Fourier autocorrelation** (specialization with `g = f`).

For any `f : Ω α → ℝ` and any fixed `c : Ω α`,
```
E_x [f(x · c) · f(x)] = ∑_S f̂(S)² · χ_S(c).
```

This is the cube-Fourier analogue of the autocorrelation function: the
expectation of the product of two translates of `f` is the Fourier inverse
of the energy spectrum `S ↦ f̂(S)²`.
-/
theorem cube_avg_autocorrelation (f : Boolean.Cube.Ω α → ℝ) (c : Boolean.Cube.Ω α) :
    Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α => f (BoolCube.mul x c) * f x) =
      ∑ S : Finset α, (Boolean.Cube.fhat f S) ^ 2 * Boolean.Cube.χ S c := by
  have h := cube_avg_one_var_fhat_chi f f c
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro S _hS; ring

/--
For a `±1`-valued cube function, the sum of squared Fourier coefficients
is `1` (Parseval applied to the constant-norm hypothesis).
-/
theorem sum_fhat_sq_eq_one_of_sq_eq_one {f : Boolean.Cube.Ω α → ℝ}
    (hfpm : ∀ x, f x * f x = 1) :
    ∑ S : Finset α, (Boolean.Cube.fhat f S) ^ 2 = 1 := by
  rw [Boolean.Cube.parseval_coeffs]
  exact ip_self_eq_one_of_sq_eq_one hfpm

/--
Fourier coefficients of a Walsh character: `fhat (χ T) S = [S = T]`.

A direct consequence of orthonormality.
-/
theorem fhat_chi_eq_ite (T S : Finset α) :
    Boolean.Cube.fhat (Boolean.Cube.χ T) S = if S = T then 1 else 0 := by
  unfold Boolean.Cube.fhat
  have h := Boolean.Cube.chi_orthonormal T S
  rw [h]
  by_cases hST : S = T
  · simp [hST]
  · have hTS : T ≠ S := fun heq => hST heq.symm
    simp [hST, hTS]

/--
**Single-variable Fourier identity, character form**: averaging
`f(x · c) · χ_T(x)` over `x` extracts the single Fourier mode `T`.

```
E_x [f(x · c) · χ_T(x)] = f̂(T) · χ_T(c).
```

Specializes `cube_avg_one_var_fhat_chi` with `g = χ_T`.
-/
theorem cube_avg_f_mul_chi (f : Boolean.Cube.Ω α → ℝ) (c : Boolean.Cube.Ω α) (T : Finset α) :
    Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
      f (BoolCube.mul x c) * Boolean.Cube.χ T x) =
      Boolean.Cube.fhat f T * Boolean.Cube.χ T c := by
  classical
  have h := cube_avg_one_var_fhat_chi f (Boolean.Cube.χ T) c
  rw [h]
  -- ∑ S, fhat f S * fhat (χ T) S * χ S c = fhat f T * χ T c
  rw [Finset.sum_eq_single T]
  · rw [fhat_chi_eq_ite]; simp
  · intro S _hS hST
    rw [fhat_chi_eq_ite]; simp [hST]
  · intro hmem; exact absurd (Finset.mem_univ T) hmem

/--
For a `±1`-valued `f` with `|f̂(S)| ≤ d`,
```
∑_S f̂(S)⁴ ≤ d² · ∑_S f̂(S)² = d².
```
-/
theorem sum_fhat_pow_four_le {d : ℝ} {f : Boolean.Cube.Ω α → ℝ}
    (hf : ∀ S : Finset α, |Boolean.Cube.fhat f S| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) :
    ∑ S : Finset α, (Boolean.Cube.fhat f S) ^ 4 ≤ d ^ 2 := by
  classical
  -- Each term f̂(S)⁴ = (f̂(S)²) * (f̂(S)²) ≤ d² · f̂(S)² by |f̂(S)| ≤ d.
  have hd_nonneg : 0 ≤ d := (abs_nonneg _).trans (hf ∅)
  have hd_sq_nonneg : 0 ≤ d ^ 2 := sq_nonneg _
  have hbound :
      ∀ S : Finset α, (Boolean.Cube.fhat f S) ^ 4 ≤ d ^ 2 * (Boolean.Cube.fhat f S) ^ 2 := by
    intro S
    have hsq_le : (Boolean.Cube.fhat f S) ^ 2 ≤ d ^ 2 := by
      have hfhat_abs_sq : |Boolean.Cube.fhat f S| ^ 2 = (Boolean.Cube.fhat f S) ^ 2 := sq_abs _
      rw [← hfhat_abs_sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf S) 2
    have hfhat_sq_nonneg : 0 ≤ (Boolean.Cube.fhat f S) ^ 2 := sq_nonneg _
    calc (Boolean.Cube.fhat f S) ^ 4
        = (Boolean.Cube.fhat f S) ^ 2 * (Boolean.Cube.fhat f S) ^ 2 := by ring
      _ ≤ d ^ 2 * (Boolean.Cube.fhat f S) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_le hfhat_sq_nonneg
  calc ∑ S : Finset α, (Boolean.Cube.fhat f S) ^ 4
      ≤ ∑ S : Finset α, d ^ 2 * (Boolean.Cube.fhat f S) ^ 2 := Finset.sum_le_sum
            (fun S _hS => hbound S)
    _ = d ^ 2 * ∑ S : Finset α, (Boolean.Cube.fhat f S) ^ 2 := by rw [← Finset.mul_sum]
    _ = d ^ 2 * 1 := by rw [sum_fhat_sq_eq_one_of_sq_eq_one hfpm]
    _ = d ^ 2 := by ring

/-! ## Path-of-2-edges (shared vertex) product bound

The shared-vertex case is the simplest situation in which independence between
edges fails.  The proof of Lemma 3.1 in [HW06] covers this via "fix all but two
variables to maximize".  We give a direct Fourier proof for the 2-edge path on
three cube samples: the product of the two edge terms has expectation at most `d(f)²` in
absolute value even though the edges share a vertex.
-/

/--
**Path-of-2-edges product bound** ([HW06] Lemma 3.1, smallest correlated case).

For a `±1`-valued `f` with `|f̂(S)| ≤ d` and three independent cube samples
`x1, x2, x3` and the path graph `(1, 2) — (2, 3)`, the expectation of the
joint BLR-test product is bounded by `d²`:

  |E_{x1,x2,x3} [(f(x1·x2) f(x1) f(x2)) · (f(x2·x3) f(x2) f(x3))]| ≤ d².

Proof sketch: using `f(x2) · f(x2) = 1` (the `±1` hypothesis), the product
simplifies to `f(x1·x2) · f(x1) · f(x2·x3) · f(x3)`.  Reordering avgs and
using the Fourier expansion, only the diagonal terms with matched indices
survive, giving `Σ_S f̂(S)⁴ ≤ max|f̂(S)|² · Σ f̂(S)² = d² · 1 = d²` (by
Parseval).
-/
theorem blr_path_two_edges_product_le {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ S : Finset α, |Boolean.Cube.fhat f S| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) :
    |Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
            (f (BoolCube.mul x1 x2) * f x1 * f x2) *
            (f (BoolCube.mul x2 x3) * f x2 * f x3))))| ≤ d ^ 2 := by
  classical
  -- Step 1: the path expectation equals `Σ_T f̂(T)⁴`.
  have hpath_eq :
      Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
              (f (BoolCube.mul x1 x2) * f x1 * f x2) *
              (f (BoolCube.mul x2 x3) * f x2 * f x3)))) =
        ∑ T : Finset α, (Boolean.Cube.fhat f T) ^ 4 := by
    -- Step 1a: simplify integrand using `f(x2) * f(x2) = 1`.
    have hrw1 :
        (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
            (f (BoolCube.mul x1 x2) * f x1 * f x2) *
            (f (BoolCube.mul x2 x3) * f x2 * f x3))))
        = (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 =>
              f (BoolCube.mul x1 x2) * f x1 *
                (f (BoolCube.mul x2 x3) * f x3)))) := by
      funext x1
      apply congrArg; funext x2
      apply congrArg; funext x3
      have h2 : f x2 * f x2 = 1 := hfpm x2
      calc (f (BoolCube.mul x1 x2) * f x1 * f x2) *
              (f (BoolCube.mul x2 x3) * f x2 * f x3)
          = f (BoolCube.mul x1 x2) * f x1 * (f x2 * f x2) *
              (f (BoolCube.mul x2 x3) * f x3) := by ring
        _ = f (BoolCube.mul x1 x2) * f x1 * 1 *
              (f (BoolCube.mul x2 x3) * f x3) := by rw [h2]
        _ = f (BoolCube.mul x1 x2) * f x1 *
              (f (BoolCube.mul x2 x3) * f x3) := by ring
    rw [hrw1]
    -- Step 1b: inner avg over `x3` via autocorrelation.
    have hrw2 :
        (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            f (BoolCube.mul x1 x2) * f x1 *
              (f (BoolCube.mul x2 x3) * f x3))))
        = (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
            f (BoolCube.mul x1 x2) * f x1 *
              (∑ T : Finset α, (Boolean.Cube.fhat f T) ^ 2 * Boolean.Cube.χ T x2))) := by
      funext x1
      apply congrArg; funext x2
      rw [Fourier.cube_avg_const_mul]
      -- `E_{x3}[f(x2·x3) f(x3)]` is the autocorrelation of `f` at `x2`.
      have hauto :
          Boolean.Cube.avg (ι := α) (fun x3 => f (BoolCube.mul x2 x3) * f x3) =
            Boolean.Cube.avg (ι := α) (fun x3 => f (BoolCube.mul x3 x2) * f x3) := by
        apply congrArg; funext x3
        rw [BoolCube.mul_comm]
      rw [hauto]
      exact congrArg (f (BoolCube.mul x1 x2) * f x1 * ·)
        (cube_avg_autocorrelation f x2)
    rw [hrw2]
    -- Step 1c: middle avg over `x2` via `cube_avg_f_mul_chi`.
    have hrw3 :
        (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
          f (BoolCube.mul x1 x2) * f x1 *
            (∑ T : Finset α, (Boolean.Cube.fhat f T) ^ 2 * Boolean.Cube.χ T x2)))
        = (fun x1 => f x1 *
            (∑ T : Finset α, (Boolean.Cube.fhat f T) ^ 3 * Boolean.Cube.χ T x1)) := by
      funext x1
      have hpt : (fun x2 : Boolean.Cube.Ω α =>
            f (BoolCube.mul x1 x2) * f x1 *
              (∑ T : Finset α, (Boolean.Cube.fhat f T) ^ 2 * Boolean.Cube.χ T x2))
          = (fun x2 => f x1 *
              (∑ T : Finset α, (Boolean.Cube.fhat f T) ^ 2 *
                (f (BoolCube.mul x1 x2) * Boolean.Cube.χ T x2))) := by
        funext x2
        rw [Finset.mul_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro T _hT; ring
      rw [hpt, Fourier.cube_avg_const_mul, Fourier.cube_avg_sum]
      refine congrArg (f x1 * ·) ?_
      refine Finset.sum_congr rfl ?_
      intro T _hT
      rw [Fourier.cube_avg_const_mul]
      -- `E_{x2}[f(x1·x2) χ_T(x2)] = f̂(T) χ_T(x1)`.
      have hmul_comm :
          (fun x2 : Boolean.Cube.Ω α => f (BoolCube.mul x1 x2) * Boolean.Cube.χ T x2)
            = (fun x2 => f (BoolCube.mul x2 x1) * Boolean.Cube.χ T x2) := by
        funext x2; rw [BoolCube.mul_comm]
      rw [hmul_comm, cube_avg_f_mul_chi]
      ring
    rw [hrw3]
    -- Step 1d: outermost avg over `x1`.
    have hpt : (fun x1 : Boolean.Cube.Ω α => f x1 *
          (∑ T : Finset α, (Boolean.Cube.fhat f T) ^ 3 * Boolean.Cube.χ T x1))
        = (fun x1 => ∑ T : Finset α, (Boolean.Cube.fhat f T) ^ 3 *
            (f x1 * Boolean.Cube.χ T x1)) := by
      funext x1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro T _hT; ring
    rw [hpt, Fourier.cube_avg_sum]
    refine Finset.sum_congr rfl ?_
    intro T _hT
    rw [Fourier.cube_avg_const_mul, Fourier.cube_avg_mul_chi_eq_fhat]
    ring
  -- Step 2: bound the diagonal sum by `d²`.
  rw [hpath_eq]
  have hnonneg : (0 : ℝ) ≤ ∑ T : Finset α, (Boolean.Cube.fhat f T) ^ 4 :=
    Finset.sum_nonneg (fun T _ => by positivity)
  rw [abs_of_nonneg hnonneg]
  exact sum_fhat_pow_four_le hf hfpm

/--
**Path-of-2-edges BLR acceptance bound** (shared-vertex case).

Joint BLR acceptance for two edges sharing the middle vertex `x2`:

  E_{x1,x2,x3} [(1 + f(x1·x2) f(x1) f(x2))/2 · (1 + f(x2·x3) f(x2) f(x3))/2]
    ≤ (1 + d)² / 4.

Same bound as the disjoint 2-edge case `blr_two_disjoint_edges_acceptance_le`,
but the proof is different: there is no independence between the
edges (they share the vertex `x2`), so the integrand does not factor into
disjoint-variable pieces.  Instead the proof expands the product and bounds
each subset term separately, using `blr_path_two_edges_product_le` for the
correlated cross term `E[t_{12} · t_{23}] ≤ d²`.
-/
theorem blr_path_two_edges_acceptance_le {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ S : Finset α, |Boolean.Cube.fhat f S| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) :
    Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
            ((1 + f (BoolCube.mul x1 x2) * f x1 * f x2) / 2) *
            ((1 + f (BoolCube.mul x2 x3) * f x2 * f x3) / 2)))) ≤
      (1 + d) ^ 2 / 4 := by
  classical
  -- Expand the integrand:
  --   ((1 + a) / 2) * ((1 + b) / 2) = 1/4 + a/4 + b/4 + (a * b)/4
  -- where a = t_{12} = f(x1·x2) f(x1) f(x2) and b = t_{23} = f(x2·x3) f(x2) f(x3).
  -- After integration: avg = 1/4 + (1/4) avg(a) + (1/4) avg(b) + (1/4) avg(a*b).
  -- Each of avg(a), avg(b) is bounded by d in absolute value (Lemma 3.1 after
  -- discarding the unused variable), and avg(a*b) ≤ d² via the path product bound.
  -- Total: ≤ 1/4 (1 + d + d + d²) = (1 + d)² / 4.
  have hexpand : ∀ x1 x2 x3 : Boolean.Cube.Ω α,
      ((1 + f (BoolCube.mul x1 x2) * f x1 * f x2) / 2) *
        ((1 + f (BoolCube.mul x2 x3) * f x2 * f x3) / 2) =
        1 / 4 +
          (1 / 4) * (f (BoolCube.mul x1 x2) * f x1 * f x2) +
          (1 / 4) * (f (BoolCube.mul x2 x3) * f x2 * f x3) +
          (1 / 4) *
            ((f (BoolCube.mul x1 x2) * f x1 * f x2) *
              (f (BoolCube.mul x2 x3) * f x2 * f x3)) := by
    intro x1 x2 x3; ring
  have hrw :
      (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            ((1 + f (BoolCube.mul x1 x2) * f x1 * f x2) / 2) *
            ((1 + f (BoolCube.mul x2 x3) * f x2 * f x3) / 2)))) =
      (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            1 / 4 +
              (1 / 4) * (f (BoolCube.mul x1 x2) * f x1 * f x2) +
              (1 / 4) * (f (BoolCube.mul x2 x3) * f x2 * f x3) +
              (1 / 4) *
                ((f (BoolCube.mul x1 x2) * f x1 * f x2) *
                  (f (BoolCube.mul x2 x3) * f x2 * f x3))))) := by
    funext x1; apply congrArg; funext x2; apply congrArg; funext x3
    exact hexpand x1 x2 x3
  rw [hrw]
  have havg_const_quarter :
      Boolean.Cube.avg (ι := α) (fun _ : Boolean.Cube.Ω α => (1 : ℝ) / 4) = 1 / 4 :=
    cube_avg_const _
  have hadd : ∀ p q : Boolean.Cube.Ω α → ℝ,
      Boolean.Cube.avg (ι := α) (fun x => p x + q x) = Boolean.Cube.avg p + Boolean.Cube.avg q := by
    intro p q
    have h := Boolean.Cube.avg_linear (1 : ℝ) p q
    simpa using h
  have hsum_avg :
      Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            1 / 4 +
              (1 / 4) * (f (BoolCube.mul x1 x2) * f x1 * f x2) +
              (1 / 4) * (f (BoolCube.mul x2 x3) * f x2 * f x3) +
              (1 / 4) *
                ((f (BoolCube.mul x1 x2) * f x1 * f x2) *
                  (f (BoolCube.mul x2 x3) * f x2 * f x3))))) =
        1 / 4 +
          (1 / 4) *
            Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
              Boolean.Cube.avg (ι := α) (fun x3 => f (BoolCube.mul x1 x2) * f x1 * f x2))) +
          (1 / 4) *
            Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
              Boolean.Cube.avg (ι := α) (fun x3 => f (BoolCube.mul x2 x3) * f x2 * f x3))) +
          (1 / 4) *
            Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
              Boolean.Cube.avg (ι := α) (fun x3 =>
                (f (BoolCube.mul x1 x2) * f x1 * f x2) *
                  (f (BoolCube.mul x2 x3) * f x2 * f x3)))) := by
    classical
    -- Refactor the integrand as `((A + B) + C) + D` where:
    --   A = 1/4 (constant)
    --   B = (1/4) * t12   (depends on x1, x2)
    --   C = (1/4) * t23   (depends on x2, x3)
    --   D = (1/4) * t12*t23
    set A : Boolean.Cube.Ω α → Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ :=
      fun _x1 _x2 _x3 => 1 / 4 with hA_def
    set B : Boolean.Cube.Ω α → Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ :=
      fun x1 x2 _x3 => (1 / 4) * (f (BoolCube.mul x1 x2) * f x1 * f x2) with hB_def
    set C : Boolean.Cube.Ω α → Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ :=
      fun _x1 x2 x3 => (1 / 4) * (f (BoolCube.mul x2 x3) * f x2 * f x3) with hC_def
    set D : Boolean.Cube.Ω α → Boolean.Cube.Ω α → Boolean.Cube.Ω α → ℝ :=
      fun x1 x2 x3 =>
        (1 / 4) *
          ((f (BoolCube.mul x1 x2) * f x1 * f x2) *
            (f (BoolCube.mul x2 x3) * f x2 * f x3)) with hD_def
    have hreg : ∀ x1 x2 x3 : Boolean.Cube.Ω α,
        (1 / 4 +
          (1 / 4) * (f (BoolCube.mul x1 x2) * f x1 * f x2) +
          (1 / 4) * (f (BoolCube.mul x2 x3) * f x2 * f x3) +
          (1 / 4) *
            ((f (BoolCube.mul x1 x2) * f x1 * f x2) *
              (f (BoolCube.mul x2 x3) * f x2 * f x3))) =
          ((A x1 x2 x3 + B x1 x2 x3) + C x1 x2 x3) + D x1 x2 x3 := by
      intro x1 x2 x3
      show _ = ((1 / 4 + (1 / 4) * (f (BoolCube.mul x1 x2) * f x1 * f x2)) +
                  (1 / 4) * (f (BoolCube.mul x2 x3) * f x2 * f x3)) +
                (1 / 4) *
                  ((f (BoolCube.mul x1 x2) * f x1 * f x2) *
                    (f (BoolCube.mul x2 x3) * f x2 * f x3))
      ring
    have hLHS_eq :
        Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            1 / 4 +
              (1 / 4) * (f (BoolCube.mul x1 x2) * f x1 * f x2) +
              (1 / 4) * (f (BoolCube.mul x2 x3) * f x2 * f x3) +
              (1 / 4) *
                ((f (BoolCube.mul x1 x2) * f x1 * f x2) *
                  (f (BoolCube.mul x2 x3) * f x2 * f x3))))) =
          Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 =>
              ((A x1 x2 x3 + B x1 x2 x3) + C x1 x2 x3) + D x1 x2 x3))) := by
      apply congrArg; funext x1
      apply congrArg; funext x2
      apply congrArg; funext x3
      exact hreg x1 x2 x3
    rw [hLHS_eq]
    -- Linearity: four iterated averages.
    rw [cube_avg_iter3_add
        (fun x1 x2 x3 => (A x1 x2 x3 + B x1 x2 x3) + C x1 x2 x3) D]
    rw [cube_avg_iter3_add (fun x1 x2 x3 => A x1 x2 x3 + B x1 x2 x3) C]
    rw [cube_avg_iter3_add A B]
    -- avg A = 1/4.
    have hAavg : Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => A x1 x2 x3))) = 1 / 4 := by
      show Boolean.Cube.avg (ι := α) (fun _x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun _x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun _x3 : Boolean.Cube.Ω α => (1 / 4 : ℝ)))) = 1 / 4
      exact cube_avg_iter3_const (1 / 4)
    -- avg B = (1/4) * triple_avg t12.
    have hBavg : Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => B x1 x2 x3))) =
        (1 / 4) *
          Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 => f (BoolCube.mul x1 x2) * f x1 * f x2))) := by
      show Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun _x3 : Boolean.Cube.Ω α =>
            (1 / 4) * (f (BoolCube.mul x1 x2) * f x1 * f x2)))) = _
      exact cube_avg_iter3_const_mul (1 / 4)
        (fun x1 x2 _x3 => f (BoolCube.mul x1 x2) * f x1 * f x2)
    -- avg C = (1/4) * triple_avg t23.
    have hCavg : Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => C x1 x2 x3))) =
        (1 / 4) *
          Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 => f (BoolCube.mul x2 x3) * f x2 * f x3))) := by
      show Boolean.Cube.avg (ι := α) (fun _x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
            (1 / 4) * (f (BoolCube.mul x2 x3) * f x2 * f x3)))) = _
      exact cube_avg_iter3_const_mul (1 / 4)
        (fun _x1 x2 x3 => f (BoolCube.mul x2 x3) * f x2 * f x3)
    -- avg D = (1/4) * triple_avg (t12 * t23).
    have hDavg : Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => D x1 x2 x3))) =
        (1 / 4) *
          Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
            Boolean.Cube.avg (ι := α) (fun x3 =>
              (f (BoolCube.mul x1 x2) * f x1 * f x2) *
                (f (BoolCube.mul x2 x3) * f x2 * f x3)))) := by
      show Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
            (1 / 4) *
              ((f (BoolCube.mul x1 x2) * f x1 * f x2) *
                (f (BoolCube.mul x2 x3) * f x2 * f x3))))) = _
      exact cube_avg_iter3_const_mul (1 / 4)
        (fun x1 x2 x3 =>
          (f (BoolCube.mul x1 x2) * f x1 * f x2) *
            (f (BoolCube.mul x2 x3) * f x2 * f x3))
    rw [hAavg, hBavg, hCavg, hDavg]
  rw [hsum_avg]
  -- Bound each of the three non-constant averages.
  -- avg of t_{12} over (x1, x2, x3): t_{12} depends only on (x1, x2), so the x3
  -- avg is trivial; the resulting (x1, x2) avg is at most d in absolute value
  -- via `abs_cube_avg_three_le_of_pm_one`.
  have h_t12 :
      Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 : Boolean.Cube.Ω α =>
            f (BoolCube.mul x1 x2) * f x1 * f x2))) =
        Boolean.Cube.avg (ι := α) (fun x1 => Boolean.Cube.avg (ι := α) (fun x2 =>
          f (BoolCube.mul x1 x2) * f x1 * f x2)) := by
    apply congrArg; funext x1
    apply congrArg; funext x2
    exact cube_avg_const _
  have h_t12_abs :
      |Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
          f (BoolCube.mul x1 x2) * f x1 * f x2))| ≤ d :=
    abs_cube_avg_three_le_of_pm_one (d := d) f f f hf hfpm hfpm
  rw [h_t12]
  -- Symmetric bound for t_{23}: depends only on (x2, x3); the x1 avg is trivial.
  have h_t23 :
      Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            f (BoolCube.mul x2 x3) * f x2 * f x3))) =
        Boolean.Cube.avg (ι := α) (fun x2 => Boolean.Cube.avg (ι := α) (fun x3 =>
          f (BoolCube.mul x2 x3) * f x2 * f x3)) := by
    -- Inner integrand doesn't depend on x1, so the outer avg is trivial.
    have hpt : (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
        Boolean.Cube.avg (ι := α) (fun x3 => f (BoolCube.mul x2 x3) * f x2 * f x3)))
        = (fun _ : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun x2 => Boolean.Cube.avg (ι := α) (fun x3 =>
              f (BoolCube.mul x2 x3) * f x2 * f x3))) := rfl
    rw [hpt]; exact cube_avg_const _
  have h_t23_abs :
      |Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x3 =>
          f (BoolCube.mul x2 x3) * f x2 * f x3))| ≤ d :=
    abs_cube_avg_three_le_of_pm_one (d := d) f f f hf hfpm hfpm
  rw [h_t23]
  -- And the product term: bounded by d² via the path product lemma.
  have h_path_abs :
      |Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            (f (BoolCube.mul x1 x2) * f x1 * f x2) *
              (f (BoolCube.mul x2 x3) * f x2 * f x3))))| ≤ d ^ 2 :=
    blr_path_two_edges_product_le (d := d) f hf hfpm
  have hd_nonneg : 0 ≤ d := (abs_nonneg _).trans (hf ∅)
  have hsq_nonneg : 0 ≤ d ^ 2 := sq_nonneg _
  have h_t12_signed :
      Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
          f (BoolCube.mul x1 x2) * f x1 * f x2)) ≤ d :=
    (abs_le.mp h_t12_abs).2
  have h_t23_signed :
      Boolean.Cube.avg (ι := α) (fun x2 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x3 =>
          f (BoolCube.mul x2 x3) * f x2 * f x3)) ≤ d :=
    (abs_le.mp h_t23_abs).2
  have h_path_signed :
      Boolean.Cube.avg (ι := α) (fun x1 : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun x2 =>
          Boolean.Cube.avg (ι := α) (fun x3 =>
            (f (BoolCube.mul x1 x2) * f x1 * f x2) *
              (f (BoolCube.mul x2 x3) * f x2 * f x3)))) ≤ d ^ 2 :=
    (abs_le.mp h_path_abs).2
  have hgoal : (1 + d) ^ 2 / 4 = 1 / 4 + d / 4 + d / 4 + d ^ 2 / 4 := by ring
  linarith [h_t12_signed, h_t23_signed, h_path_signed, hgoal]

/-! ## General m-fold induced matching bound (HW Lemma 3.4 factored form)

For `m` vertex-disjoint BLR edges, the joint expectation factorizes by
independence into the `m`-th power of a single-edge expectation.  We
define the factored form recursively and prove the `d^m` bound by
induction on `m`, reducing the general matching case to the
single-edge inequality `abs_cube_avg_three_le_of_pm_one`.

Combined with a Fubini reduction from the `2m`-variable expectation to its
factored form, this gives `|E[∏ edges]| ≤ d(f)^m`. The case `m = 2` does the
Fubini reduction explicitly via `cube_avg_four_factor`. The multi-variable
statement of Lemma 3.4 for an arbitrary graph is proved separately below as
`abs_kCubeAvg_blr_prod_with_matching_le`.
-/

/--
**Factored m-disjoint-edges BLR product expectation**.

The single-edge expectation `E_{x,y} [f(x · y) · f(x) · f(y)]` raised to
the `m`-th power, expressed as a recursive product (rather than a
`Real.pow`) so the induction unfolds cleanly.
-/
noncomputable def mDisjointEdgesProductAvg (f : Boolean.Cube.Ω α → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      (Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
          f (BoolCube.mul x y) * f x * f y))) *
      mDisjointEdgesProductAvg f n

/--
**`m`-fold disjoint BLR product bound** (factored form).

For a `±1`-valued `f` with `|f̂(S)| ≤ d`, the `m`-th power of the
single-edge BLR expectation is bounded by `d^m` in absolute value.

Proof: induction on `m`.  The base case `m = 0` is trivially `1 ≤ d^0 = 1`.
The inductive step uses `abs_cube_avg_three_le_of_pm_one` for the new
single-edge factor and the induction hypothesis for the remaining
`m`-edge factor.
-/
theorem abs_mDisjointEdgesProductAvg_le (m : ℕ) {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ S : Finset α, |Boolean.Cube.fhat f S| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) :
    |mDisjointEdgesProductAvg f m| ≤ d ^ m := by
  induction m with
  | zero =>
    simp [mDisjointEdgesProductAvg]
  | succ n ih =>
    unfold mDisjointEdgesProductAvg
    rw [abs_mul]
    have hsingle :
        |Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
            f (BoolCube.mul x y) * f x * f y))| ≤ d :=
      abs_cube_avg_three_le_of_pm_one (d := d) f f f hf hfpm hfpm
    have hd_nonneg : 0 ≤ d := (abs_nonneg _).trans (hf ∅)
    have habs_n_nonneg : 0 ≤ |mDisjointEdgesProductAvg f n| := abs_nonneg _
    have hstep :
        |Boolean.Cube.avg (ι := α) (fun x : Boolean.Cube.Ω α =>
            Boolean.Cube.avg (ι := α) (fun y : Boolean.Cube.Ω α =>
              f (BoolCube.mul x y) * f x * f y))| *
          |mDisjointEdgesProductAvg f n| ≤
        d * d ^ n :=
      mul_le_mul hsingle ih habs_n_nonneg hd_nonneg
    have hpow : d * d ^ n = d ^ (n + 1) := by ring
    linarith [hstep, hpow]

/-! ## Universal BLR graph-test bound (HW Theorem 3.2)

For a graph `G = (Fin k, E)` on `k` vertices, the BLR *graph test* picks `k`
uniform samples `x^{(1)}, …, x^{(k)} ∈ Boolean.Cube.Ω α` and checks `f(x^{(i)} x^{(j)}) =
f(x^{(i)}) · f(x^{(j)})` for every edge `(i, j) ∈ E`.  Samorodnitsky–Trevisan
2000 showed that the acceptance probability satisfies

  e(G, f) ≤ 2^{-|E|} + d(f).

The proof expands the product of edge indicators via the algebraic identity
`∏ e ∈ E, (1 + t_e) = ∑ S ⊆ E, ∏ e ∈ S, t_e` (`Finset.prod_one_add`), pulls
the `2^{-|E|}` factor out, applies linearity of the multi-variable expectation,
and bounds every non-empty subset term using the multi-variable analogue of
Lemma 3.1.  `graphTestAcceptance_le_of_subset_bound` takes that analogue as a
hypothesis; the next section proves it (`abs_kCubeAvg_blr_prod_le_of_pm_one`) and
derives the unconditional bound `graphTestAcceptance_le`.
-/

/-- Multi-variable uniform expectation over `Fin k` independent samples on `Boolean.Cube.Ω α`. -/
noncomputable def kCubeAvg {k : ℕ} (F : (Fin k → Boolean.Cube.Ω α) → ℝ) : ℝ :=
  (∑ x : Fin k → Boolean.Cube.Ω α, F x) / (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ)

/-- Multi-variable expectation of a constant is the constant. -/
private lemma kCubeAvg_const {k : ℕ} (c : ℝ) :
    kCubeAvg (fun _ : Fin k → Boolean.Cube.Ω α => c) = c := by
  unfold kCubeAvg
  have hcard : (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ) ≠ 0 := by
    have h : 0 < Fintype.card (Fin k → Boolean.Cube.Ω α) := Fintype.card_pos
    exact_mod_cast h.ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Multi-variable expectation pulls a scalar out of a leading product. -/
private lemma kCubeAvg_const_mul {k : ℕ} (c : ℝ) (F : (Fin k → Boolean.Cube.Ω α) → ℝ) :
    kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α => c * F x) = c * kCubeAvg F := by
  unfold kCubeAvg
  rw [← Finset.mul_sum]
  ring

/-- Multi-variable expectation distributes over a finite sum. -/
private lemma kCubeAvg_sum {k : ℕ} {β : Type*} (s : Finset β)
    (F : β → (Fin k → Boolean.Cube.Ω α) → ℝ) :
    kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α => ∑ b ∈ s, F b x) =
      ∑ b ∈ s, kCubeAvg (F b) := by
  unfold kCubeAvg
  rw [Finset.sum_comm, Finset.sum_div]

/-- Multi-variable expectation respects pointwise absolute-value bounds. -/
private lemma abs_kCubeAvg_le_of_pointwise_bound {k : ℕ}
    (F : (Fin k → Boolean.Cube.Ω α) → ℝ) {c : ℝ}
    (hbound : ∀ x : Fin k → Boolean.Cube.Ω α, |F x| ≤ c) :
    |kCubeAvg F| ≤ c := by
  unfold kCubeAvg
  have hX_pos : 0 < (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin k → Boolean.Cube.Ω α))
  rw [abs_div, abs_of_pos hX_pos]
  rw [div_le_iff₀ hX_pos]
  calc
    |∑ x : Fin k → Boolean.Cube.Ω α, F x|
        ≤ ∑ x : Fin k → Boolean.Cube.Ω α, |F x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Fin k → Boolean.Cube.Ω α, c := Finset.sum_le_sum (fun x _ => hbound x)
    _ = (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ) * c := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = c * (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ) := by ring

/--
**Single-variable Fubini split for the multi-variable cube expectation.**

The uniform expectation over `Fin k → Boolean.Cube.Ω α` factors as the expectation
over `u : Boolean.Cube.Ω α` (independent fresh sample) of the expectation over a
function that is reassigned at index `i` to be `u`.

Proof by the bijection `(y, b) ↔ (y i, update y i b)` between
`(Fin k → Boolean.Cube.Ω α) × Boolean.Cube.Ω α` and `Boolean.Cube.Ω α × (Fin k → Boolean.Cube.Ω α)`.
-/
private lemma kCubeAvg_split_at_index {k : ℕ} (i : Fin k)
    (F : (Fin k → Boolean.Cube.Ω α) → ℝ) :
    Boolean.Cube.avg (ι := α) (fun u : Boolean.Cube.Ω α =>
      kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α => F (Function.update x i u))) =
      kCubeAvg F := by
  classical
  have hΩ_pos : (0 : ℝ) < (Fintype.card (Boolean.Cube.Ω α) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Boolean.Cube.Ω α))
  have hΩ_ne : (Fintype.card (Boolean.Cube.Ω α) : ℝ) ≠ 0 := ne_of_gt hΩ_pos
  have hX_pos : (0 : ℝ) < (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin k → Boolean.Cube.Ω α))
  have hX_ne : (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ) ≠ 0 := ne_of_gt hX_pos
  -- Equiv: (y, b) ↦ (y i, update y i b).  The inverse sends (u, x) to (update x i u, x i).
  let e : (Fin k → Boolean.Cube.Ω α) × Boolean.Cube.Ω α ≃ Boolean.Cube.Ω α × (Fin k → Boolean.Cube.Ω α) :=
  { toFun := fun p => (p.1 i, Function.update p.1 i p.2)
    invFun := fun p => (Function.update p.2 i p.1, p.2 i)
    left_inv := by
      rintro ⟨y, b⟩
      refine Prod.ext ?_ ?_
      · -- (update (update y i b) i (y i)) = y
        change Function.update (Function.update y i b) i (y i) = y
        rw [Function.update_idem, Function.update_eq_self]
      · -- (update y i b) i = b
        change (Function.update y i b) i = b
        exact Function.update_self i b y
    right_inv := by
      rintro ⟨u, x⟩
      refine Prod.ext ?_ ?_
      · -- (update x i u) i = u
        change (Function.update x i u) i = u
        exact Function.update_self i u x
      · -- update (update x i u) i (x i) = x
        change Function.update (Function.update x i u) i (x i) = x
        rw [Function.update_idem, Function.update_eq_self] }
  have hkey :
      ∑ u : Boolean.Cube.Ω α, ∑ x : Fin k → Boolean.Cube.Ω α, F (Function.update x i u) =
        Fintype.card (Boolean.Cube.Ω α) • (∑ y : Fin k → Boolean.Cube.Ω α, F y) := by
    rw [Finset.sum_comm]
    rw [show (∑ x : Fin k → Boolean.Cube.Ω α, ∑ u : Boolean.Cube.Ω α, F (Function.update x i u)) =
              ∑ p : (Fin k → Boolean.Cube.Ω α) × Boolean.Cube.Ω α, F (Function.update p.1 i p.2) from
      (Fintype.sum_prod_type' (fun x u => F (Function.update x i u))).symm]
    -- Reindex along the bijection `e`.
    have hreindex :
        (∑ p : (Fin k → Boolean.Cube.Ω α) × Boolean.Cube.Ω α, F (Function.update p.1 i p.2)) =
          (∑ q : Boolean.Cube.Ω α × (Fin k → Boolean.Cube.Ω α), F q.2) := by
      apply Finset.sum_bij (fun p _ => e p)
      · intro p _; exact Finset.mem_univ _
      · intro p _ p' _ h; exact e.injective h
      · intro q _
        exact ⟨e.symm q, Finset.mem_univ _, e.apply_symm_apply q⟩
      · intro p _
        show F (Function.update p.1 i p.2) = F (e p).2
        rfl
    rw [hreindex]
    rw [show (∑ q : Boolean.Cube.Ω α × (Fin k → Boolean.Cube.Ω α), F q.2) =
            ∑ u : Boolean.Cube.Ω α, ∑ y : Fin k → Boolean.Cube.Ω α, F y from
      Fintype.sum_prod_type (fun q : Boolean.Cube.Ω α × (Fin k → Boolean.Cube.Ω α) => F q.2)]
    -- Inner sum is constant in u: result is card · ∑_y F y.
    rw [Finset.sum_const, Finset.card_univ]
  unfold kCubeAvg Boolean.Cube.avg
  rw [show (1 : ℝ) / (Fintype.card (Boolean.Cube.Ω α) : ℝ) *
          (∑ u : Boolean.Cube.Ω α, (∑ x : Fin k → Boolean.Cube.Ω α, F (Function.update x i u)) /
            (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ)) =
        (∑ u : Boolean.Cube.Ω α, ∑ x : Fin k → Boolean.Cube.Ω α, F (Function.update x i u)) /
          ((Fintype.card (Boolean.Cube.Ω α) : ℝ) * (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ)) from by
    rw [← Finset.sum_div]
    ring]
  rw [hkey, nsmul_eq_mul]
  field_simp

/--
**Two-variable Fubini split for the multi-variable cube expectation.**

For distinct indices `i ≠ j`, the multi-variable expectation factors through
double averaging over two fresh samples `u` (replacing position `i`) and `v`
(replacing position `j`).  Proof: apply `kCubeAvg_split_at_index` twice and
use `Function.update_comm` to reorder the updates.
-/
private lemma kCubeAvg_split_at_two_indices {k : ℕ} {i j : Fin k} (hij : i ≠ j)
    (F : (Fin k → Boolean.Cube.Ω α) → ℝ) :
    Boolean.Cube.avg (ι := α) (fun u : Boolean.Cube.Ω α =>
      Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
        kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α =>
          F (Function.update (Function.update x i u) j v)))) =
      kCubeAvg F := by
  classical
  -- Split off coordinate `i`.
  rw [← kCubeAvg_split_at_index i F]
  -- For each fixed `u`, split off coordinate `j`.
  apply congrArg
  funext u
  rw [← kCubeAvg_split_at_index j (fun y : Fin k → Boolean.Cube.Ω α => F (Function.update y i u))]
  -- Reorder updates: update (update x i u) j v = update (update x j v) i u.
  apply congrArg
  funext v
  apply congrArg
  funext x
  exact congrArg F (Function.update_comm hij u v x)

/--
**Commutation of Boolean.Cube.avg with kCubeAvg.**

Single-variable cube averaging commutes with the multi-variable cube
expectation.  Proof: both sides reduce to the iterated finite sum
`(∑_u ∑_y F u y) / (N_Ω · N_k)`, which agrees with `(∑_y ∑_u F u y) / (N_Ω · N_k)`
by `Finset.sum_comm`.
-/
private lemma cube_avg_kCubeAvg_comm {k : ℕ}
    (F : Boolean.Cube.Ω α → (Fin k → Boolean.Cube.Ω α) → ℝ) :
    Boolean.Cube.avg (ι := α) (fun u : Boolean.Cube.Ω α =>
      kCubeAvg (fun y : Fin k → Boolean.Cube.Ω α => F u y)) =
      kCubeAvg (fun y : Fin k → Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun u : Boolean.Cube.Ω α => F u y)) := by
  classical
  unfold kCubeAvg Boolean.Cube.avg
  -- Both sides equal `(∑_u ∑_y F u y) / (N_Ω · N_k)`.
  have hN_Ω : (Fintype.card (Boolean.Cube.Ω α) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Boolean.Cube.Ω α)).ne'
  have hN_k : (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin k → Boolean.Cube.Ω α)).ne'
  rw [show (1 : ℝ) / (Fintype.card (Boolean.Cube.Ω α) : ℝ) *
        ∑ u : Boolean.Cube.Ω α, (∑ y : Fin k → Boolean.Cube.Ω α, F u y) /
          (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ) =
        (∑ u : Boolean.Cube.Ω α, ∑ y : Fin k → Boolean.Cube.Ω α, F u y) /
          ((Fintype.card (Boolean.Cube.Ω α) : ℝ) *
            (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ)) from by
    rw [← Finset.sum_div]
    ring]
  rw [show (∑ y : Fin k → Boolean.Cube.Ω α,
        (1 : ℝ) / (Fintype.card (Boolean.Cube.Ω α) : ℝ) *
          ∑ u : Boolean.Cube.Ω α, F u y) /
            (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ) =
        (∑ y : Fin k → Boolean.Cube.Ω α, ∑ u : Boolean.Cube.Ω α, F u y) /
          ((Fintype.card (Boolean.Cube.Ω α) : ℝ) *
            (Fintype.card (Fin k → Boolean.Cube.Ω α) : ℝ)) from by
    rw [← Finset.mul_sum]
    ring]
  rw [Finset.sum_comm]

/--
**Pointwise (u, v)-3-function Fourier bound** for the multi-variable cube avg.

Given a `±1`-valued `f` with `d(f) ≤ d` and `±1`-valued auxiliary functions
`g, h : Boolean.Cube.Ω α → ℝ`, the double Boolean-cube expectation

  `Cube.avg_u Cube.avg_v [f(u v) · g u · h v]`

has absolute value at most `d`.  This is `abs_cube_avg_three_le_of_pm_one`.
-/
private lemma abs_cube_avg_two_three_function_le_of_pm_one {d : ℝ}
    (f g h : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ S : Finset α, |Boolean.Cube.fhat f S| ≤ d)
    (hg_pm : ∀ x, g x * g x = 1)
    (hh_pm : ∀ x, h x * h x = 1) :
    |Boolean.Cube.avg (ι := α) (fun u : Boolean.Cube.Ω α =>
      Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
        f (BoolCube.mul u v) * g u * h v))| ≤ d :=
  abs_cube_avg_three_le_of_pm_one (d := d) f g h hf hg_pm hh_pm

/-- **Acceptance probability of the BLR graph test** on the graph `(Fin k, E)`.

The verifier samples `x : Fin k → Boolean.Cube.Ω α` uniformly and accepts iff
`f(x_i · x_j) = f(x_i) · f(x_j)` for every edge `(i, j) ∈ E`.  Encoded as the
expectation of the product of the edge indicators `(1 + f(x_i x_j) f(x_i) f(x_j)) / 2`,
which are `{0, 1}`-valued when `f` is `±1`-valued.
-/
noncomputable def graphTestAcceptance {k : ℕ}
    (E : Finset (Fin k × Fin k)) (f : Boolean.Cube.Ω α → ℝ) : ℝ :=
  kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α =>
    ∏ e ∈ E,
      (1 + f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)) / 2)

/--
**HW Theorem 3.2** [Samorodnitsky–Trevisan 2000], conditional form.

For a `±1`-valued `f : Boolean.Cube.Ω α → ℝ` with Fourier distance bounded by `d`, the
BLR graph test on any graph `(Fin k, E)` accepts with probability at most
`2^{-|E|} + d`, conditional on the multi-variable Lemma 3.1 bound:
the expectation of `∏_{(i,j) ∈ S} f(x_i x_j) f(x_i) f(x_j)` has absolute value
at most `d` for every non-empty subset `S ⊆ E`.

Proof outline: expand each edge factor `(1 + t_e)/2 = (1/2)(1 + t_e)`, pull
the `(1/2)^|E|` factor out of the expectation, apply `Finset.prod_one_add` to
get a sum over `S ⊆ E`, then use linearity to push the expectation inside.
The `S = ∅` term contributes `1`; each non-empty term has absolute value at
most `d` by hypothesis.  There are `2^|E| - 1` non-empty subsets, giving the
bound `(1/2)^|E| · (1 + (2^|E| - 1) d) = (1/2)^|E| + (1 - (1/2)^|E|) d`
which is at most `(1/2)^|E| + d` when `0 ≤ d`.
-/
theorem graphTestAcceptance_le_of_subset_bound {k : ℕ}
    (E : Finset (Fin k × Fin k)) (f : Boolean.Cube.Ω α → ℝ) {d : ℝ}
    (hd_nonneg : 0 ≤ d)
    (hsubset_bound : ∀ S ∈ E.powerset, S.Nonempty →
      |kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α =>
        ∏ e ∈ S, f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2))| ≤ d) :
    graphTestAcceptance E f ≤ (1 : ℝ) / 2 ^ E.card + d := by
  classical
  -- Local shorthand for the edge "product factor" `t_e(x) := f(x_i x_j) f(x_i) f(x_j)`.
  set t : Fin k × Fin k → (Fin k → Boolean.Cube.Ω α) → ℝ :=
    fun e x => f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2) with ht_def
  -- Step 1: factor the edge indicator and expand via `Finset.prod_one_add`.
  have hintegrand : ∀ x : Fin k → Boolean.Cube.Ω α,
      (∏ e ∈ E, (1 + t e x) / 2) =
        (1 / 2 : ℝ) ^ E.card *
          ∑ S ∈ E.powerset, ∏ e ∈ S, t e x := by
    intro x
    have heq : (∏ e ∈ E, (1 + t e x) / 2) =
        (∏ _e ∈ E, (1 / 2 : ℝ)) * (∏ e ∈ E, (1 + t e x)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro e _; ring
    rw [heq, Finset.prod_const, Finset.prod_one_add]
  -- Step 2: replace the integrand and pull scalar / sum out of `kCubeAvg`.
  unfold graphTestAcceptance
  have hrw :
      (fun x : Fin k → Boolean.Cube.Ω α =>
        ∏ e ∈ E,
          (1 + f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)) / 2) =
      (fun x => (1 / 2 : ℝ) ^ E.card * ∑ S ∈ E.powerset, ∏ e ∈ S, t e x) := by
    funext x; exact hintegrand x
  rw [hrw, kCubeAvg_const_mul, kCubeAvg_sum]
  -- Step 3: peel the `S = ∅` term out of the sum.
  have h_empty_mem : (∅ : Finset (Fin k × Fin k)) ∈ E.powerset :=
    Finset.empty_mem_powerset E
  rw [← Finset.add_sum_erase E.powerset
        (fun S => kCubeAvg (fun x => ∏ e ∈ S, t e x)) h_empty_mem]
  rw [← Finset.sdiff_singleton_eq_erase]
  -- The empty product equals `1`, so the empty average equals `1`.
  have hempty_avg :
      kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α =>
        ∏ e ∈ (∅ : Finset (Fin k × Fin k)), t e x) = 1 := by
    have heq : (fun x : Fin k → Boolean.Cube.Ω α =>
        ∏ e ∈ (∅ : Finset (Fin k × Fin k)), t e x) = (fun _ => (1 : ℝ)) := by
      funext x; simp
    rw [heq]; exact kCubeAvg_const 1
  rw [hempty_avg]
  -- Step 4: every non-empty term is bounded by `d` (signed form of hypothesis).
  have hterm : ∀ S ∈ E.powerset \ {∅},
      kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α => ∏ e ∈ S, t e x) ≤ d := by
    intro S hS
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hS
    have hnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS.2
    exact (abs_le.mp (hsubset_bound S hS.1 hnonempty)).2
  have hsum_bound :
      ∑ S ∈ E.powerset \ {∅},
        kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α => ∏ e ∈ S, t e x) ≤
          ((E.powerset \ {∅}).card : ℝ) * d := by
    calc
      ∑ S ∈ E.powerset \ {∅}, kCubeAvg (fun x => ∏ e ∈ S, t e x)
          ≤ ∑ _S ∈ E.powerset \ {∅}, d :=
            Finset.sum_le_sum hterm
      _ = ((E.powerset \ {∅}).card : ℝ) * d := by
            rw [Finset.sum_const, nsmul_eq_mul]
  -- Step 5: count `(E.powerset \ {∅}).card = 2^|E| - 1`.
  have h_card_eq : ((E.powerset \ {∅}).card : ℝ) = (2 : ℝ) ^ E.card - 1 := by
    have h_subset : ({∅} : Finset (Finset (Fin k × Fin k))) ⊆ E.powerset :=
      Finset.singleton_subset_iff.mpr h_empty_mem
    have hcard_nat : (E.powerset \ {∅}).card = 2 ^ E.card - 1 := by
      rw [Finset.card_sdiff_of_subset h_subset, Finset.card_singleton,
          Finset.card_powerset]
    have hpow_pos_nat : 0 < 2 ^ E.card := pow_pos (by norm_num : (0 : ℕ) < 2) _
    have h1le : 1 ≤ 2 ^ E.card := hpow_pos_nat
    rw [hcard_nat, Nat.cast_sub h1le]
    push_cast
    ring
  -- Step 6: arithmetic to combine into the final bound.
  have hpow_half_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ E.card := by positivity
  have hpow_half_le_one : (1 / 2 : ℝ) ^ E.card ≤ 1 := by
    exact pow_le_one₀ (n := E.card) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have h_factor_eq :
      (1 / 2 : ℝ) ^ E.card * ((2 : ℝ) ^ E.card - 1) = 1 - (1 / 2 : ℝ) ^ E.card := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ E.card := pow_pos (by norm_num) _
    have hhalfpow : (1 / 2 : ℝ) ^ E.card = 1 / (2 : ℝ) ^ E.card := by
      rw [div_pow, one_pow]
    rw [hhalfpow]
    field_simp
  calc
    (1 / 2 : ℝ) ^ E.card *
        (1 + ∑ S ∈ E.powerset \ {∅},
          kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α => ∏ e ∈ S, t e x))
        ≤ (1 / 2 : ℝ) ^ E.card *
            (1 + ((E.powerset \ {∅}).card : ℝ) * d) := by
          apply mul_le_mul_of_nonneg_left _ hpow_half_nonneg
          linarith [hsum_bound]
    _ = (1 / 2 : ℝ) ^ E.card +
            ((1 / 2 : ℝ) ^ E.card * ((E.powerset \ {∅}).card : ℝ)) * d := by
          ring
    _ = (1 / 2 : ℝ) ^ E.card + (1 - (1 / 2 : ℝ) ^ E.card) * d := by
          rw [h_card_eq, h_factor_eq]
    _ ≤ (1 / 2 : ℝ) ^ E.card + d := by
          have hle : (1 - (1 / 2 : ℝ) ^ E.card) * d ≤ 1 * d := by
            apply mul_le_mul_of_nonneg_right _ hd_nonneg
            linarith
          linarith
    _ = (1 : ℝ) / 2 ^ E.card + d := by
          rw [div_pow, one_pow]

/-! ## Unconditional HW Lemma 3.1 (multi-variable single-edge bound)

For a `±1`-valued `f` with Fourier distance bounded by `d`, the multi-variable
expectation of `∏_{e ∈ S} f(x_{e.1} x_{e.2}) f(x_{e.1}) f(x_{e.2})` is bounded
by `d` in absolute value, for any non-empty `S ⊆ Fin k × Fin k` that has no
self-loops and is antisymmetric (no edge appears in both directions).

The proof picks an edge `(i₀, j₀) ∈ S`, applies two-variable Fubini and
average commutation to reduce to a pointwise (over `y`) bound on the inner
`avg_u avg_v` expectation, then factors the integrand as
`f(u·v) · g(y, u) · h(y, v) · K(y)` and applies the 3-function bound.

This discharges the `hsubset_bound` hypothesis of
`graphTestAcceptance_le_of_subset_bound`, giving the unconditional form of Theorem 3.2.
-/

/-- A product of `±1`-valued reals is itself `±1`-valued. -/
private lemma prod_pm_one {β : Type*} (s : Finset β) (φ : β → ℝ)
    (h : ∀ x ∈ s, φ x * φ x = 1) :
    (∏ x ∈ s, φ x) * (∏ x ∈ s, φ x) = 1 := by
  classical
  rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl (fun x hx => h x hx)]
  exact Finset.prod_const_one

/-- Bound on the `(u, v)`-average of a 3-function form with an extra constant
factor `K`.  Given `g, h : Boolean.Cube.Ω α → ℝ` both `±1`-valued and a real `K` with
`K² = 1`, the average `avg_u avg_v [f(uv) g(u) h(v) · K]` is bounded by `d` in
absolute value. -/
private lemma abs_avg_three_function_with_K_le {d : ℝ}
    (f g h : Boolean.Cube.Ω α → ℝ) (K : ℝ)
    (hf : ∀ A : Finset α, |Boolean.Cube.fhat f A| ≤ d)
    (hg_pm : ∀ x, g x * g x = 1)
    (hh_pm : ∀ x, h x * h x = 1)
    (hK_pm : K * K = 1) :
    |Boolean.Cube.avg (ι := α) (fun u : Boolean.Cube.Ω α =>
      Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
        f (BoolCube.mul u v) * g u * h v * K))| ≤ d := by
  have habs_K : |K| = 1 := by
    have hsq_K : K ^ 2 = 1 := by rw [sq]; exact hK_pm
    have : |K| ^ 2 = 1 := by rw [sq_abs]; exact hsq_K
    have habs_nonneg : 0 ≤ |K| := abs_nonneg K
    nlinarith [this, habs_nonneg]
  have hd_nonneg : 0 ≤ d := (abs_nonneg _).trans (hf ∅)
  have h_three := abs_cube_avg_three_le_of_pm_one (d := d) f g h hf hg_pm hh_pm
  have hpull_v : ∀ u : Boolean.Cube.Ω α,
      Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
        f (BoolCube.mul u v) * g u * h v * K) =
      K * Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
        f (BoolCube.mul u v) * g u * h v) := by
    intro u
    rw [show (fun v : Boolean.Cube.Ω α => f (BoolCube.mul u v) * g u * h v * K) =
          (fun v => K * (f (BoolCube.mul u v) * g u * h v)) from by
      funext v; ring]
    exact Fourier.cube_avg_const_mul K _
  rw [show (fun u : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
          f (BoolCube.mul u v) * g u * h v * K)) =
      (fun u : Boolean.Cube.Ω α => K *
        Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
          f (BoolCube.mul u v) * g u * h v)) from by
    funext u; exact hpull_v u]
  rw [Fourier.cube_avg_const_mul K _]
  rw [abs_mul, habs_K, one_mul]
  exact h_three

/-- **Generic factored multi-variable Fourier bound.**

For a `±1`-valued `f` with `d(f) ≤ d`, distinct indices `i₀ ≠ j₀`, and any
"factorization" of an integrand `T` at the special pair `(i₀, j₀)` into the
3-function-plus-constant form `f(u·v) · g(y, u) · h(y, v) · K(y)` with `g`,
`h`, `K` all `±1`-valued, the multi-variable expectation `|kCubeAvg T|` is
bounded by `d`.

This is the abstract content of the unconditional multi-variable Lemma 3.1
(HW), reduced to the verification of the factorization.
-/
private theorem abs_kCubeAvg_le_of_factor {k : ℕ} {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (g h : (Fin k → Boolean.Cube.Ω α) → Boolean.Cube.Ω α → ℝ)
    (K : (Fin k → Boolean.Cube.Ω α) → ℝ)
    (T : (Fin k → Boolean.Cube.Ω α) → ℝ)
    (hf : ∀ A : Finset α, |Boolean.Cube.fhat f A| ≤ d)
    (hg_pm : ∀ y u, g y u * g y u = 1)
    (hh_pm : ∀ y v, h y v * h y v = 1)
    (hK_pm : ∀ y, K y * K y = 1)
    (h_factor : ∀ y u v, T (Function.update (Function.update y i₀ u) j₀ v) =
      f (BoolCube.mul u v) * g y u * h y v * K y) :
    |kCubeAvg T| ≤ d := by
  classical
  -- Step 1: Fubini split at (i₀, j₀).
  rw [← kCubeAvg_split_at_two_indices hij T]
  -- Step 2: Commute kCubeAvg_y outside Cube.avg_v.
  rw [show (fun u : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
          kCubeAvg (fun y : Fin k → Boolean.Cube.Ω α =>
            T (Function.update (Function.update y i₀ u) j₀ v)))) =
      (fun u : Boolean.Cube.Ω α =>
        kCubeAvg (fun y : Fin k → Boolean.Cube.Ω α =>
          Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
            T (Function.update (Function.update y i₀ u) j₀ v)))) from by
    funext u
    exact cube_avg_kCubeAvg_comm
      (fun v y => T (Function.update (Function.update y i₀ u) j₀ v))]
  -- Step 3: Commute kCubeAvg_y outside Cube.avg_u.
  rw [cube_avg_kCubeAvg_comm
    (fun u y => Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
      T (Function.update (Function.update y i₀ u) j₀ v)))]
  -- Step 4: pointwise bound on `y`.
  apply abs_kCubeAvg_le_of_pointwise_bound
  intro y
  -- The inner avg over (u, v) of T factors as 3-function-plus-K form.
  rw [show (fun u : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
        T (Function.update (Function.update y i₀ u) j₀ v))) =
      (fun u : Boolean.Cube.Ω α => Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
        f (BoolCube.mul u v) * g y u * h y v * K y)) from by
    funext u; apply congrArg; funext v
    exact h_factor y u v]
  exact abs_avg_three_function_with_K_le
    (d := d) f (g y) (h y) (K y) hf (hg_pm y) (hh_pm y) (hK_pm y)

/-! ### BLR-specific factorization

We now instantiate the generic factored bound for the BLR product
`∏_{e ∈ S} t_e(x)` where `t_e(x) = f(x_{e.1} x_{e.2}) f(x_{e.1}) f(x_{e.2})`.
The factorization separates `S` into four edge-type partitions:

- `S ∩ {(i₀, j₀)}` — the special edge, contributing `f(u·v) f(u) f(v)`.
- edges touching `i₀` only — contribute `±1` factors depending on `u` and `y`.
- edges touching `j₀` only — depend on `v` and `y`.
- edges touching neither — depend only on `y`.

Under the antisymmetry hypothesis (no edge appears in both orientations), the
"touches both" partition reduces to `{(i₀, j₀)}` exactly.
-/

/-- The BLR `g`-factor for the unconditional Lemma 3.1: `f(u)` times the product, over the
edges of `S \ {(i₀, j₀)}` that touch `i₀` (under antisymmetry and no self-loops these do not
touch `j₀`), of the BLR edge factor, evaluated at the assignment `y` with position `i₀`
overridden to `u`. -/
private noncomputable def blrG {k : ℕ} (S : Finset (Fin k × Fin k))
    (f : Boolean.Cube.Ω α → ℝ) (i₀ j₀ : Fin k)
    (y : Fin k → Boolean.Cube.Ω α) (u : Boolean.Cube.Ω α) : ℝ :=
  f u *
    ∏ e ∈ (S.erase (i₀, j₀)).filter (fun e => e.1 = i₀ ∨ e.2 = i₀),
      f (BoolCube.mul ((Function.update y i₀ u) e.1)
          ((Function.update y i₀ u) e.2)) *
      f ((Function.update y i₀ u) e.1) *
      f ((Function.update y i₀ u) e.2)

/-- The BLR `h`-factor: `f(v)` times the product, over the edges of `S \ {(i₀, j₀)}` that
touch `j₀` but not `i₀`, of the BLR edge factor at `y` with position `j₀` overridden to `v`.
Symmetric to `blrG`. -/
private noncomputable def blrH {k : ℕ} (S : Finset (Fin k × Fin k))
    (f : Boolean.Cube.Ω α → ℝ) (i₀ j₀ : Fin k)
    (y : Fin k → Boolean.Cube.Ω α) (v : Boolean.Cube.Ω α) : ℝ :=
  f v *
    ∏ e ∈ (S.erase (i₀, j₀)).filter
        (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀) ∧ (e.1 = j₀ ∨ e.2 = j₀)),
      f (BoolCube.mul ((Function.update y j₀ v) e.1)
          ((Function.update y j₀ v) e.2)) *
      f ((Function.update y j₀ v) e.1) *
      f ((Function.update y j₀ v) e.2)

/-- The BLR `K`-factor: product over edges in `S \ {(i₀, j₀)}` touching
neither `i₀` nor `j₀`, of the standard BLR factor evaluated at the "rest"
assignment `y`. -/
private noncomputable def blrK {k : ℕ} (S : Finset (Fin k × Fin k))
    (f : Boolean.Cube.Ω α → ℝ) (i₀ j₀ : Fin k) (y : Fin k → Boolean.Cube.Ω α) : ℝ :=
  ∏ e ∈ (S.erase (i₀, j₀)).filter
      (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀) ∧ ¬(e.1 = j₀ ∨ e.2 = j₀)),
    f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)

/-- A single BLR edge factor `f(a·b) f(a) f(b)` for `±1`-valued `f` squares to `1`. -/
private lemma blr_factor_pm_one {α : Type*} (f : Boolean.Cube.Ω α → ℝ)
    (hfpm : ∀ x, f x * f x = 1) (a b : Boolean.Cube.Ω α) :
    (f (BoolCube.mul a b) * f a * f b) * (f (BoolCube.mul a b) * f a * f b) = 1 := by
  have h1 := hfpm (BoolCube.mul a b)
  have h2 := hfpm a
  have h3 := hfpm b
  calc
    (f (BoolCube.mul a b) * f a * f b) * (f (BoolCube.mul a b) * f a * f b)
        = (f (BoolCube.mul a b) * f (BoolCube.mul a b)) * (f a * f a) * (f b * f b) := by
          ring
    _ = 1 * 1 * 1 := by rw [h1, h2, h3]
    _ = 1 := by ring

/-- `blrG y u` squares to `1`: it's a product of `±1` values, hence `±1`. -/
private lemma blrG_sq_eq_one {k : ℕ} {α : Type*} (S : Finset (Fin k × Fin k))
    (f : Boolean.Cube.Ω α → ℝ) (i₀ j₀ : Fin k)
    (hfpm : ∀ x, f x * f x = 1)
    (y : Fin k → Boolean.Cube.Ω α) (u : Boolean.Cube.Ω α) :
    blrG S f i₀ j₀ y u * blrG S f i₀ j₀ y u = 1 := by
  classical
  unfold blrG
  have hu := hfpm u
  have h_prod_sq :
      (∏ e ∈ (S.erase (i₀, j₀)).filter (fun e => e.1 = i₀ ∨ e.2 = i₀),
          f (BoolCube.mul ((Function.update y i₀ u) e.1)
              ((Function.update y i₀ u) e.2)) *
          f ((Function.update y i₀ u) e.1) *
          f ((Function.update y i₀ u) e.2)) *
      (∏ e ∈ (S.erase (i₀, j₀)).filter (fun e => e.1 = i₀ ∨ e.2 = i₀),
          f (BoolCube.mul ((Function.update y i₀ u) e.1)
              ((Function.update y i₀ u) e.2)) *
          f ((Function.update y i₀ u) e.1) *
          f ((Function.update y i₀ u) e.2)) = 1 := by
    apply prod_pm_one
    intro e _
    exact blr_factor_pm_one f hfpm _ _
  nlinarith [hu, h_prod_sq]

/-- `blrH y v` squares to `1`. -/
private lemma blrH_sq_eq_one {k : ℕ} {α : Type*} (S : Finset (Fin k × Fin k))
    (f : Boolean.Cube.Ω α → ℝ) (i₀ j₀ : Fin k)
    (hfpm : ∀ x, f x * f x = 1)
    (y : Fin k → Boolean.Cube.Ω α) (v : Boolean.Cube.Ω α) :
    blrH S f i₀ j₀ y v * blrH S f i₀ j₀ y v = 1 := by
  classical
  unfold blrH
  have hv := hfpm v
  have h_prod_sq :
      (∏ e ∈ (S.erase (i₀, j₀)).filter
          (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀) ∧ (e.1 = j₀ ∨ e.2 = j₀)),
          f (BoolCube.mul ((Function.update y j₀ v) e.1)
              ((Function.update y j₀ v) e.2)) *
          f ((Function.update y j₀ v) e.1) *
          f ((Function.update y j₀ v) e.2)) *
      (∏ e ∈ (S.erase (i₀, j₀)).filter
          (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀) ∧ (e.1 = j₀ ∨ e.2 = j₀)),
          f (BoolCube.mul ((Function.update y j₀ v) e.1)
              ((Function.update y j₀ v) e.2)) *
          f ((Function.update y j₀ v) e.1) *
          f ((Function.update y j₀ v) e.2)) = 1 := by
    apply prod_pm_one
    intro e _
    exact blr_factor_pm_one f hfpm _ _
  nlinarith [hv, h_prod_sq]

/-- `blrK y` squares to `1`. -/
private lemma blrK_sq_eq_one {k : ℕ} {α : Type*} (S : Finset (Fin k × Fin k))
    (f : Boolean.Cube.Ω α → ℝ) (i₀ j₀ : Fin k)
    (hfpm : ∀ x, f x * f x = 1)
    (y : Fin k → Boolean.Cube.Ω α) :
    blrK S f i₀ j₀ y * blrK S f i₀ j₀ y = 1 := by
  classical
  unfold blrK
  apply prod_pm_one
  intro e _
  exact blr_factor_pm_one f hfpm _ _

/-- "Drop `j₀`" evaluation: for an edge `e` not touching `j₀`, evaluating its
BLR factor at `update (update y i₀ u) j₀ v` is the same as at `update y i₀ u`. -/
private lemma blr_factor_eval_drop_j {k : ℕ} {α : Type*}
    (f : Boolean.Cube.Ω α → ℝ) (y : Fin k → Boolean.Cube.Ω α) (i₀ j₀ : Fin k)
    (u v : Boolean.Cube.Ω α) (e : Fin k × Fin k)
    (hej : ¬(e.1 = j₀ ∨ e.2 = j₀)) :
    f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
        ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
    f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
    f ((Function.update (Function.update y i₀ u) j₀ v) e.2) =
    f (BoolCube.mul ((Function.update y i₀ u) e.1) ((Function.update y i₀ u) e.2)) *
    f ((Function.update y i₀ u) e.1) * f ((Function.update y i₀ u) e.2) := by
  have h1 : e.1 ≠ j₀ := fun h => hej (Or.inl h)
  have h2 : e.2 ≠ j₀ := fun h => hej (Or.inr h)
  rw [Function.update_of_ne h1 v (Function.update y i₀ u),
      Function.update_of_ne h2 v (Function.update y i₀ u)]

/-- "Drop `i₀`" evaluation: for an edge `e` not touching `i₀`, evaluating its
BLR factor at `update (update y i₀ u) j₀ v` is the same as at `update y j₀ v`. -/
private lemma blr_factor_eval_drop_i {k : ℕ} {α : Type*}
    (f : Boolean.Cube.Ω α → ℝ) (y : Fin k → Boolean.Cube.Ω α) (i₀ j₀ : Fin k) (hij : i₀ ≠ j₀)
    (u v : Boolean.Cube.Ω α) (e : Fin k × Fin k)
    (hei : ¬(e.1 = i₀ ∨ e.2 = i₀)) :
    f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
        ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
    f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
    f ((Function.update (Function.update y i₀ u) j₀ v) e.2) =
    f (BoolCube.mul ((Function.update y j₀ v) e.1) ((Function.update y j₀ v) e.2)) *
    f ((Function.update y j₀ v) e.1) * f ((Function.update y j₀ v) e.2) := by
  have h1i : e.1 ≠ i₀ := fun h => hei (Or.inl h)
  have h2i : e.2 ≠ i₀ := fun h => hei (Or.inr h)
  rw [Function.update_comm hij u v y]
  rw [Function.update_of_ne h1i u (Function.update y j₀ v),
      Function.update_of_ne h2i u (Function.update y j₀ v)]

/-- "Drop both" evaluation: for an edge `e` touching neither `i₀` nor `j₀`,
evaluating its BLR factor at `update (update y i₀ u) j₀ v` is the same as at
`y`. -/
private lemma blr_factor_eval_drop_both {k : ℕ} {α : Type*}
    (f : Boolean.Cube.Ω α → ℝ) (y : Fin k → Boolean.Cube.Ω α) (i₀ j₀ : Fin k)
    (u v : Boolean.Cube.Ω α) (e : Fin k × Fin k)
    (hei : ¬(e.1 = i₀ ∨ e.2 = i₀)) (hej : ¬(e.1 = j₀ ∨ e.2 = j₀)) :
    f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
        ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
    f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
    f ((Function.update (Function.update y i₀ u) j₀ v) e.2) =
    f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2) := by
  have h1i : e.1 ≠ i₀ := fun h => hei (Or.inl h)
  have h2i : e.2 ≠ i₀ := fun h => hei (Or.inr h)
  have h1j : e.1 ≠ j₀ := fun h => hej (Or.inl h)
  have h2j : e.2 ≠ j₀ := fun h => hej (Or.inr h)
  rw [Function.update_of_ne h1j v (Function.update y i₀ u),
      Function.update_of_ne h2j v (Function.update y i₀ u),
      Function.update_of_ne h1i u y,
      Function.update_of_ne h2i u y]

/-- The special-edge `t_{(i₀, j₀)}` factor at `update update y i₀ u j₀ v`
simplifies to `f(u·v) f(u) f(v)`. -/
private lemma blr_special_eval {k : ℕ} {α : Type*}
    (f : Boolean.Cube.Ω α → ℝ) (y : Fin k → Boolean.Cube.Ω α) {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (u v : Boolean.Cube.Ω α) :
    f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) i₀)
        ((Function.update (Function.update y i₀ u) j₀ v) j₀)) *
    f ((Function.update (Function.update y i₀ u) j₀ v) i₀) *
    f ((Function.update (Function.update y i₀ u) j₀ v) j₀) =
    f (BoolCube.mul u v) * f u * f v := by
  have h_i0 : (Function.update (Function.update y i₀ u) j₀ v) i₀ = u := by
    rw [Function.update_of_ne hij v (Function.update y i₀ u)]
    exact Function.update_self i₀ u y
  have h_j0 : (Function.update (Function.update y i₀ u) j₀ v) j₀ = v :=
    Function.update_self j₀ v (Function.update y i₀ u)
  rw [h_i0, h_j0]

/-- For an edge `e ∈ S.erase (i₀, j₀)` that touches `i₀`, under the no-self-loop
and no-reverse hypotheses, `e` does not touch `j₀`. -/
private lemma touchesI_not_touchesJ {k : ℕ}
    (S : Finset (Fin k × Fin k)) {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (h_no_rev : (j₀, i₀) ∉ S)
    (hS_no_self_loop : ∀ e ∈ S, e.1 ≠ e.2)
    (e : Fin k × Fin k) (he_in : e ∈ S.erase (i₀, j₀))
    (he_touchI : e.1 = i₀ ∨ e.2 = i₀) :
    ¬(e.1 = j₀ ∨ e.2 = j₀) := by
  intro hj
  -- e touches both i₀ and j₀.  Possible cases: e = (i₀, j₀), (j₀, i₀), (i₀, i₀), (j₀, j₀).
  -- (i₀, j₀) is excluded since e ∈ S.erase (i₀, j₀).
  -- (i₀, i₀) and (j₀, j₀) are self-loops, excluded by hS_no_self_loop.
  -- (j₀, i₀) is excluded by h_no_rev.
  have heS : e ∈ S := (Finset.mem_erase.mp he_in).2
  have hne : e ≠ (i₀, j₀) := (Finset.mem_erase.mp he_in).1
  have hno_self : e.1 ≠ e.2 := hS_no_self_loop e heS
  rcases he_touchI with hi1 | hi2
  · rcases hj with hj1 | hj2
    · -- e.1 = i₀ ∧ e.1 = j₀: contradiction with hij.
      exact hij (hi1.symm.trans hj1)
    · -- e.1 = i₀ ∧ e.2 = j₀: e = (i₀, j₀), contradicts hne.
      apply hne
      exact Prod.ext hi1 hj2
  · rcases hj with hj1 | hj2
    · -- e.2 = i₀ ∧ e.1 = j₀: e = (j₀, i₀), contradicts h_no_rev.
      apply h_no_rev
      have : e = (j₀, i₀) := Prod.ext hj1 hi2
      rw [← this]; exact heS
    · -- e.2 = i₀ ∧ e.2 = j₀: contradiction with hij.
      exact hij (hi2.symm.trans hj2)

/-- **BLR product factorization**, the factorization behind the unconditional HW Lemma 3.1.

For a non-empty `S ⊆ Fin k × Fin k` with no self-loops, antisymmetric at the
edge `(i₀, j₀) ∈ S`, the multi-variable BLR product factors as

  `∏_{e ∈ S} t_e(update update y i₀ u j₀ v) = f(u·v) · blrG y u · blrH y v · blrK y`

separating the integrand into the `f(u·v)` factor (from the special edge) and
three `±1`-valued factors `blrG y u` (depending on `u`), `blrH y v` (depending
on `v`), and `blrK y` (depending only on `y`).
-/
private lemma blr_prod_factorize {k : ℕ} {α : Type*}
    (S : Finset (Fin k × Fin k)) (f : Boolean.Cube.Ω α → ℝ)
    {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (hmem : (i₀, j₀) ∈ S)
    (h_no_rev : (j₀, i₀) ∉ S)
    (hS_no_self_loop : ∀ e ∈ S, e.1 ≠ e.2)
    (y : Fin k → Boolean.Cube.Ω α) (u v : Boolean.Cube.Ω α) :
    (∏ e ∈ S,
      f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
          ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
      f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
      f ((Function.update (Function.update y i₀ u) j₀ v) e.2)) =
    f (BoolCube.mul u v) * blrG S f i₀ j₀ y u * blrH S f i₀ j₀ y v *
      blrK S f i₀ j₀ y := by
  classical
  -- Step 1: Factor out the special edge (i₀, j₀) and simplify its factor.
  rw [← Finset.mul_prod_erase _ _ hmem, blr_special_eval f y hij u v]
  -- Step 2: unfold `blrG`, `blrH`, `blrK` and evaluate each at
  -- `x = update (update y i₀ u) j₀ v`.
  unfold blrG blrH blrK
  set s := S.erase (i₀, j₀) with hs_def
  have hG_eq :
      (∏ e ∈ s.filter (fun e => e.1 = i₀ ∨ e.2 = i₀),
        f (BoolCube.mul ((Function.update y i₀ u) e.1) ((Function.update y i₀ u) e.2)) *
        f ((Function.update y i₀ u) e.1) * f ((Function.update y i₀ u) e.2)) =
      ∏ e ∈ s.filter (fun e => e.1 = i₀ ∨ e.2 = i₀),
        f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
            ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.2) := by
    apply Finset.prod_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    have hej : ¬(e.1 = j₀ ∨ e.2 = j₀) :=
      touchesI_not_touchesJ S hij h_no_rev hS_no_self_loop e he.1 he.2
    exact (blr_factor_eval_drop_j f y i₀ j₀ u v e hej).symm
  have hH_eq :
      (∏ e ∈ s.filter
          (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀) ∧ (e.1 = j₀ ∨ e.2 = j₀)),
        f (BoolCube.mul ((Function.update y j₀ v) e.1) ((Function.update y j₀ v) e.2)) *
        f ((Function.update y j₀ v) e.1) * f ((Function.update y j₀ v) e.2)) =
      ∏ e ∈ s.filter
          (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀) ∧ (e.1 = j₀ ∨ e.2 = j₀)),
        f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
            ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.2) := by
    apply Finset.prod_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    exact (blr_factor_eval_drop_i f y i₀ j₀ hij u v e he.2.1).symm
  have hK_eq :
      (∏ e ∈ s.filter
          (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀) ∧ ¬(e.1 = j₀ ∨ e.2 = j₀)),
        f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) =
      ∏ e ∈ s.filter
          (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀) ∧ ¬(e.1 = j₀ ∨ e.2 = j₀)),
        f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
            ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.2) := by
    apply Finset.prod_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    exact (blr_factor_eval_drop_both f y i₀ j₀ u v e he.2.1 he.2.2).symm
  rw [hG_eq, hH_eq, hK_eq]
  -- Step 3: Combine using the 3-way partition of s.
  have h_partition :
      (∏ e ∈ s,
        f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
            ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.2)) =
      (∏ e ∈ s.filter (fun e => e.1 = i₀ ∨ e.2 = i₀),
        f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
            ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
      (∏ e ∈ s.filter
          (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀) ∧ (e.1 = j₀ ∨ e.2 = j₀)),
        f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
            ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
      (∏ e ∈ s.filter
          (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀) ∧ ¬(e.1 = j₀ ∨ e.2 = j₀)),
        f (BoolCube.mul ((Function.update (Function.update y i₀ u) j₀ v) e.1)
            ((Function.update (Function.update y i₀ u) j₀ v) e.2)) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.1) *
        f ((Function.update (Function.update y i₀ u) j₀ v) e.2)) := by
    -- ∏ s = (∏ filter pI) * (∏ filter ¬pI)
    rw [← Finset.prod_filter_mul_prod_filter_not s
      (fun e => e.1 = i₀ ∨ e.2 = i₀)]
    -- ∏ filter ¬pI = (∏ (filter ¬pI).filter pJ) * (∏ (filter ¬pI).filter ¬pJ)
    rw [← Finset.prod_filter_mul_prod_filter_not
      (s.filter (fun e => ¬(e.1 = i₀ ∨ e.2 = i₀)))
      (fun e => e.1 = j₀ ∨ e.2 = j₀)]
    rw [Finset.filter_filter, Finset.filter_filter]
    ring
  rw [h_partition]
  ring

/--
**Unconditional multi-variable HW Lemma 3.1.**

For a `±1`-valued `f : Boolean.Cube.Ω α → ℝ` with `|f̂(A)| ≤ d` for all `A`, and any
non-empty `S ⊆ Fin k × Fin k` containing an edge `(i₀, j₀)` with `i₀ ≠ j₀`
and `(j₀, i₀) ∉ S` (e.g., taken from an antisymmetric, self-loop-free edge
set), the multi-variable BLR expectation is bounded by `d`:

  `|kCubeAvg [∏_{e ∈ S} f(x_{e.1} x_{e.2}) f(x_{e.1}) f(x_{e.2})]| ≤ d`.

Proof: combine `abs_kCubeAvg_le_of_factor` with `blr_prod_factorize` (BLR
factorization) and the `±1`-valuedness lemmas for `blrG`, `blrH`, `blrK`.
-/
theorem abs_kCubeAvg_blr_prod_le_of_pm_one {k : ℕ}
    {S : Finset (Fin k × Fin k)} {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    (hmem : (i₀, j₀) ∈ S) (h_no_rev : (j₀, i₀) ∉ S)
    (hS_no_self_loop : ∀ e ∈ S, e.1 ≠ e.2)
    {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ A : Finset α, |Boolean.Cube.fhat f A| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) :
    |kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α =>
      ∏ e ∈ S, f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2))| ≤ d := by
  apply abs_kCubeAvg_le_of_factor (hij := hij) (f := f)
    (g := fun y u => blrG S f i₀ j₀ y u)
    (h := fun y v => blrH S f i₀ j₀ y v)
    (K := fun y => blrK S f i₀ j₀ y) (hf := hf)
  · intro y u; exact blrG_sq_eq_one S f i₀ j₀ hfpm y u
  · intro y v; exact blrH_sq_eq_one S f i₀ j₀ hfpm y v
  · intro y; exact blrK_sq_eq_one S f i₀ j₀ hfpm y
  · intro y u v
    exact blr_prod_factorize S f hij hmem h_no_rev hS_no_self_loop y u v

/--
**Unconditional HW Theorem 3.2** [Samorodnitsky–Trevisan 2000].

For any graph `(Fin k, E)` with no self-loops and no edge in both orientations, and any
`±1`-valued `f : Boolean.Cube.Ω α → ℝ` with Fourier distance `≤ d`, the BLR graph-test
acceptance is bounded by

  `e(G, f) ≤ 2^{-|E|} + d`.

Proof: discharge the `hsubset_bound` hypothesis in
`graphTestAcceptance_le_of_subset_bound` using the unconditional Lemma 3.1
(`abs_kCubeAvg_blr_prod_le_of_pm_one`).  For each non-empty `S ⊆ E`, pick any
edge `(i₀, j₀) ∈ S`; under the no-self-loop and antisymmetry hypotheses on `E`,
this edge satisfies `i₀ ≠ j₀` and `(j₀, i₀) ∉ S`, which lets Lemma 3.1 give the
required `|kCubeAvg [∏_{e ∈ S} t_e]| ≤ d` bound.
-/
theorem graphTestAcceptance_le {k : ℕ}
    (E : Finset (Fin k × Fin k))
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : Boolean.Cube.Ω α → ℝ) {d : ℝ}
    (hf : ∀ A : Finset α, |Boolean.Cube.fhat f A| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) :
    graphTestAcceptance E f ≤ (1 : ℝ) / 2 ^ E.card + d := by
  have hd_nonneg : 0 ≤ d := (abs_nonneg _).trans (hf ∅)
  apply graphTestAcceptance_le_of_subset_bound E f hd_nonneg
  intro S hS hS_nonempty
  have hS_subset : S ⊆ E := Finset.mem_powerset.mp hS
  obtain ⟨e₀, he₀⟩ := hS_nonempty
  have he₀_in_E : e₀ ∈ E := hS_subset he₀
  have hij : e₀.1 ≠ e₀.2 := hE_no_self_loop e₀ he₀_in_E
  have h_no_rev_E : (e₀.2, e₀.1) ∉ E := hE_antisymm e₀ he₀_in_E
  have h_no_rev_S : (e₀.2, e₀.1) ∉ S := fun h => h_no_rev_E (hS_subset h)
  have hS_no_self_loop : ∀ e ∈ S, e.1 ≠ e.2 :=
    fun e he => hE_no_self_loop e (hS_subset he)
  have hmem : (e₀.1, e₀.2) ∈ S := by
    have : (e₀.1, e₀.2) = e₀ := Prod.mk.eta
    rw [this]; exact he₀
  exact abs_kCubeAvg_blr_prod_le_of_pm_one hij hmem h_no_rev_S hS_no_self_loop f hf hfpm

/-! ## HW Lemma 3.4 (induced matching m-variable bound)

For a `±1`-valued `f` with `d(f) ≤ d`, and any `S ⊆ Fin k × Fin k` containing
an induced matching of size `m`, the multi-variable BLR expectation is bounded
by `d^m`.  This sharpens the single-edge Lemma 3.1 bound `d` when `m ≥ 2`.

The proof iterates the Lemma 3.1 factorization at each of the `m` matching
edges.  Each iteration peels off one 3-function factor (bounded by `d`)
from the integrand, leaving a smaller-matching problem to recurse on.  To make the induction
work, the statement is strengthened: rather than `|kCubeAvg [∏ S]|`, we
bound `|kCubeAvg [∏ S · P]|` for an auxiliary multiplier `P` independent of
`y` at the matching positions.

The induction is on `M.card`; at each step the
auxiliary multiplier `P` accumulates the previously peeled 3-function
factors, with bound growing from `c` to `c · d`.
-/

/-- A non-degenerate (vertex-disjoint, induced) matching of size `m` in a graph
`S` on `Fin k`.  Encoded via three conditions on a Finset of edges:
- `subset`: `M ⊆ S`.
- `vertex_disjoint`: any two distinct matching edges share no vertices.
- `induced`: any edge `e ∈ S \ M` has at least one endpoint *outside* the
  combined vertex set `V_M := ⋃_{e' ∈ M} {e'.1, e'.2}`.  This is the strong
  HW-paper sense of "induced": no edge in `S` between two `V_M` vertices
  except for the `m` matching edges themselves. -/
structure InducedMatching {k : ℕ} (S : Finset (Fin k × Fin k))
    (M : Finset (Fin k × Fin k)) : Prop where
  subset : M ⊆ S
  vertex_disjoint : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2
  induced : ∀ e ∈ S, e ∉ M →
    ¬ ((∃ e' ∈ M, e.1 = e'.1 ∨ e.1 = e'.2) ∧
       (∃ e' ∈ M, e.2 = e'.1 ∨ e.2 = e'.2))

/-- The "rest" graph after removing edges touching a chosen matching edge `(p, q)`.
This is the natural smaller graph for the inductive step. -/
private noncomputable def induced_matching_step_graph {k : ℕ}
    (S : Finset (Fin k × Fin k)) (p q : Fin k) : Finset (Fin k × Fin k) :=
  (S.erase (p, q)).filter (fun e =>
    ¬(e.1 = p ∨ e.2 = p) ∧ ¬(e.1 = q ∨ e.2 = q))

/-- When the matching `M = insert (p, q) M'` is induced in `S`, the smaller
matching `M'` is induced in the "step graph" (edges in `S` not touching `p` or
`q`, excluding `(p, q)` itself). -/
private lemma InducedMatching.step {k : ℕ}
    {S : Finset (Fin k × Fin k)} {M' : Finset (Fin k × Fin k)}
    {p q : Fin k}
    (h_pq_not_in_M' : (p, q) ∉ M')
    (h_mat : InducedMatching S (insert (p, q) M')) :
    InducedMatching (induced_matching_step_graph S p q) M' := by
  classical
  constructor
  · -- M' ⊆ step_graph S p q
    intro e he_in_M'
    have he_in_M : e ∈ insert (p, q) M' := Finset.mem_insert.mpr (Or.inr he_in_M')
    have he_in_S : e ∈ S := h_mat.subset he_in_M
    have he_ne_pq : e ≠ (p, q) := fun h_eq => h_pq_not_in_M' (h_eq ▸ he_in_M')
    have h_vd := h_mat.vertex_disjoint e he_in_M (p, q) (Finset.mem_insert_self _ _) he_ne_pq
    unfold induced_matching_step_graph
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨he_ne_pq, he_in_S⟩, ?_, ?_⟩
    · intro h
      rcases h with h1 | h2
      · exact h_vd.1 h1                  -- e.1 = p contradicts h_vd.1 : e.1 ≠ p
      · exact h_vd.2.2.1 h2              -- e.2 = p contradicts h_vd.2.2.1 : e.2 ≠ p
    · intro h
      rcases h with h1 | h2
      · exact h_vd.2.1 h1                -- e.1 = q contradicts h_vd.2.1 : e.1 ≠ q
      · exact h_vd.2.2.2 h2              -- e.2 = q contradicts h_vd.2.2.2 : e.2 ≠ q
  · -- vertex disjoint of M' is inherited from M = insert (p, q) M'.
    intro e he_in_M' e' he'_in_M' h_ne
    apply h_mat.vertex_disjoint e (Finset.mem_insert.mpr (Or.inr he_in_M'))
      e' (Finset.mem_insert.mpr (Or.inr he'_in_M')) h_ne
  · -- M' induced in step_graph.
    intro e he_in_step he_not_in_M' h_both
    -- e ∈ step_graph S p q means e ∈ S.erase (p, q) and e doesn't touch p, q.
    rw [induced_matching_step_graph, Finset.mem_filter, Finset.mem_erase] at he_in_step
    obtain ⟨⟨he_ne_pq, he_in_S⟩, _he_no_p, _he_no_q⟩ := he_in_step
    -- e ∉ M = insert (p, q) M': since e ≠ (p, q) and e ∉ M'.
    have he_not_in_M : e ∉ insert (p, q) M' := by
      intro h_in
      rw [Finset.mem_insert] at h_in
      rcases h_in with h_eq | h_in_M'
      · exact he_ne_pq h_eq
      · exact he_not_in_M' h_in_M'
    -- Lift to M = insert (p, q) M' and apply induced of M in S.
    obtain ⟨⟨e1', he1'_in_M', he1'_eq⟩, ⟨e2', he2'_in_M', he2'_eq⟩⟩ := h_both
    apply h_mat.induced e he_in_S he_not_in_M
    refine ⟨⟨e1', Finset.mem_insert.mpr (Or.inr he1'_in_M'), he1'_eq⟩,
           ⟨e2', Finset.mem_insert.mpr (Or.inr he2'_in_M'), he2'_eq⟩⟩

/-- For `±1`-valued `f`, the BLR integrand `∏_{e ∈ S} f(y_{e.1} y_{e.2}) f(y_{e.1}) f(y_{e.2})`
has absolute value at most `1`. -/
private lemma abs_blr_integrand_le_one {k : ℕ} {α : Type*}
    (S : Finset (Fin k × Fin k)) (f : Boolean.Cube.Ω α → ℝ)
    (hfpm : ∀ x, f x * f x = 1) (y : Fin k → Boolean.Cube.Ω α) :
    |∏ e ∈ S, f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)| ≤ 1 := by
  classical
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun e _ => abs_nonneg _)
    (fun e _ => ?_)).trans (le_of_eq Finset.prod_const_one)
  -- |f(uv) f(u) f(v)| ≤ 1 since the product squared is 1.
  have hsq := blr_factor_pm_one f hfpm (y e.1) (y e.2)
  nlinarith [hsq,
    sq_nonneg (f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)),
    abs_nonneg (f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)),
    sq_abs (f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2))]

/-- **The other endpoint lies outside the remaining matching.**

For an induced matching `M` in `S` with `(p, q) ∈ M`, any edge `e ∈ S.erase (p, q)`
that touches `p` or `q` has its endpoints disjoint from the vertex set of
`M.erase (p, q)`.

This is the combinatorial fact behind the factorization: when we factor at edge `(p, q)`, the
other endpoint of every edge touching `p` or `q` lies outside the remaining
matching's vertex set.  This ensures that the 3-function factor depends only on
`y` at non-matching positions.

Proof structure:
- If `e ∈ M`: vertex-disjointness contradicts touching `p` or `q` for `e ≠ (p, q)`.
- If `e ∉ M`: by the `induced` condition, `e` has at most one endpoint in `V_M`.
  Since one endpoint of `e` equals `p` (or `q`), which is in `V_M`,
  the other endpoint is outside `V_M`.  And any `l` in `V_{M.erase (p, q)}`
  is in `V_M`, hence `l` differs from that other endpoint.
-/
private lemma touchesPQ_endpoints_disjoint_from_M_erased_vertices {k : ℕ}
    {S : Finset (Fin k × Fin k)} {M : Finset (Fin k × Fin k)}
    {p q : Fin k}
    (h_mat : InducedMatching S M) (h_pq_in_M : (p, q) ∈ M)
    {e : Fin k × Fin k} (he_in_erase : e ∈ S.erase (p, q))
    (he_touch_pq : e.1 = p ∨ e.2 = p ∨ e.1 = q ∨ e.2 = q)
    {l : Fin k}
    (hl_in_M_erased : ∃ e' ∈ M.erase (p, q), l = e'.1 ∨ l = e'.2) :
    l ≠ e.1 ∧ l ≠ e.2 := by
  classical
  rw [Finset.mem_erase] at he_in_erase
  obtain ⟨he_ne_pq, he_in_S⟩ := he_in_erase
  obtain ⟨e'', he''_in_erase_M, hl_eq⟩ := hl_in_M_erased
  rw [Finset.mem_erase] at he''_in_erase_M
  obtain ⟨he''_ne_pq, he''_in_M⟩ := he''_in_erase_M
  -- l ≠ p and l ≠ q (vertex disjoint of e'' and (p, q)).
  have h_vd_l := h_mat.vertex_disjoint e'' he''_in_M (p, q) h_pq_in_M he''_ne_pq
  have hl_ne_p : l ≠ p := by
    rcases hl_eq with hL | hL
    · intro h; exact h_vd_l.1 (hL.symm.trans h)
    · intro h; exact h_vd_l.2.2.1 (hL.symm.trans h)
  have hl_ne_q : l ≠ q := by
    rcases hl_eq with hL | hL
    · intro h; exact h_vd_l.2.1 (hL.symm.trans h)
    · intro h; exact h_vd_l.2.2.2 (hL.symm.trans h)
  -- l ∈ V_M (lifting e'' to M).
  have hl_in_VM : ∃ e' ∈ M, l = e'.1 ∨ l = e'.2 := ⟨e'', he''_in_M, hl_eq⟩
  by_cases he_in_M : e ∈ M
  · -- case `e ∈ M`: vertex-disjointness forbids touching `p` or `q`.
    have h_vd_e := h_mat.vertex_disjoint e he_in_M (p, q) h_pq_in_M he_ne_pq
    exfalso
    rcases he_touch_pq with h1 | h2 | h3 | h4
    · exact h_vd_e.1 h1
    · exact h_vd_e.2.2.1 h2
    · exact h_vd_e.2.1 h3
    · exact h_vd_e.2.2.2 h4
  · -- case `e ∉ M`: the induced-matching condition.
    have h_induced := h_mat.induced e he_in_S he_in_M
    -- p ∈ V_M and q ∈ V_M via (p, q).
    have hp_in_VM : ∃ e' ∈ M, p = e'.1 ∨ p = e'.2 := ⟨(p, q), h_pq_in_M, Or.inl rfl⟩
    have hq_in_VM : ∃ e' ∈ M, q = e'.1 ∨ q = e'.2 := ⟨(p, q), h_pq_in_M, Or.inr rfl⟩
    rcases he_touch_pq with h1 | h2 | h3 | h4
    · -- e.1 = p: e.1 ∈ V_M, so e.2 ∉ V_M.  l ≠ e.1 = p (since l ≠ p), l ≠ e.2 (l ∈ V_M).
      have he1_in_VM : ∃ e' ∈ M, e.1 = e'.1 ∨ e.1 = e'.2 := h1 ▸ hp_in_VM
      have he2_not_in_VM : ¬ ∃ e' ∈ M, e.2 = e'.1 ∨ e.2 = e'.2 :=
        fun h => h_induced ⟨he1_in_VM, h⟩
      exact ⟨h1.symm ▸ hl_ne_p, fun h => he2_not_in_VM (h ▸ hl_in_VM)⟩
    · -- e.2 = p.
      have he2_in_VM : ∃ e' ∈ M, e.2 = e'.1 ∨ e.2 = e'.2 := h2 ▸ hp_in_VM
      have he1_not_in_VM : ¬ ∃ e' ∈ M, e.1 = e'.1 ∨ e.1 = e'.2 :=
        fun h => h_induced ⟨h, he2_in_VM⟩
      exact ⟨fun h => he1_not_in_VM (h ▸ hl_in_VM), h2.symm ▸ hl_ne_p⟩
    · -- e.1 = q.
      have he1_in_VM : ∃ e' ∈ M, e.1 = e'.1 ∨ e.1 = e'.2 := h3 ▸ hq_in_VM
      have he2_not_in_VM : ¬ ∃ e' ∈ M, e.2 = e'.1 ∨ e.2 = e'.2 :=
        fun h => h_induced ⟨he1_in_VM, h⟩
      exact ⟨h3.symm ▸ hl_ne_q, fun h => he2_not_in_VM (h ▸ hl_in_VM)⟩
    · -- e.2 = q.
      have he2_in_VM : ∃ e' ∈ M, e.2 = e'.1 ∨ e.2 = e'.2 := h4 ▸ hq_in_VM
      have he1_not_in_VM : ¬ ∃ e' ∈ M, e.1 = e'.1 ∨ e.1 = e'.2 :=
        fun h => h_induced ⟨h, he2_in_VM⟩
      exact ⟨fun h => he1_not_in_VM (h ▸ hl_in_VM), h4.symm ▸ hl_ne_q⟩

/-- **`blrG` is independent of `y` at the vertices of `M.erase (p, q)`.**

For an induced matching `M ∋ (p, q)` and any `l` in a different matching edge
(`l ∈ V_{M.erase (p, q)}`), the function `blrG S f p q (update y l u) u'`
equals `blrG S f p q y u'`.  Updating `y` at `l` doesn't affect `blrG` because
the BLR factors in `blrG` only access `y` at positions different from `l`
(by `touchesPQ_endpoints_disjoint_from_M_erased_vertices`). -/
private lemma blrG_independent_of_y_at_M_erased {k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    {S : Finset (Fin k × Fin k)} {M : Finset (Fin k × Fin k)}
    {p q : Fin k}
    (h_mat : InducedMatching S M) (h_pq_in_M : (p, q) ∈ M)
    (f : Boolean.Cube.Ω α → ℝ)
    {l : Fin k} (hl_in_M_erased : ∃ e' ∈ M.erase (p, q), l = e'.1 ∨ l = e'.2)
    (y : Fin k → Boolean.Cube.Ω α) (u u' : Boolean.Cube.Ω α) :
    blrG S f p q (Function.update y l u) u' = blrG S f p q y u' := by
  classical
  unfold blrG
  congr 1
  apply Finset.prod_congr rfl
  intro e he_in_filter
  rw [Finset.mem_filter] at he_in_filter
  obtain ⟨he_in_erase, he_touchI⟩ := he_in_filter
  -- e touches p; apply `touchesPQ_endpoints_disjoint_from_M_erased_vertices`.
  have he_touch_pq : e.1 = p ∨ e.2 = p ∨ e.1 = q ∨ e.2 = q := by
    rcases he_touchI with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨hl_ne_e1, hl_ne_e2⟩ :=
    touchesPQ_endpoints_disjoint_from_M_erased_vertices
      h_mat h_pq_in_M he_in_erase he_touch_pq hl_in_M_erased
  -- For x ∈ {e.1, e.2}: (update (update y l u) p u') x = (update y p u') x,
  -- since x ≠ l.
  have h_update_eq : ∀ x : Fin k, l ≠ x →
      (Function.update (Function.update y l u) p u') x =
        (Function.update y p u') x := by
    intro x hx_ne_l
    by_cases hxp : x = p
    · subst hxp
      simp [Function.update_self]
    · rw [Function.update_of_ne hxp, Function.update_of_ne hxp,
          Function.update_of_ne (Ne.symm hx_ne_l)]
  rw [h_update_eq e.1 hl_ne_e1, h_update_eq e.2 hl_ne_e2]

/-- **`blrH` is independent of `y` at the vertices of `M.erase (p, q)`.**

Same as `blrG_independent_of_y_at_M_erased` but for `blrH` (the `q`-side
factor). -/
private lemma blrH_independent_of_y_at_M_erased {k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    {S : Finset (Fin k × Fin k)} {M : Finset (Fin k × Fin k)}
    {p q : Fin k}
    (h_mat : InducedMatching S M) (h_pq_in_M : (p, q) ∈ M)
    (f : Boolean.Cube.Ω α → ℝ)
    {l : Fin k} (hl_in_M_erased : ∃ e' ∈ M.erase (p, q), l = e'.1 ∨ l = e'.2)
    (y : Fin k → Boolean.Cube.Ω α) (u v' : Boolean.Cube.Ω α) :
    blrH S f p q (Function.update y l u) v' = blrH S f p q y v' := by
  classical
  unfold blrH
  congr 1
  apply Finset.prod_congr rfl
  intro e he_in_filter
  rw [Finset.mem_filter] at he_in_filter
  obtain ⟨he_in_erase, he_not_touchI, he_touchJ⟩ := he_in_filter
  -- e touches q (from filter touchesJ); apply
  -- `touchesPQ_endpoints_disjoint_from_M_erased_vertices`.
  have he_touch_pq : e.1 = p ∨ e.2 = p ∨ e.1 = q ∨ e.2 = q := by
    rcases he_touchJ with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  obtain ⟨hl_ne_e1, hl_ne_e2⟩ :=
    touchesPQ_endpoints_disjoint_from_M_erased_vertices
      h_mat h_pq_in_M he_in_erase he_touch_pq hl_in_M_erased
  -- For x ∈ {e.1, e.2}: (update (update y l u) q v') x = (update y q v') x,
  -- since x ≠ l.
  have h_update_eq : ∀ x : Fin k, l ≠ x →
      (Function.update (Function.update y l u) q v') x =
        (Function.update y q v') x := by
    intro x hx_ne_l
    by_cases hxq : x = q
    · subst hxq
      simp [Function.update_self]
    · rw [Function.update_of_ne hxq, Function.update_of_ne hxq,
          Function.update_of_ne (Ne.symm hx_ne_l)]
  rw [h_update_eq e.1 hl_ne_e1, h_update_eq e.2 hl_ne_e2]

/-- **The "3-function average" `ThreeF` extracted from the BLR factorization
at edge `(p, q) ∈ M`.**  For a fixed `y`, this is the (u, v) average of
`f(u·v) · blrG(u; y) · blrH(v; y)` — exactly what the Lemma 3.1 factorization
produces after averaging out the matching variables.  -/
private noncomputable def blrThreeF {k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (S : Finset (Fin k × Fin k)) (f : Boolean.Cube.Ω α → ℝ) (p q : Fin k)
    (y : Fin k → Boolean.Cube.Ω α) : ℝ :=
  Boolean.Cube.avg (ι := α) (fun u : Boolean.Cube.Ω α =>
    Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
      f (BoolCube.mul u v) * blrG S f p q y u * blrH S f p q y v))

/-- **`|ThreeF y| ≤ d` via the 3-function Fourier bound.**

For a `±1`-valued `f` with `d(f) ≤ d`, `blrG y u` and `blrH y v` are ±1-valued
in u, v respectively, so the standard 3-function bound gives
`|ThreeF y| ≤ d`. -/
private lemma blrThreeF_abs_le {k : ℕ}
    {S : Finset (Fin k × Fin k)} {p q : Fin k}
    {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ A : Finset α, |Boolean.Cube.fhat f A| ≤ d)
    (hfpm : ∀ x, f x * f x = 1)
    (y : Fin k → Boolean.Cube.Ω α) :
    |blrThreeF S f p q y| ≤ d := by
  unfold blrThreeF
  exact abs_cube_avg_three_le_of_pm_one (d := d) f
    (blrG S f p q y) (blrH S f p q y) hf
    (fun u => blrG_sq_eq_one S f p q hfpm y u)
    (fun v => blrH_sq_eq_one S f p q hfpm y v)

/-- **`ThreeF` is invariant under updates at `V_{M.erase (p, q)}`-vertices.**

For an induced matching `M ∋ (p, q)`, updating `y` at any vertex `l` of
`M.erase (p, q)` leaves `ThreeF` unchanged, because both `blrG` and `blrH`
are invariant under such updates (`blrG_independent_of_y_at_M_erased`,
`blrH_independent_of_y_at_M_erased`).  This is the property that lets
us treat `ThreeF` as an "auxiliary multiplier" that can be absorbed into the
auxiliary `P` for the induction in Lemma 3.4. -/
private lemma blrThreeF_independent_of_y_at_M_erased {k : ℕ}
    {S : Finset (Fin k × Fin k)} {M : Finset (Fin k × Fin k)}
    {p q : Fin k}
    (h_mat : InducedMatching S M) (h_pq_in_M : (p, q) ∈ M)
    (f : Boolean.Cube.Ω α → ℝ)
    {l : Fin k} (hl_in_M_erased : ∃ e' ∈ M.erase (p, q), l = e'.1 ∨ l = e'.2)
    (y : Fin k → Boolean.Cube.Ω α) (u : Boolean.Cube.Ω α) :
    blrThreeF S f p q (Function.update y l u) =
      blrThreeF S f p q y := by
  unfold blrThreeF
  congr 1; funext u'
  congr 1; funext v'
  rw [blrG_independent_of_y_at_M_erased h_mat h_pq_in_M f hl_in_M_erased y u u',
      blrH_independent_of_y_at_M_erased h_mat h_pq_in_M f hl_in_M_erased y u v']

/-- The inner `(u, v)`-average of the integrand times `P y` factors as
`blrK · P · ThreeF`; used in `kCubeAvg_blr_factor_reduce`. -/
private lemma inner_avg_factor_eq {k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (S : Finset (Fin k × Fin k))
    {p q : Fin k} (hpq : p ≠ q)
    (h_pq_in : (p, q) ∈ S)
    (h_no_rev : (q, p) ∉ S)
    (hS_no_self_loop : ∀ e ∈ S, e.1 ≠ e.2)
    (f : Boolean.Cube.Ω α → ℝ)
    (P : (Fin k → Boolean.Cube.Ω α) → ℝ) (y : Fin k → Boolean.Cube.Ω α) :
    Boolean.Cube.avg (ι := α) (fun u : Boolean.Cube.Ω α =>
      Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
        (∏ e ∈ S,
          f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
              ((Function.update (Function.update y p u) q v) e.2)) *
          f ((Function.update (Function.update y p u) q v) e.1) *
          f ((Function.update (Function.update y p u) q v) e.2)) * P y)) =
    (∏ e ∈ induced_matching_step_graph S p q,
      f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) * P y *
      blrThreeF S f p q y := by
  classical
  -- Factor the product via `blr_prod_factorize`.
  have hfact : ∀ u v,
      (∏ e ∈ S,
        f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
            ((Function.update (Function.update y p u) q v) e.2)) *
        f ((Function.update (Function.update y p u) q v) e.1) *
        f ((Function.update (Function.update y p u) q v) e.2)) =
      f (BoolCube.mul u v) * blrG S f p q y u * blrH S f p q y v *
        blrK S f p q y :=
    fun u v => blr_prod_factorize S f hpq h_pq_in h_no_rev hS_no_self_loop y u v
  -- The integrand at (u, v) equals `(blrK · P) · (f(uv) · blrG · blrH)` after factoring.
  have h_rewrite : ∀ u v,
      ((∏ e ∈ S,
        f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
            ((Function.update (Function.update y p u) q v) e.2)) *
        f ((Function.update (Function.update y p u) q v) e.1) *
        f ((Function.update (Function.update y p u) q v) e.2)) * P y) =
      (blrK S f p q y * P y) *
        (f (BoolCube.mul u v) * blrG S f p q y u * blrH S f p q y v) := by
    intros u v; rw [hfact u v]; ring
  have h_pull_v : ∀ u,
      Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
        (∏ e ∈ S,
          f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
              ((Function.update (Function.update y p u) q v) e.2)) *
          f ((Function.update (Function.update y p u) q v) e.1) *
          f ((Function.update (Function.update y p u) q v) e.2)) * P y) =
      (blrK S f p q y * P y) *
        Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
          f (BoolCube.mul u v) * blrG S f p q y u * blrH S f p q y v) := by
    intro u
    rw [show (fun v : Boolean.Cube.Ω α =>
          (∏ e ∈ S,
            f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
                ((Function.update (Function.update y p u) q v) e.2)) *
            f ((Function.update (Function.update y p u) q v) e.1) *
            f ((Function.update (Function.update y p u) q v) e.2)) * P y) =
        (fun v : Boolean.Cube.Ω α =>
          (blrK S f p q y * P y) *
            (f (BoolCube.mul u v) * blrG S f p q y u * blrH S f p q y v)) from by
      funext v; exact h_rewrite u v]
    exact Fourier.cube_avg_const_mul (blrK S f p q y * P y) _
  rw [show (fun u : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
          (∏ e ∈ S,
            f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
                ((Function.update (Function.update y p u) q v) e.2)) *
            f ((Function.update (Function.update y p u) q v) e.1) *
            f ((Function.update (Function.update y p u) q v) e.2)) * P y)) =
      (fun u : Boolean.Cube.Ω α =>
        (blrK S f p q y * P y) *
          Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
            f (BoolCube.mul u v) * blrG S f p q y u * blrH S f p q y v)) from by
    funext u; exact h_pull_v u]
  rw [Fourier.cube_avg_const_mul (blrK S f p q y * P y) _]
  -- Identify blrK with the integrand of step_graph.
  have h_blrK_eq : blrK S f p q y =
      ∏ e ∈ induced_matching_step_graph S p q,
        f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2) := by
    unfold blrK induced_matching_step_graph
    rfl
  rw [h_blrK_eq]
  unfold blrThreeF
  ring

/-- **Factor-then-recurse reduction for the Lemma 3.4 induction.**

For an auxiliary multiplier `P`
independent of `y` at the matching vertices `p, q`, the kCubeAvg of
`(∏ S t_e) · P` equals the kCubeAvg of
`(∏ S_smaller t_e) · P · ThreeF`, where `S_smaller = step_graph S p q`.
Proof: 2-variable Fubini at `(p, q)` + `P`-independence at `p, q` + commute
`kCubeAvg` outside the `(u, v)` average + apply `inner_avg_factor_eq`. -/
private lemma kCubeAvg_blr_factor_reduce {k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (S : Finset (Fin k × Fin k))
    {p q : Fin k} (hpq : p ≠ q)
    (h_pq_in : (p, q) ∈ S)
    (h_no_rev : (q, p) ∉ S)
    (hS_no_self_loop : ∀ e ∈ S, e.1 ≠ e.2)
    (f : Boolean.Cube.Ω α → ℝ)
    (P : (Fin k → Boolean.Cube.Ω α) → ℝ)
    (hP_indep_p : ∀ y u, P (Function.update y p u) = P y)
    (hP_indep_q : ∀ y v, P (Function.update y q v) = P y) :
    kCubeAvg (fun y =>
      (∏ e ∈ S, f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) * P y) =
    kCubeAvg (fun y =>
      (∏ e ∈ induced_matching_step_graph S p q,
        f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) *
        P y * blrThreeF S f p q y) := by
  classical
  -- 2-variable Fubini at (p, q).
  rw [← kCubeAvg_split_at_two_indices hpq
    (fun y => (∏ e ∈ S, f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) * P y)]
  -- Replace P (update update y p u q v) with P y using independence.
  have h_P_drop : ∀ y u v,
      P (Function.update (Function.update y p u) q v) = P y := by
    intros y u v
    rw [hP_indep_q (Function.update y p u) v, hP_indep_p y u]
  rw [show (fun u : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
          kCubeAvg (fun y =>
            (∏ e ∈ S,
              f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
                  ((Function.update (Function.update y p u) q v) e.2)) *
              f ((Function.update (Function.update y p u) q v) e.1) *
              f ((Function.update (Function.update y p u) q v) e.2)) *
              P (Function.update (Function.update y p u) q v)))) =
      (fun u : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
          kCubeAvg (fun y =>
            (∏ e ∈ S,
              f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
                  ((Function.update (Function.update y p u) q v) e.2)) *
              f ((Function.update (Function.update y p u) q v) e.1) *
              f ((Function.update (Function.update y p u) q v) e.2)) * P y))) from by
    funext u; apply congrArg; funext v; apply congrArg; funext y
    rw [h_P_drop]]
  -- Commute kCubeAvg outside Boolean.Cube.avg twice.
  rw [show (fun u : Boolean.Cube.Ω α =>
        Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
          kCubeAvg (fun y =>
            (∏ e ∈ S,
              f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
                  ((Function.update (Function.update y p u) q v) e.2)) *
              f ((Function.update (Function.update y p u) q v) e.1) *
              f ((Function.update (Function.update y p u) q v) e.2)) * P y))) =
      (fun u : Boolean.Cube.Ω α =>
        kCubeAvg (fun y =>
          Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
            (∏ e ∈ S,
              f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
                  ((Function.update (Function.update y p u) q v) e.2)) *
              f ((Function.update (Function.update y p u) q v) e.1) *
              f ((Function.update (Function.update y p u) q v) e.2)) * P y))) from by
    funext u
    exact cube_avg_kCubeAvg_comm (fun v y =>
      (∏ e ∈ S,
        f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
            ((Function.update (Function.update y p u) q v) e.2)) *
        f ((Function.update (Function.update y p u) q v) e.1) *
        f ((Function.update (Function.update y p u) q v) e.2)) * P y)]
  rw [cube_avg_kCubeAvg_comm (fun u y =>
    Boolean.Cube.avg (ι := α) (fun v : Boolean.Cube.Ω α =>
      (∏ e ∈ S,
        f (BoolCube.mul ((Function.update (Function.update y p u) q v) e.1)
            ((Function.update (Function.update y p u) q v) e.2)) *
        f ((Function.update (Function.update y p u) q v) e.1) *
        f ((Function.update (Function.update y p u) q v) e.2)) * P y))]
  -- Pointwise (over y), the inner avg factorizes.
  apply congrArg
  funext y
  exact inner_avg_factor_eq S hpq h_pq_in h_no_rev hS_no_self_loop f P y

/-- **Strong Lemma 3.4 with auxiliary multiplier.**

For ±1-valued `f` with `d(f) ≤ d`, any `S` (no self-loops, antisymmetric) with
an induced matching `M`, and any auxiliary `P` (`|P y| ≤ c`, independent of
`y` at `M`-vertices), the multi-variable BLR expectation satisfies
  `|kCubeAvg [(∏ S t_e) · P]| ≤ d^|M| · c`.

Proof by induction on `M.card`:
- Base `M = ∅`: `|F · P| ≤ 1 · c = c = d^0 · c`.
- Step: pick `(p, q) ∈ M`, apply `kCubeAvg_blr_factor_reduce` to
  rewrite as `kCubeAvg [(∏ S_smaller t_e) · P · ThreeF]`.  Set `P_new := P · ThreeF`
  (bound `c · d` by `blrThreeF_abs_le`, independent of `y` at `M.erase (p, q)`-vertices
  by `blrThreeF_independent_of_y_at_M_erased`), apply the induction hypothesis on the
  smaller matching.
-/
private theorem abs_kCubeAvg_blr_prod_with_matching_aux_le_helper
    {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ A : Finset α, |Boolean.Cube.fhat f A| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) (n : ℕ) :
    ∀ (S : Finset (Fin k × Fin k)),
      (∀ e ∈ S, e.1 ≠ e.2) →
      (∀ e ∈ S, (e.2, e.1) ∉ S) →
      ∀ (M : Finset (Fin k × Fin k)),
        InducedMatching S M → M.card = n →
        ∀ (P : (Fin k → Boolean.Cube.Ω α) → ℝ) (c : ℝ),
          0 ≤ c → (∀ y, |P y| ≤ c) →
          (∀ y u l, (∃ e ∈ M, l = e.1 ∨ l = e.2) →
            P (Function.update y l u) = P y) →
          |kCubeAvg (fun y =>
            (∏ e ∈ S, f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) *
              P y)| ≤ d ^ n * c := by
  induction n with
  | zero =>
    intros S _hS_nsl _hS_antisymm M _h_mat h_card P c _hc_nonneg hP_bound _hP_indep
    -- M = ∅: |F · P| ≤ 1 · c.
    have _hM_empty : M = ∅ := Finset.card_eq_zero.mp h_card
    rw [pow_zero, one_mul]
    refine abs_kCubeAvg_le_of_pointwise_bound _ (fun y => ?_)
    rw [abs_mul]
    calc
      |∏ e ∈ S, f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)| * |P y|
          ≤ 1 * c :=
            mul_le_mul (abs_blr_integrand_le_one S f hfpm y) (hP_bound y)
              (abs_nonneg _) zero_le_one
      _ = c := one_mul c
  | succ n' ih =>
    intros S hS_nsl hS_antisymm M h_mat h_card P c hc_nonneg hP_bound hP_indep
    -- Pick edge (p, q) ∈ M.
    have hM_pos : 0 < M.card := by rw [h_card]; exact Nat.succ_pos _
    obtain ⟨e_pq, h_e_pq_in_M⟩ := Finset.card_pos.mp hM_pos
    set p := e_pq.1 with hp_def
    set q := e_pq.2 with hq_def
    have h_pq_in_M : (p, q) ∈ M := by
      have h_eq : (p, q) = e_pq := Prod.mk.eta
      rw [h_eq]; exact h_e_pq_in_M
    have h_pq_in_S : (p, q) ∈ S := h_mat.subset h_pq_in_M
    have hpq : p ≠ q := hS_nsl _ h_pq_in_S
    have h_no_rev : (q, p) ∉ S := hS_antisymm _ h_pq_in_S
    -- `M' = M.erase (p, q)` and `S_smaller = step_graph S p q`.
    have hM_eq_insert : M = insert (p, q) (M.erase (p, q)) :=
      (Finset.insert_erase h_pq_in_M).symm
    have hM'_card : (M.erase (p, q)).card = n' := by
      rw [Finset.card_erase_of_mem h_pq_in_M, h_card]; omega
    have hS_smaller_no_self_loop :
        ∀ e ∈ induced_matching_step_graph S p q, e.1 ≠ e.2 := by
      intro e he
      simp only [induced_matching_step_graph, Finset.mem_filter, Finset.mem_erase] at he
      exact hS_nsl e he.1.2
    have hS_smaller_antisymm :
        ∀ e ∈ induced_matching_step_graph S p q,
        (e.2, e.1) ∉ induced_matching_step_graph S p q := by
      intro e he h_rev
      simp only [induced_matching_step_graph, Finset.mem_filter, Finset.mem_erase] at he h_rev
      exact hS_antisymm e he.1.2 h_rev.1.2
    have h_mat_smaller :
        InducedMatching (induced_matching_step_graph S p q) (M.erase (p, q)) := by
      have hM_step_input : InducedMatching S (insert (p, q) (M.erase (p, q))) := by
        rwa [← hM_eq_insert]
      exact InducedMatching.step (Finset.notMem_erase _ _) hM_step_input
    -- P indep at p and at q (since (p, q) ∈ M).
    have hP_indep_p : ∀ y u, P (Function.update y p u) = P y :=
      fun y u => hP_indep y u p ⟨(p, q), h_pq_in_M, Or.inl rfl⟩
    have hP_indep_q : ∀ y v, P (Function.update y q v) = P y :=
      fun y v => hP_indep y v q ⟨(p, q), h_pq_in_M, Or.inr rfl⟩
    -- Reduce to `S_smaller` with multiplier `P_new = P · blrThreeF S f p q`.
    rw [kCubeAvg_blr_factor_reduce S hpq h_pq_in_S h_no_rev hS_nsl f P hP_indep_p hP_indep_q]
    set P_new : (Fin k → Boolean.Cube.Ω α) → ℝ :=
      fun y => P y * blrThreeF S f p q y with hPnew_def
    -- Restructure the integrand to (∏ S_smaller t_e) * P_new y.
    have h_integrand_eq :
        (fun y : Fin k → Boolean.Cube.Ω α =>
          (∏ e ∈ induced_matching_step_graph S p q,
            f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) *
            P y * blrThreeF S f p q y) =
        (fun y : Fin k → Boolean.Cube.Ω α =>
          (∏ e ∈ induced_matching_step_graph S p q,
            f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) * P_new y) := by
      funext y
      show _ = _ * (P y * blrThreeF S f p q y)
      ring
    rw [h_integrand_eq]
    -- `P_new` is bounded by `c · d` and does not depend on the vertices of `M'`.
    have hd_nonneg : 0 ≤ d := (abs_nonneg _).trans (hf ∅)
    have hcd_nonneg : 0 ≤ c * d := mul_nonneg hc_nonneg hd_nonneg
    have hP_new_bound : ∀ y, |P_new y| ≤ c * d := by
      intro y
      show |P y * blrThreeF S f p q y| ≤ c * d
      rw [abs_mul]
      exact mul_le_mul (hP_bound y) (blrThreeF_abs_le f hf hfpm y)
        (abs_nonneg _) hc_nonneg
    have hP_new_indep : ∀ y u l,
        (∃ e ∈ M.erase (p, q), l = e.1 ∨ l = e.2) →
        P_new (Function.update y l u) = P_new y := by
      intro y u l hl_in_M'
      show P (Function.update y l u) * blrThreeF S f p q (Function.update y l u) =
           P y * blrThreeF S f p q y
      have h_P : P (Function.update y l u) = P y := by
        obtain ⟨e, he_in_erase, he_eq⟩ := hl_in_M'
        have he_in_M : e ∈ M := Finset.mem_of_mem_erase he_in_erase
        exact hP_indep y u l ⟨e, he_in_M, he_eq⟩
      have h_TF : blrThreeF S f p q (Function.update y l u) = blrThreeF S f p q y :=
        blrThreeF_independent_of_y_at_M_erased h_mat h_pq_in_M f hl_in_M' y u
      rw [h_P, h_TF]
    -- Induction hypothesis for `S_smaller` and `M'`.
    have ih_bound := ih (induced_matching_step_graph S p q) hS_smaller_no_self_loop
      hS_smaller_antisymm (M.erase (p, q)) h_mat_smaller hM'_card P_new (c * d)
      hcd_nonneg hP_new_bound hP_new_indep
    -- Combine: d^{n'} · (c · d) = d^{n'+1} · c.
    calc
      |kCubeAvg (fun y : Fin k → Boolean.Cube.Ω α =>
          (∏ e ∈ induced_matching_step_graph S p q,
            f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) * P_new y)|
          ≤ d ^ n' * (c * d) := ih_bound
      _ = d ^ (n' + 1) * c := by ring

/--
**Multi-variable HW Lemma 3.4.**

For a `±1`-valued `f` with `d(f) ≤ d` and any `S ⊆ Fin k × Fin k` (no
self-loops, antisymmetric) containing an induced matching `M`, the
multi-variable BLR expectation satisfies
  `|kCubeAvg [∏_{e ∈ S} f(x_{e.1} x_{e.2}) f(x_{e.1}) f(x_{e.2})]| ≤ d^|M|`.

Obtained from the strong version `abs_kCubeAvg_blr_prod_with_matching_aux_le_helper`
by setting the auxiliary `P := fun _ => 1, c := 1`.
-/
theorem abs_kCubeAvg_blr_prod_with_matching_le {k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    {S : Finset (Fin k × Fin k)}
    (hS_no_self_loop : ∀ e ∈ S, e.1 ≠ e.2)
    (hS_antisymm : ∀ e ∈ S, (e.2, e.1) ∉ S)
    (M : Finset (Fin k × Fin k))
    (h_mat : InducedMatching S M)
    {d : ℝ} (f : Boolean.Cube.Ω α → ℝ)
    (hf : ∀ A : Finset α, |Boolean.Cube.fhat f A| ≤ d)
    (hfpm : ∀ x, f x * f x = 1) :
    |kCubeAvg (fun y : Fin k → Boolean.Cube.Ω α =>
      ∏ e ∈ S, f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2))| ≤
      d ^ M.card := by
  -- Specialize the auxiliary-multiplier version with P := 1, c := 1.
  have h_strong := abs_kCubeAvg_blr_prod_with_matching_aux_le_helper f hf hfpm
    M.card S hS_no_self_loop hS_antisymm M h_mat rfl
    (fun _ : Fin k → Boolean.Cube.Ω α => (1 : ℝ)) 1 zero_le_one
    (fun _ => by rw [abs_one])
    (fun _ _ _ _ => rfl)
  rw [show (fun y : Fin k → Boolean.Cube.Ω α =>
        ∏ e ∈ S, f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) =
      (fun y : Fin k → Boolean.Cube.Ω α =>
        (∏ e ∈ S, f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) *
          (1 : ℝ)) from by funext y; ring]
  calc
    |kCubeAvg fun y : Fin k → Boolean.Cube.Ω α =>
        (∏ e ∈ S, f (BoolCube.mul (y e.1) (y e.2)) * f (y e.1) * f (y e.2)) *
          (1 : ℝ)|
        ≤ d ^ M.card * 1 := h_strong
    _ = d ^ M.card := mul_one _

/-! ## HW Lemma 3.6 (union-of-matchings bound)

For a graph that decomposes as a disjoint union of `t` induced matchings each
of size `r`, the graph test acceptance is bounded by
`e^{-tr/8} + d(f)^{r/4}` (HW Lemma 3.6).  This bound is much sharper than the
universal Theorem 3.2 bound when the graph admits large induced matchings.

The proof refines the expansion in Theorem 3.2: subsets `S ⊆ E` are split
into two cases based on whether they contain an induced matching of size
`r/4`.  Subsets with such a matching contribute at most `d(f)^{r/4}` per
term by Lemma 3.4 (multi-variable).  Subsets without one are counted via
Chernoff: each `M_i` contributes a `Binomial(r, 1/2)` count of edges in
`S ∩ M_i`, and by the Chernoff lower tail this falls below `r/4` with
probability at most `e^{-r/8}`; independence over the `t` matchings yields
an `e^{-tr/8}` bound on the count.

`graphTestAcceptance_le_with_matching_split` is the conditional form: the caller
supplies the per-subset bound for "matching-rich" subsets (the
`hP_match_bound` hypothesis, abstracting Lemma 3.4) and the *count* bound
for "matching-poor" subsets (the `h_no_match_count` hypothesis, abstracting
the Chernoff argument).  `graphTestAcceptance_le_with_matching_via_lemma_3_4` discharges
the first with Lemma 3.4, and `graphTestAcceptance_le_via_matching_threshold` also the
second, with an elementary binomial estimate in place of Chernoff.
-/

/-- Each BLR edge factor `t_e(x) = f(x_i x_j) f(x_i) f(x_j)` for `±1`-valued
`f` is `±1`-valued, hence its absolute value is at most `1`. -/
private lemma abs_blr_factor_le_one {k : ℕ} {α : Type*} (f : Boolean.Cube.Ω α → ℝ)
    (hfpm : ∀ x, f x * f x = 1) (x : Fin k → Boolean.Cube.Ω α) (e : Fin k × Fin k) :
    |f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)| ≤ 1 := by
  have hsq : (f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)) *
              (f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)) = 1 := by
    have h1 := hfpm (BoolCube.mul (x e.1) (x e.2))
    have h2 := hfpm (x e.1)
    have h3 := hfpm (x e.2)
    calc
      _ = (f (BoolCube.mul (x e.1) (x e.2)) * f (BoolCube.mul (x e.1) (x e.2))) *
            (f (x e.1) * f (x e.1)) * (f (x e.2) * f (x e.2)) := by ring
      _ = 1 * 1 * 1 := by rw [h1, h2, h3]
      _ = 1 := by ring
  nlinarith [hsq, sq_nonneg
    (f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)),
    abs_nonneg (f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)),
    sq_abs (f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2))]

/-- A product of BLR edge factors is `±1`-valued, hence bounded by `1` in
absolute value. -/
private lemma abs_blr_prod_le_one {k : ℕ} {α : Type*} (f : Boolean.Cube.Ω α → ℝ)
    (hfpm : ∀ x, f x * f x = 1) (x : Fin k → Boolean.Cube.Ω α)
    (S : Finset (Fin k × Fin k)) :
    |∏ e ∈ S, f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)| ≤ 1 := by
  classical
  rw [Finset.abs_prod]
  calc
    (∏ e ∈ S, |f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)|)
        ≤ ∏ _e ∈ S, (1 : ℝ) :=
          Finset.prod_le_prod₀
            (fun e _ => abs_nonneg _)
            (fun e _ => abs_blr_factor_le_one f hfpm x e)
    _ = 1 := by rw [Finset.prod_const_one]

/--
**HW Lemma 3.6**, conditional form.

Given a predicate `hasMatch : Finset (Fin k × Fin k) → Prop` distinguishing
"matching-rich" subsets, two hypotheses suffice:

1. Every matching-rich subset `S` satisfies the tighter Lemma 3.4-style bound
   `|kCubeAvg [∏ t_e]| ≤ d_match`.
2. The *count* of matching-poor subsets is at most `d_count · 2^|E|`.

Then the BLR graph-test acceptance is bounded by `d_match + d_count`.
Plugging in `d_match = d(f)^{r/4}` and `d_count = e^{-tr/8}` for a union of
`t` induced matchings of size `r` recovers the standard form of Lemma 3.6.

The proof refines the expansion used in Theorem 3.2: each term in the
`∑_S ⊆ E` expansion is bounded by `d_match` if `hasMatch S` holds, else by
the trivial `1`-bound on the BLR product factor.
-/
theorem graphTestAcceptance_le_with_matching_split {k : ℕ}
    (E : Finset (Fin k × Fin k)) (f : Boolean.Cube.Ω α → ℝ)
    (hfpm : ∀ x, f x * f x = 1)
    {d_match d_count : ℝ}
    (hd_match_nonneg : 0 ≤ d_match)
    (hasMatch : Finset (Fin k × Fin k) → Prop) [DecidablePred hasMatch]
    (hP_match_bound : ∀ S ∈ E.powerset, hasMatch S →
      |kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α =>
        ∏ e ∈ S, f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2))| ≤ d_match)
    (h_no_match_count :
      ((E.powerset.filter (fun S => ¬ hasMatch S)).card : ℝ) ≤
        d_count * (2 : ℝ) ^ E.card) :
    graphTestAcceptance E f ≤ d_match + d_count := by
  classical
  set t : Fin k × Fin k → (Fin k → Boolean.Cube.Ω α) → ℝ :=
    fun e x => f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2) with ht_def
  -- Step 1: expand the integrand exactly as in Theorem 3.2.
  have hintegrand : ∀ x : Fin k → Boolean.Cube.Ω α,
      (∏ e ∈ E, (1 + t e x) / 2) =
        (1 / 2 : ℝ) ^ E.card *
          ∑ S ∈ E.powerset, ∏ e ∈ S, t e x := by
    intro x
    have heq : (∏ e ∈ E, (1 + t e x) / 2) =
        (∏ _e ∈ E, (1 / 2 : ℝ)) * (∏ e ∈ E, (1 + t e x)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro e _; ring
    rw [heq, Finset.prod_const, Finset.prod_one_add]
  unfold graphTestAcceptance
  have hrw :
      (fun x : Fin k → Boolean.Cube.Ω α =>
        ∏ e ∈ E,
          (1 + f (BoolCube.mul (x e.1) (x e.2)) * f (x e.1) * f (x e.2)) / 2) =
      (fun x => (1 / 2 : ℝ) ^ E.card * ∑ S ∈ E.powerset, ∏ e ∈ S, t e x) := by
    funext x; exact hintegrand x
  rw [hrw, kCubeAvg_const_mul, kCubeAvg_sum]
  -- Step 2: split the sum by `hasMatch`.
  rw [show ∑ S ∈ E.powerset, kCubeAvg (fun x => ∏ e ∈ S, t e x) =
        ∑ S ∈ E.powerset.filter (fun S => hasMatch S),
            kCubeAvg (fun x => ∏ e ∈ S, t e x) +
          ∑ S ∈ E.powerset.filter (fun S => ¬ hasMatch S),
            kCubeAvg (fun x => ∏ e ∈ S, t e x) from
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm]
  -- Step 3: bound the matching-rich and matching-poor sums separately.
  -- Matching-rich: each term has absolute value ≤ d_match.
  have h_match_term : ∀ S ∈ E.powerset.filter (fun S => hasMatch S),
      kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α => ∏ e ∈ S, t e x) ≤ d_match := by
    intro S hS
    rw [Finset.mem_filter] at hS
    exact (abs_le.mp (hP_match_bound S hS.1 hS.2)).2
  have h_match_sum_bound :
      ∑ S ∈ E.powerset.filter (fun S => hasMatch S),
          kCubeAvg (fun x => ∏ e ∈ S, t e x) ≤
        ((E.powerset.filter (fun S => hasMatch S)).card : ℝ) * d_match := by
    calc
      ∑ S ∈ E.powerset.filter (fun S => hasMatch S),
          kCubeAvg (fun x => ∏ e ∈ S, t e x)
          ≤ ∑ _S ∈ E.powerset.filter (fun S => hasMatch S), d_match :=
            Finset.sum_le_sum h_match_term
      _ = ((E.powerset.filter (fun S => hasMatch S)).card : ℝ) * d_match := by
            rw [Finset.sum_const, nsmul_eq_mul]
  -- Matching-poor: each term has absolute value ≤ 1.
  have h_nomatch_term : ∀ S ∈ E.powerset.filter (fun S => ¬ hasMatch S),
      kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α => ∏ e ∈ S, t e x) ≤ 1 := by
    intro S _hS
    have habs : |kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α => ∏ e ∈ S, t e x)| ≤ 1 :=
      abs_kCubeAvg_le_of_pointwise_bound _ (fun x => abs_blr_prod_le_one f hfpm x S)
    exact (abs_le.mp habs).2
  have h_nomatch_sum_bound :
      ∑ S ∈ E.powerset.filter (fun S => ¬ hasMatch S),
          kCubeAvg (fun x => ∏ e ∈ S, t e x) ≤
        ((E.powerset.filter (fun S => ¬ hasMatch S)).card : ℝ) := by
    calc
      ∑ S ∈ E.powerset.filter (fun S => ¬ hasMatch S),
          kCubeAvg (fun x => ∏ e ∈ S, t e x)
          ≤ ∑ _S ∈ E.powerset.filter (fun S => ¬ hasMatch S), (1 : ℝ) :=
            Finset.sum_le_sum h_nomatch_term
      _ = ((E.powerset.filter (fun S => ¬ hasMatch S)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Step 4: assemble bounds.
  have h_card_powerset_le : ((E.powerset.filter (fun S => hasMatch S)).card : ℝ) ≤
      ((E.powerset).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have h_card_powerset_eq : ((E.powerset).card : ℝ) = (2 : ℝ) ^ E.card := by
    rw [Finset.card_powerset]; push_cast; rfl
  have hpow_half_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ E.card := by positivity
  have hpow_half_two_eq : (1 / 2 : ℝ) ^ E.card * (2 : ℝ) ^ E.card = 1 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ E.card := pow_pos (by norm_num) _
    rw [show ((1 / 2 : ℝ) ^ E.card) = 1 / (2 : ℝ) ^ E.card from by
      rw [div_pow, one_pow]]
    field_simp
  calc
    (1 / 2 : ℝ) ^ E.card *
        (∑ S ∈ E.powerset.filter (fun S => hasMatch S),
            kCubeAvg (fun x : Fin k → Boolean.Cube.Ω α => ∏ e ∈ S, t e x) +
          ∑ S ∈ E.powerset.filter (fun S => ¬ hasMatch S),
            kCubeAvg (fun x => ∏ e ∈ S, t e x))
        ≤ (1 / 2 : ℝ) ^ E.card *
            (((E.powerset.filter (fun S => hasMatch S)).card : ℝ) * d_match +
              ((E.powerset.filter (fun S => ¬ hasMatch S)).card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hpow_half_nonneg
          linarith [h_match_sum_bound, h_nomatch_sum_bound]
    _ ≤ (1 / 2 : ℝ) ^ E.card *
            ((2 : ℝ) ^ E.card * d_match +
              d_count * (2 : ℝ) ^ E.card) := by
          apply mul_le_mul_of_nonneg_left _ hpow_half_nonneg
          have h_match_card_le :
              ((E.powerset.filter (fun S => hasMatch S)).card : ℝ) ≤ (2 : ℝ) ^ E.card :=
            le_trans h_card_powerset_le h_card_powerset_eq.le
          have hmul : ((E.powerset.filter (fun S => hasMatch S)).card : ℝ) * d_match ≤
              (2 : ℝ) ^ E.card * d_match :=
            mul_le_mul_of_nonneg_right h_match_card_le hd_match_nonneg
          linarith [hmul, h_no_match_count]
    _ = d_match + d_count := by
          rw [show (1 / 2 : ℝ) ^ E.card *
                ((2 : ℝ) ^ E.card * d_match + d_count * (2 : ℝ) ^ E.card) =
              ((1 / 2 : ℝ) ^ E.card * (2 : ℝ) ^ E.card) * d_match +
                d_count * ((1 / 2 : ℝ) ^ E.card * (2 : ℝ) ^ E.card) from by ring]
          rw [hpow_half_two_eq]; ring

/--
**Lemma 3.6 with the matching bound discharged via Lemma 3.4.**

For a graph `(Fin k, E)` (no self-loops, antisymmetric), `±1`-valued `f` with
`d(f) ≤ d`, and a caller-supplied "induced matching of size `m`" witness
function (capturing the predicate `hasMatch`), the BLR graph-test acceptance
is bounded by `d^m + d_count`, where `d_count` is the caller-supplied count
bound on matching-poor subsets.

The matching-rich bound (`d^m`) comes from `abs_kCubeAvg_blr_prod_with_matching_le`
(Lemma 3.4).  The `d_count` bound for matching-poor subsets remains a hypothesis;
`graphTestAcceptance_le_via_matching_threshold` discharges it with a binomial estimate.
-/
theorem graphTestAcceptance_le_with_matching_via_lemma_3_4 {k : ℕ}
    (E : Finset (Fin k × Fin k))
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : Boolean.Cube.Ω α → ℝ)
    {d : ℝ} (hf : ∀ A : Finset α, |Boolean.Cube.fhat f A| ≤ d)
    (hfpm : ∀ x, f x * f x = 1)
    (m : ℕ) (d_count : ℝ)
    -- Every subset satisfying `hasMatch` contains an induced matching of size `m`.
    (hasMatch : Finset (Fin k × Fin k) → Prop) [DecidablePred hasMatch]
    (h_witness : ∀ S ∈ E.powerset, hasMatch S →
      ∃ M : Finset (Fin k × Fin k), InducedMatching S M ∧ M.card = m)
    -- The count bound for matching-poor subsets (e.g. Chernoff bound).
    (h_no_match_count :
      ((E.powerset.filter (fun S => ¬ hasMatch S)).card : ℝ) ≤
        d_count * (2 : ℝ) ^ E.card) :
    graphTestAcceptance E f ≤ d ^ m + d_count := by
  have hd_nonneg : 0 ≤ d := (abs_nonneg _).trans (hf ∅)
  have hd_pow_nonneg : 0 ≤ d ^ m := pow_nonneg hd_nonneg m
  -- Apply the conditional Lemma 3.6 with d_match := d^m, discharging
  -- the matching bound via Lemma 3.4.
  apply graphTestAcceptance_le_with_matching_split E f hfpm hd_pow_nonneg hasMatch
  · -- For each matching-rich S, the bound is d^m via Lemma 3.4.
    intro S hS hasMatch_S
    obtain ⟨M, h_mat, h_card⟩ := h_witness S hS hasMatch_S
    have hS_subset : S ⊆ E := Finset.mem_powerset.mp hS
    have hS_no_self_loop : ∀ e ∈ S, e.1 ≠ e.2 :=
      fun e he => hE_no_self_loop e (hS_subset he)
    have hS_antisymm : ∀ e ∈ S, (e.2, e.1) ∉ S := by
      intro e he h_rev
      exact hE_antisymm e (hS_subset he) (hS_subset h_rev)
    have h_bound := abs_kCubeAvg_blr_prod_with_matching_le hS_no_self_loop
      hS_antisymm M h_mat f hf hfpm
    rw [h_card] at h_bound
    exact h_bound
  · exact h_no_match_count

/-! ## Chernoff-type bound on binomial partial sums

For the unconditional Lemma 3.6 we need a Chernoff-style tail bound on
the count of "matching-poor" subsets.  This section provides the underlying
combinatorial inequality

  `3^(r-t) · ∑_{k=0}^{t} C(r, k) ≤ 4^r`

via a direct Markov-on-MGF argument (no measure theory):
1. The binomial theorem expands `4^r = (1+3)^r = ∑ C(r,k) · 3^(r-k)`.
2. For each `k ≤ t`, the exponent `r-k ≥ r-t`, so `3^(r-k) ≥ 3^(r-t)`.
3. Hence `C(r,k) · 3^(r-t) ≤ C(r,k) · 3^(r-k)`, and summing for `k ≤ t`
   gives `3^(r-t) · ∑ ≤ 4^r`.

Plugging `t = r/4` yields `∑_{k < r/4} C(r,k) ≤ 4^r / 3^(3r/4) ≈ 1.754^r`,
which is stronger than the paper's stated `2^r · exp(-r/8) ≈ 1.764^r`
bound.
-/

/-- **Chernoff-type binomial partial sum bound.**

`3^(r-t) · ∑_{k=0}^{t} C(r, k) ≤ 4^r` for any `r, t : ℕ`.
-/
theorem chernoff_binomial_partial_sum (r t : ℕ) :
    (3 : ℝ) ^ (r - t) *
        ((Finset.range (t + 1)).sum (fun k => (Nat.choose r k : ℝ))) ≤
      (4 : ℝ) ^ r := by
  classical
  -- Step 1: 4^r = ∑ C(r, k) * 3^(r-k) over k ∈ range (r+1), by binomial theorem.
  have h_binomial :
      (4 : ℝ) ^ r =
        ∑ k ∈ Finset.range (r + 1), (Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k) := by
    have h_eq : (4 : ℝ) = 1 + 3 := by norm_num
    rw [h_eq, add_pow]
    apply Finset.sum_congr rfl
    intros k _
    rw [one_pow, one_mul]
    ring
  -- Step 2: Termwise bound for k ∈ range (t+1):
  -- 3^(r-t) * C(r, k) ≤ C(r, k) * 3^(r-k).
  have h_termwise : ∀ k ∈ Finset.range (t + 1),
      (3 : ℝ) ^ (r - t) * (Nat.choose r k : ℝ) ≤
        (Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k) := by
    intros k hk
    rw [Finset.mem_range] at hk
    -- For k ≤ t (i.e., k < t + 1): r - k ≥ r - t.
    -- Hence 3^(r-t) ≤ 3^(r-k).
    have hk_le : k ≤ t := Nat.lt_succ_iff.mp hk
    have h_exp_le : r - t ≤ r - k := Nat.sub_le_sub_left hk_le r
    have h_3_pow_le : (3 : ℝ) ^ (r - t) ≤ (3 : ℝ) ^ (r - k) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h_exp_le
    have h_choose_nonneg : (0 : ℝ) ≤ (Nat.choose r k : ℝ) := Nat.cast_nonneg _
    calc
      (3 : ℝ) ^ (r - t) * (Nat.choose r k : ℝ)
          ≤ (3 : ℝ) ^ (r - k) * (Nat.choose r k : ℝ) :=
            mul_le_mul_of_nonneg_right h_3_pow_le h_choose_nonneg
      _ = (Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k) := by ring
  -- Step 3: Sum termwise inequality.
  have h_sum_step :
      ∑ k ∈ Finset.range (t + 1),
          ((3 : ℝ) ^ (r - t) * (Nat.choose r k : ℝ)) ≤
        ∑ k ∈ Finset.range (t + 1),
          ((Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k)) :=
    Finset.sum_le_sum h_termwise
  -- Step 4: Extend the sum to range (max (t+1) (r+1)) — extra terms are non-negative.
  have h_sub_max : Finset.range (t + 1) ⊆ Finset.range (max (t + 1) (r + 1)) := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    exact lt_of_lt_of_le hk (Nat.le_max_left _ _)
  have h_sub_r : Finset.range (r + 1) ⊆ Finset.range (max (t + 1) (r + 1)) := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    exact lt_of_lt_of_le hk (Nat.le_max_right _ _)
  have h_extend :
      ∑ k ∈ Finset.range (t + 1),
          ((Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k)) ≤
        ∑ k ∈ Finset.range (max (t + 1) (r + 1)),
          ((Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg h_sub_max
    intros k _ _
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
  -- Step 5: For k ≥ r+1, C(r, k) = 0, so the extended sum equals the binomial sum.
  have h_full_eq :
      ∑ k ∈ Finset.range (max (t + 1) (r + 1)),
          ((Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k)) =
        ∑ k ∈ Finset.range (r + 1),
          ((Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k)) := by
    rw [Finset.sum_subset_zero_on_sdiff (h := h_sub_r)]
    · intros k hk
      simp only [Finset.mem_sdiff, Finset.mem_range] at hk
      have hk_ge : r + 1 ≤ k := Nat.not_lt.mp hk.2
      have : Nat.choose r k = 0 := Nat.choose_eq_zero_of_lt hk_ge
      rw [this]
      simp
    · intros _ _; rfl
  calc
    (3 : ℝ) ^ (r - t) *
        ∑ k ∈ Finset.range (t + 1), (Nat.choose r k : ℝ)
        = ∑ k ∈ Finset.range (t + 1),
            ((3 : ℝ) ^ (r - t) * (Nat.choose r k : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (t + 1),
            ((Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k)) := h_sum_step
    _ ≤ ∑ k ∈ Finset.range (max (t + 1) (r + 1)),
            ((Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k)) := h_extend
    _ = ∑ k ∈ Finset.range (r + 1),
            ((Nat.choose r k : ℝ) * (3 : ℝ) ^ (r - k)) := h_full_eq
    _ = (4 : ℝ) ^ r := h_binomial.symm

/-- The number of subsets of size at most `t` is the partial sum of binomial
coefficients. -/
private lemma card_powerset_filter_card_le {α : Type*} [DecidableEq α]
    (M : Finset α) (t : ℕ) :
    (M.powerset.filter (fun S => S.card ≤ t)).card =
      ∑ k ∈ Finset.range (t + 1), (M.powersetCard k).card := by
  classical
  -- Partition: { S ⊆ M : |S| ≤ t } = ⊔_{k ≤ t} { S ⊆ M : |S| = k }.
  have h_eq :
      M.powerset.filter (fun S => S.card ≤ t) =
        (Finset.range (t + 1)).biUnion (fun k => M.powersetCard k) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hS_sub, hS_card⟩
      exact ⟨S.card, Nat.lt_succ_iff.mpr hS_card, hS_sub, rfl⟩
    · rintro ⟨k, hk, hS_sub, hS_card⟩
      exact ⟨hS_sub, hS_card ▸ Nat.lt_succ_iff.mp hk⟩
  rw [h_eq]
  -- The biUnion is disjoint (different k give different sizes).
  rw [Finset.card_biUnion]
  intros k₁ _ k₂ _ h_ne
  apply Finset.disjoint_left.mpr
  intros S hS₁ hS₂
  rw [Finset.mem_powersetCard] at hS₁ hS₂
  exact h_ne (hS₁.2.symm.trans hS₂.2)

/-- **Chernoff-type subset count bound.**

For any Finset `M ⊆ α` with `|M| = r`, the count of subsets of `M` with at most
`t` elements is bounded by `4^r / 3^(r-t)` (equivalently,
`3^(r-t) · count ≤ 4^r`). -/
theorem chernoff_subset_count_le {α : Type*} [DecidableEq α]
    {r t : ℕ} (M : Finset α) (hM : M.card = r) :
    (3 : ℝ) ^ (r - t) *
        ((M.powerset.filter (fun S => S.card ≤ t)).card : ℝ) ≤
      (4 : ℝ) ^ r := by
  classical
  rw [card_powerset_filter_card_le M t]
  have hsum_eq :
      ((∑ k ∈ Finset.range (t + 1), (M.powersetCard k).card : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (t + 1), (Nat.choose r k : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_powersetCard, hM]
  rw [hsum_eq]
  exact chernoff_binomial_partial_sum r t

/--
**HW Lemma 3.6 via a size threshold.**

For a graph `(Fin k, E)` (no self-loops, antisymmetric), `±1`-valued `f` with
`d(f) ≤ d`, and a size threshold `threshold` such that any
subset `S ⊆ E` of size `> threshold` contains an induced matching of size `m`,
the BLR graph-test acceptance is bounded by
  `d^m + 2^|E| / 3^(|E| - threshold)`.

The two terms come from:
- the matching-rich bound `d^m` from `abs_kCubeAvg_blr_prod_with_matching_le`
  (multi-variable Lemma 3.4);
- the matching-poor count bound from `chernoff_subset_count_le`.

For the paper's setup of a union of `t` matchings of size `r`, with `m = r/4`, taking
`threshold = t · m - 1 = tr/4 - 1` (so `|S| > threshold` ⇔ `|S| ≥ tr/4`) and
`|E| = rt` yields `2^|E| / 3^(|E| - threshold) = 2^{rt} / 3^{3rt/4 + 1}`,
which decays exponentially in `rt`, slightly faster than the paper's `e^{-tr/8}`.
-/
theorem graphTestAcceptance_le_via_matching_threshold {k : ℕ}
    (E : Finset (Fin k × Fin k))
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : Boolean.Cube.Ω α → ℝ)
    {d : ℝ} (hf : ∀ A : Finset α, |Boolean.Cube.fhat f A| ≤ d)
    (hfpm : ∀ x, f x * f x = 1)
    (m threshold : ℕ)
    -- Any subset of size > threshold contains an induced matching of size m.
    (h_size_implies_matching : ∀ S ∈ E.powerset, threshold < S.card →
      ∃ M : Finset (Fin k × Fin k), InducedMatching S M ∧ M.card = m) :
    graphTestAcceptance E f ≤
      d ^ m + (2 : ℝ) ^ E.card / (3 : ℝ) ^ (E.card - threshold) := by
  classical
  let hasMatch : Finset (Fin k × Fin k) → Prop := fun S => threshold < S.card
  have : DecidablePred hasMatch := fun S => Nat.decLt threshold S.card
  -- Chernoff-type count with `t = threshold`.
  have h_chernoff :=
    chernoff_subset_count_le (r := E.card) (t := threshold) E rfl
  -- ¬ hasMatch S ↔ S.card ≤ threshold.
  have h_filter_eq :
      E.powerset.filter (fun S => ¬ hasMatch S) =
      E.powerset.filter (fun S => S.card ≤ threshold) := by
    apply Finset.filter_congr
    intros S _hS
    show (¬ threshold < S.card) ↔ S.card ≤ threshold
    exact not_lt
  have h_3_pow_pos : (0 : ℝ) < (3 : ℝ) ^ (E.card - threshold) :=
    pow_pos (by norm_num) _
  have h_2_pow_pos : (0 : ℝ) < (2 : ℝ) ^ E.card := pow_pos (by norm_num) _
  have h_count_bound :
      ((E.powerset.filter (fun S => ¬ hasMatch S)).card : ℝ) ≤
        (2 : ℝ) ^ E.card / (3 : ℝ) ^ (E.card - threshold) *
          (2 : ℝ) ^ E.card := by
    rw [h_filter_eq]
    -- chernoff: 3^(|E|-threshold) * count(|S| ≤ threshold) ≤ 4^|E|.
    -- So count ≤ 4^|E| / 3^(|E|-threshold).
    have h_from_chernoff :
        ((E.powerset.filter (fun S => S.card ≤ threshold)).card : ℝ) ≤
          (4 : ℝ) ^ E.card / (3 : ℝ) ^ (E.card - threshold) := by
      rw [le_div_iff₀ h_3_pow_pos]
      linarith [h_chernoff]
    -- Algebra: 4^|E|/3^(|E|-threshold) = (2^|E| / 3^(|E|-threshold)) * 2^|E|.
    have h_4_to_2 : (4 : ℝ) ^ E.card = (2 : ℝ) ^ E.card * (2 : ℝ) ^ E.card := by
      rw [show (4 : ℝ) = 2 * 2 from by norm_num, mul_pow]
    calc
      ((E.powerset.filter (fun S => S.card ≤ threshold)).card : ℝ)
          ≤ (4 : ℝ) ^ E.card / (3 : ℝ) ^ (E.card - threshold) := h_from_chernoff
      _ = (2 : ℝ) ^ E.card * (2 : ℝ) ^ E.card / (3 : ℝ) ^ (E.card - threshold) := by
            rw [h_4_to_2]
      _ = (2 : ℝ) ^ E.card / (3 : ℝ) ^ (E.card - threshold) * (2 : ℝ) ^ E.card := by
            ring
  apply graphTestAcceptance_le_with_matching_via_lemma_3_4 E hE_no_self_loop
    hE_antisymm f hf hfpm m
    ((2 : ℝ) ^ E.card / (3 : ℝ) ^ (E.card - threshold)) hasMatch
  · intros S hS hasMatch_S
    exact h_size_implies_matching S hS hasMatch_S
  · exact h_count_bound

end

end GraphTest
end
end PCP.HastadWigderson
