import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Finset

/-!
# Cauchy–Schwarz and sum-of-absolute-values bounds in finite dimensions

Forms of the Cauchy–Schwarz inequality for finite real sums and for `EuclideanSpace ℝ (Fin n)`,
bounds on `∑ |vᵢ|` by the Euclidean norm, and a bound on bilinear forms. They are used in the
Gaussian toolkit (`Gaussian.BakryLedoux`, `Gaussian.Perimeter`, `Gaussian.Isoperimetry`).

## Main results

### Cauchy–Schwarz for finite sums
* `abs_sum_mul_le_sqrt_sum_sq`: `|∑ aᵢbᵢ| ≤ √(∑ aᵢ²) * √(∑ bᵢ²)`
* `abs_sum_mul_le_sqrt_of_unit`: the special case `∑ vᵢ² = 1`
* `cauchy_schwarz_2d`, `abs_cauchy_schwarz_2d`: `ac + bd ≤ √(a²+b²) * √(c²+d²)`, and the same
  bound for `|ac + bd|`

### EuclideanSpace forms
* `inner_euclidean_abs_le_norm`: `|⟪x, y⟫| ≤ ‖x‖ * ‖y‖`
* `euclidean_inner_eq_sum`, `euclidean_norm_eq_sqrt_sum`: the inner product and norm as
  coordinate sums

### Sums of absolute values
* `sum_abs_le_sqrt_n_mul_norm`: `∑|vᵢ| ≤ √n * ‖v‖`
* `sum_abs_le_n_mul_norm`: `∑|vᵢ| ≤ n * ‖v‖`

### Bilinear forms
* `abs_bilinear_sum_le`: `|∑ⱼₖ Mⱼₖ vⱼ wₖ| ≤ M_bound * (∑|vⱼ|)(∑|wₖ|)` when `|Mⱼₖ| ≤ M_bound`
-/

namespace ForMathlib.CauchySchwarzHelpers

open BigOperators Real

noncomputable section

/-! ## Section 1: Basic Cauchy-Schwarz for Finite Sums -/

/-- **Cauchy–Schwarz for finite sums**: `|∑ aᵢbᵢ| ≤ √(∑ aᵢ²) * √(∑ bᵢ²)`.

Obtained from `Finset.sum_mul_sq_le_sq_mul_sq` by taking square roots. -/
lemma abs_sum_mul_le_sqrt_sum_sq {n : ℕ} (a b : Fin n → ℝ) :
    |∑ i, a i * b i| ≤ Real.sqrt (∑ i, (a i)^2) * Real.sqrt (∑ i, (b i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have h_sq : (∑ i, a i * b i)^2 ≤ (∑ i, (a i)^2) * ∑ i, (b i)^2 := by convert h using 2
  have h1 : 0 ≤ ∑ i, (a i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ i, (b i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc |∑ i, a i * b i|
      = Real.sqrt ((∑ i, a i * b i)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i, (a i)^2) * ∑ i, (b i)^2) := Real.sqrt_le_sqrt h_sq
    _ = Real.sqrt (∑ i, (a i)^2) * Real.sqrt (∑ i, (b i)^2) := Real.sqrt_mul h1 _

/-- **Cauchy–Schwarz for unit vectors**: when `∑ vᵢ² = 1`, `|∑ vᵢ bᵢ| ≤ √(∑ bᵢ²)`. -/
lemma abs_sum_mul_le_sqrt_of_unit {n : ℕ} (v b : Fin n → ℝ) (hv : ∑ i, (v i)^2 = 1) :
    |∑ i, v i * b i| ≤ Real.sqrt (∑ i, (b i)^2) := by
  calc |∑ i, v i * b i|
      ≤ Real.sqrt (∑ i, (v i)^2) * Real.sqrt (∑ i, (b i)^2) := abs_sum_mul_le_sqrt_sum_sq v b
    _ = Real.sqrt 1 * Real.sqrt (∑ i, (b i)^2) := by rw [hv]
    _ = Real.sqrt (∑ i, (b i)^2) := by rw [Real.sqrt_one, one_mul]

/-- **Two-dimensional Cauchy–Schwarz**: `ac + bd ≤ √(a²+b²) * √(c²+d²)`, proved directly from
`(ad - bc)² ≥ 0`. -/
lemma cauchy_schwarz_2d (a b c d : ℝ) :
    a * c + b * d ≤ Real.sqrt (a^2 + b^2) * Real.sqrt (c^2 + d^2) := by
  -- Use (ac + bd)² ≤ (a² + b²)(c² + d²) which follows from expanding (ad - bc)² ≥ 0
  have h_sq : (a * c + b * d)^2 ≤ (a^2 + b^2) * (c^2 + d^2) := by
    have h : 0 ≤ (a * d - b * c)^2 := sq_nonneg _
    calc (a * c + b * d)^2
        = (a^2 + b^2) * (c^2 + d^2) - (a * d - b * c)^2 := by ring
      _ ≤ (a^2 + b^2) * (c^2 + d^2) := by linarith
  -- Take square roots
  have h_sqrt_sq : Real.sqrt ((a * c + b * d)^2) ≤
      Real.sqrt ((a^2 + b^2) * (c^2 + d^2)) := Real.sqrt_le_sqrt h_sq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity : 0 ≤ a^2 + b^2)] at h_sqrt_sq
  calc a * c + b * d ≤ |a * c + b * d| := le_abs_self _
    _ ≤ Real.sqrt (a^2 + b^2) * Real.sqrt (c^2 + d^2) := h_sqrt_sq

/-- **Two-dimensional Cauchy–Schwarz with absolute value**:
`|ac + bd| ≤ √(a²+b²) * √(c²+d²)`. -/
lemma abs_cauchy_schwarz_2d (a b c d : ℝ) :
    |a * c + b * d| ≤ Real.sqrt (a^2 + b^2) * Real.sqrt (c^2 + d^2) := by
  have h_pos := cauchy_schwarz_2d a b c d
  have h_neg := cauchy_schwarz_2d (-a) (-b) c d
  simp only [neg_mul, neg_sq] at h_neg
  rw [abs_le]
  constructor
  · -- Lower bound, from the inequality for `(-a, -b)`.
    have h : -(a * c + b * d) ≤ Real.sqrt (a^2 + b^2) * Real.sqrt (c^2 + d^2) := by linarith
    linarith
  · exact h_pos

/-! ## Section 2: EuclideanSpace / WithLp Forms -/

/-- **Cauchy–Schwarz for the inner product** on `EuclideanSpace ℝ (Fin n)`:
`|⟪x, y⟫| ≤ ‖x‖ * ‖y‖`. This is `abs_real_inner_le_norm`, restated for `EuclideanSpace`. -/
lemma inner_euclidean_abs_le_norm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    |@inner ℝ _ _ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y

/-- The inner product on `EuclideanSpace ℝ (Fin n)` is `∑ xᵢ yᵢ`. -/
lemma euclidean_inner_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ _ _ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [RCLike.inner_apply, conj_trivial] using (RCLike.inner_apply' (x.ofLp i) (y.ofLp i))

/-- The norm on `EuclideanSpace ℝ (Fin n)` is `√(∑ xᵢ²)`. -/
lemma euclidean_norm_eq_sqrt_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = Real.sqrt (∑ i, (x i)^2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs]

/-! ## Section 3: Sums of absolute values -/

/-- For `v` in `WithLp 2 (Fin n → ℝ)`, `∑|vᵢ| ≤ √n * ‖v‖`.

By Cauchy–Schwarz, `(∑ 1 · |vᵢ|)² ≤ (∑ 1²)(∑ vᵢ²) = n ‖v‖²`. -/
lemma sum_abs_le_sqrt_n_mul_norm {n : ℕ} (v : WithLp 2 (Fin n → ℝ)) :
    ∑ i : Fin n, |v i| ≤ Real.sqrt n * ‖v‖ := by
  by_cases hn : n = 0
  · subst hn; simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero,
      Real.sqrt_zero, zero_mul, le_refl]
  -- Use Cauchy-Schwarz: (∑ᵢ fᵢ gᵢ)² ≤ (∑ᵢ fᵢ²)(∑ᵢ gᵢ²)
  -- With fᵢ = 1 and gᵢ = |vᵢ|: (∑ᵢ |vᵢ|)² ≤ n · ∑ᵢ vᵢ² = n ‖v‖²
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |v i|)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs, one_mul] at hCS
  have h_norm_sq : ∑ i : Fin n, (v i)^2 = ‖v‖^2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    congr 1
    ext i
    rw [Real.norm_eq_abs, sq_abs]
  rw [h_norm_sq] at hCS
  have h_nonneg : 0 ≤ ∑ i : Fin n, |v i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc ∑ i : Fin n, |v i|
      = Real.sqrt ((∑ i : Fin n, |v i|)^2) := (Real.sqrt_sq h_nonneg).symm
    _ ≤ Real.sqrt (n * ‖v‖^2) := Real.sqrt_le_sqrt hCS
    _ = Real.sqrt n * Real.sqrt (‖v‖^2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt n * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- For `v` in `WithLp 2 (Fin n → ℝ)`, `∑|vᵢ| ≤ n * ‖v‖`, since each `|vᵢ| ≤ ‖v‖`. This is weaker
than `sum_abs_le_sqrt_n_mul_norm`. -/
lemma sum_abs_le_n_mul_norm {n : ℕ} (v : WithLp 2 (Fin n → ℝ)) :
    ∑ i : Fin n, |v i| ≤ n * ‖v‖ := by
  have h : ∀ i : Fin n, |v i| ≤ ‖v‖ := fun i => by
    calc |v i| = ‖v i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v‖ := PiLp.norm_apply_le v i
  calc ∑ i : Fin n, |v i|
      ≤ ∑ _i : Fin n, ‖v‖ := Finset.sum_le_sum (fun i _ => h i)
    _ = n * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Each coordinate of `v` in `WithLp 2 (Fin n → ℝ)` satisfies `|vᵢ| ≤ ‖v‖`. -/
lemma abs_coord_le_norm {n : ℕ} (v : WithLp 2 (Fin n → ℝ)) (i : Fin n) :
    |v i| ≤ ‖v‖ := by
  calc |v i| = ‖v i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖v‖ := PiLp.norm_apply_le v i

/-! ## Section 4: Bilinear Form Bounds -/

/-- If every entry satisfies `|Mⱼₖ| ≤ M_bound`, then
`|∑ⱼₖ Mⱼₖ vⱼ wₖ| ≤ M_bound * (∑|vⱼ|)(∑|wₖ|)`. Used to bound Hessian contractions. -/
lemma abs_bilinear_sum_le {n : ℕ} {M_bound : ℝ} (_hM : 0 ≤ M_bound)
    (M : Fin n → Fin n → ℝ) (hM_bound : ∀ j k, |M j k| ≤ M_bound)
    (v w : Fin n → ℝ) :
    |∑ j : Fin n, ∑ k : Fin n, M j k * v j * w k| ≤
      M_bound * (∑ j : Fin n, |v j|) * ∑ k : Fin n, |w k| := by
  calc |∑ j : Fin n, ∑ k : Fin n, M j k * v j * w k|
      ≤ ∑ j : Fin n, |∑ k : Fin n, M j k * v j * w k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, |M j k * v j * w k| := by
        apply Finset.sum_le_sum; intro j _
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, ∑ k : Fin n, |M j k| * |v j| * |w k| := by
        congr 1; ext j; congr 1; ext k
        rw [abs_mul, abs_mul]
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, M_bound * |v j| * |w k| := by
        apply Finset.sum_le_sum; intro j _
        apply Finset.sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_right
        · apply mul_le_mul_of_nonneg_right (hM_bound j k) (abs_nonneg _)
        · exact abs_nonneg _
    _ = M_bound * (∑ j : Fin n, |v j|) * ∑ k : Fin n, |w k| := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]

/-! ## Section 5: Sum of Squares Lemmas -/

/-- Sum of squares is nonnegative. -/
lemma sum_sq_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ ∑ i, (a i)^2 :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Sum of products `aᵢ * aᵢ` equals sum of squares. -/
lemma sum_mul_self_eq_sum_sq {n : ℕ} (a : Fin n → ℝ) :
    ∑ i, a i * a i = ∑ i, (a i)^2 := by
  congr 1; ext i; ring

/-- Sum of `aᵢ * aᵢ` is nonnegative. -/
lemma sum_mul_self_nonneg' {n : ℕ} (a : Fin n → ℝ) : 0 ≤ ∑ i, a i * a i := by
  rw [sum_mul_self_eq_sum_sq]
  exact sum_sq_nonneg a

end

end ForMathlib.CauchySchwarzHelpers

namespace ForMathlib
/-- **Cauchy–Schwarz for finite sums**: `|∑ vᵢbᵢ| ≤ √(∑ vᵢ²) · √(∑ bᵢ²)`.
Alias of `ForMathlib.CauchySchwarzHelpers.abs_sum_mul_le_sqrt_sum_sq`. -/
lemma abs_sum_mul_le_sqrt_sum_sq {n : ℕ} (v b : Fin n → ℝ) :
    |∑ i, v i * b i| ≤ Real.sqrt (∑ i, (v i)^2) * Real.sqrt (∑ i, (b i)^2) :=
  CauchySchwarzHelpers.abs_sum_mul_le_sqrt_sum_sq v b

/-- When `∑ vᵢ² = 1`, `|∑ vᵢ bᵢ| ≤ √(∑ bᵢ²)`.
Alias of `ForMathlib.CauchySchwarzHelpers.abs_sum_mul_le_sqrt_of_unit`. -/
lemma abs_sum_mul_le_sqrt_sum_sq_of_unit {n : ℕ} (v b : Fin n → ℝ) (hv : ∑ i, (v i)^2 = 1) :
    |∑ i, v i * b i| ≤ Real.sqrt (∑ i, (b i)^2) :=
  CauchySchwarzHelpers.abs_sum_mul_le_sqrt_of_unit v b hv

end ForMathlib
