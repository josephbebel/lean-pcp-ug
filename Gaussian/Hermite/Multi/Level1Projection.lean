import ForMathlib.Analysis.InnerProductSpace.OrthonormalProjection
import Gaussian.Hermite.Multi.L2
import Gaussian.Hermite.Multi.Index

/-!
# The level-1 projection on `L²(γⁿ)`

The coordinate functions `x ↦ xᵢ` are exactly the degree-one normalized Hermite polynomials
(`hermiteMulti_unitMultiIndex`), so they form a finite orthonormal family in `L²(γⁿ)`. Applying
`ForMathlib.orthoProj` to that family gives the **level-1 projection** `P₁`, together with the
splitting

  `‖f‖² = ‖P₁f‖² + ‖f − P₁f‖²`   and   `‖P₁f‖² = ∑ᵢ ⟪xᵢ, f⟫²`.

This is the Gaussian counterpart of the Boolean-cube identities
`UniqueGames.KhotODonnell.ipV_self_eq_add` and `UniqueGames.KhotODonnell.ipV_P1_self`: `f` splits
orthogonally into its linear part and a remainder, and the norm of the linear part is the sum of
the squared level-1 coefficients. The file also shows that `P₁f` is represented by the continuous
linear form `x ↦ ∑ᵢ f̂(i) xᵢ` (`level1Proj_ae`) and that `f̂(i) = ∫ xᵢ f dγⁿ`.

Completeness of the Hermite system is not needed (unlike `hermiteL2_parseval`): an orthogonal
splitting off a finite orthonormal family is elementary
(`ForMathlib.Analysis.InnerProductSpace.OrthonormalProjection`).
-/

open BigOperators ProbabilityTheory MeasureTheory
open scoped InnerProductSpace

namespace Gaussian
open ForMathlib

noncomputable section

variable {n : ℕ}

/-! ## The coordinates as an orthonormal family -/

lemma unitMultiIndex_injective : Function.Injective (unitMultiIndex (n := n)) := by
  intro i j h
  by_contra hij
  have hi : (if i = i then (1 : ℕ) else 0) = (if j = i then (1 : ℕ) else 0) := congrFun h i
  simp [Ne.symm hij] at hi

/-- The `i`-th coordinate function `x ↦ xᵢ`, as an element of `L²(γⁿ)`.

It is the degree-one Hermite polynomial at `i`; the normalizing constant is `1` because
`∏ⱼ √((unitMultiIndex i j)!) = 1`. -/
def coordL2 (n : ℕ) (i : Fin n) : (Fin n → ℝ) →₂[gaussianPi n] ℝ :=
  hermiteL2 (unitMultiIndex i)

/-- **The coordinates are orthonormal in `L²(γⁿ)`.** -/
theorem coordL2_orthonormal (n : ℕ) : Orthonormal ℝ (coordL2 n) :=
  (hermiteL2_orthonormal (n := n)).comp _ unitMultiIndex_injective

/-- `coordL2 n i` is almost everywhere the coordinate function `x ↦ xᵢ`. -/
lemma coordL2_ae (n : ℕ) (i : Fin n) :
    (coordL2 n i : (Fin n → ℝ) → ℝ) =ᵐ[gaussianPi n] fun x => x i := by
  refine (MeasureTheory.MemLp.coeFn_toLp
    (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) (unitMultiIndex i))).trans ?_
  refine Filter.Eventually.of_forall fun x => ?_
  show hermiteNormalizedMulti (unitMultiIndex i) x = x i
  rw [hermiteNormalizedMulti, hermiteMulti_unitMultiIndex]
  have hprod : ∏ j : Fin n, Real.sqrt (((unitMultiIndex (n := n) i) j).factorial : ℝ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    unfold unitMultiIndex
    split_ifs <;> simp
  rw [hprod, div_one]

/-! ## The level-1 projection -/

/-- The **level-1 (linear) part** of `f ∈ L²(γⁿ)`: its orthogonal projection onto the span of the
coordinate functions. -/
def level1Proj (n : ℕ) (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    (Fin n → ℝ) →₂[gaussianPi n] ℝ :=
  orthoProj (coordL2 n) f

/-- The level-1 coefficients, `f̂(i) = ⟪xᵢ, f⟫`. -/
def level1Coeff (n : ℕ) (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) (i : Fin n) : ℝ :=
  inner ℝ (coordL2 n i) f

/-- **`‖P₁f‖² = ∑ᵢ f̂(i)²`.** -/
theorem norm_sq_level1Proj (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    ‖level1Proj n f‖ ^ 2 = ∑ i, level1Coeff n f i ^ 2 :=
  norm_sq_orthoProj (coordL2_orthonormal n) f

/-- **`⟪P₁f, f⟫ = ∑ᵢ f̂(i)²`.** -/
theorem inner_level1Proj_left (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    (inner ℝ (level1Proj n f) f : ℝ) = ∑ i, level1Coeff n f i ^ 2 :=
  inner_orthoProj_left f

/-- **The Pythagorean splitting on `L²(γⁿ)`**, the Gaussian analogue of
`UniqueGames.KhotODonnell.ipV_self_eq_add`. -/
theorem norm_sq_eq_level1Proj_add (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    ‖f‖ ^ 2 = ‖level1Proj n f‖ ^ 2 + ‖f - level1Proj n f‖ ^ 2 :=
  norm_sq_eq_orthoProj_add (coordL2_orthonormal n) f

/-- The residual, in terms of the level-1 coefficients. -/
theorem norm_sq_sub_level1Proj (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    ‖f - level1Proj n f‖ ^ 2 = ‖f‖ ^ 2 - ∑ i, level1Coeff n f i ^ 2 :=
  norm_sq_sub_orthoProj (coordL2_orthonormal n) f

/-- **Bessel**: `‖P₁f‖² ≤ ‖f‖²`. -/
theorem norm_sq_level1Proj_le (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    ‖level1Proj n f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  norm_sq_orthoProj_le (coordL2_orthonormal n) f

/-- The projection has the same level-1 coefficients as `f`: `P₁` is idempotent on coefficients. -/
theorem level1Coeff_level1Proj (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) (i : Fin n) :
    level1Coeff n (level1Proj n f) i = level1Coeff n f i :=
  inner_orthoProj (coordL2_orthonormal n) f i

/-! ## The projection as an explicit linear form

`P₁f` is an `L²` class; pointwise arguments need a measurable representative. It is the linear
form `x ↦ ∑ᵢ f̂(i) xᵢ`, which is continuous, hence measurable, so its level sets are measurable
sets. -/

/-- The coercion of a finite sum in `Lᵖ` is a.e. the sum of the coercions. -/
lemma coeFn_sum_ae {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} {ι : Type*}
    (s : Finset ι) (F : ι → (α →₂[μ] ℝ)) :
    ⇑(∑ i ∈ s, F i) =ᵐ[μ] fun x => ∑ i ∈ s, F i x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 μ] with x hx
    simpa using hx
  · intro a t ha ih
    rw [Finset.sum_insert ha]
    filter_upwards [MeasureTheory.Lp.coeFn_add (F a) (∑ i ∈ t, F i), ih] with x h1 h2
    rw [h1]
    simp only [Pi.add_apply]
    rw [h2, Finset.sum_insert ha]

/-- The linear form representing the level-1 projection. -/
def level1Form (n : ℕ) (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => ∑ i, level1Coeff n f i * x i

lemma continuous_level1Form (n : ℕ) (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    Continuous (level1Form n f) := by
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_const.mul (continuous_apply i)

lemma measurable_level1Form (n : ℕ) (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    Measurable (level1Form n f) := (continuous_level1Form n f).measurable

/-- **`P₁f` is a.e. the linear form `x ↦ ∑ᵢ f̂(i) xᵢ`.** -/
theorem level1Proj_ae (n : ℕ) (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) :
    (level1Proj n f : (Fin n → ℝ) → ℝ) =ᵐ[gaussianPi n] level1Form n f := by
  classical
  have hsum := coeFn_sum_ae (μ := gaussianPi n) (Finset.univ : Finset (Fin n))
    (fun i => (level1Coeff n f i) • coordL2 n i)
  have hall : ∀ᵐ x ∂(gaussianPi n), ∀ i : Fin n,
      ((level1Coeff n f i) • coordL2 n i : (Fin n → ℝ) →₂[gaussianPi n] ℝ) x
        = level1Coeff n f i * x i := by
    rw [MeasureTheory.ae_all_iff]
    intro i
    filter_upwards [MeasureTheory.Lp.coeFn_smul (level1Coeff n f i) (coordL2 n i),
      coordL2_ae n i] with x h1 h2
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h2]
  filter_upwards [hsum, hall] with x hx hall'
  show (level1Proj n f : (Fin n → ℝ) → ℝ) x = ∑ i, level1Coeff n f i * x i
  rw [show (level1Proj n f : (Fin n → ℝ) → ℝ) x
      = (⇑(∑ i : Fin n, (level1Coeff n f i) • coordL2 n i)) x from rfl, hx]
  exact Finset.sum_congr rfl fun i _ => hall' i

/-! ## Reading the coefficients as integrals -/

/-- `f̂(i) = ∫ xᵢ f(x) dγⁿ(x)`, which is `hermiteCoeff f (unitMultiIndex i)` for the underlying
function. -/
theorem level1Coeff_eq_integral (f : (Fin n → ℝ) →₂[gaussianPi n] ℝ) (i : Fin n) :
    level1Coeff n f i = ∫ x, x i * f x ∂(gaussianPi n) := by
  rw [level1Coeff, L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [coordL2_ae n i] with x hx
  rw [inner_real_eq_mul, hx]

end

end Gaussian
