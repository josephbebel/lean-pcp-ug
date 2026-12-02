import Mathlib

/-!
# Parallel/perpendicular decomposition and lifted operators on `ℝ^V ⊗ ℝ^W`

This file proves the linear algebra used in §4 of
Reingold–Vadhan–Wigderson ("Entropy waves, the zig-zag graph product, and new
constant-degree expanders"), over the reals on `EuclideanSpace ℝ (V × W)`, viewed as the space
`ℝ^V ⊗ ℝ^W` of functions on "clouds" `{v} × W`.  It defines the cloud marginal `Clouds`, the
splitting `x = parPart x + perpPart x` into the part constant on each cloud and the part
summing to zero on each cloud (with Pythagoras, `norm_sq_decomp`), the lifted operator
`liftB B = I_V ⊗ B` and its contraction on the perpendicular part, and permutation operators
`permOp`.  Nothing here uses `RotationGraph`; the zig-zag and tensor-product eigenvalue bounds
apply these lemmas.
-/

noncomputable section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace Expanders.ZigZag

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-! ### Basic inner-product / norm rewriting on Euclidean space -/

/-- Inner product on `EuclideanSpace ℝ V` as a plain finite sum of products. -/
theorem inner_eq_sum (x y : EuclideanSpace ℝ V) :
    (inner ℝ x y : ℝ) = ∑ v, x v * y v := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Squared norm on `EuclideanSpace ℝ V` as a plain finite sum of squares. -/
theorem norm_sq_eq_sum (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ v, x v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp [sq]

/-! ### Constructing Euclidean vectors from functions -/

/-- Build a Euclidean vector from a coordinate function. -/
def ofFun (f : V → ℝ) : EuclideanSpace ℝ V := (EuclideanSpace.equiv V ℝ).symm f

@[simp] theorem ofFun_apply (f : V → ℝ) (v : V) : ofFun f v = f v := rfl

/-! ### The cloud (parallel/perpendicular) decomposition

We work on `EuclideanSpace ℝ (V × W)`, viewed as `ℝ^V ⊗ ℝ^W`: the "clouds" are
indexed by `V`, and within cloud `v` we have a fiber in `ℝ^W`. -/

/-- The all-ones vector `𝟙_W ∈ ℝ^W`. -/
def fiberOnes : EuclideanSpace ℝ W := ofFun (fun _ => 1)

@[simp] theorem fiberOnes_apply (w : W) : (fiberOnes : EuclideanSpace ℝ W) w = 1 := rfl

/-- The fiber `x_v ∈ ℝ^W` of `x ∈ ℝ^{V×W}` over the cloud `v`: `(x_v) w = x (v, w)`. -/
def fiber (x : EuclideanSpace ℝ (V × W)) (v : V) : EuclideanSpace ℝ W :=
  ofFun (fun w => x (v, w))

@[simp] theorem fiber_apply (x : EuclideanSpace ℝ (V × W)) (v : V) (w : W) :
    fiber x v w = x (v, w) := rfl

/-- The cloud marginal (RVW §4): `(Clouds x) v = ∑_w x (v, w)`. -/
def Clouds (x : EuclideanSpace ℝ (V × W)) : EuclideanSpace ℝ V :=
  ofFun (fun v => ∑ w, x (v, w))

@[simp] theorem Clouds_apply (x : EuclideanSpace ℝ (V × W)) (v : V) :
    Clouds x v = ∑ w, x (v, w) := rfl

/-- The global parallel part `x^∥`: within each cloud, the average of the fiber times `𝟙_W`.
Equivalently `x^∥ = (Clouds x ⊗ 𝟙_W) / |W|` (paper §4). -/
def parPart (x : EuclideanSpace ℝ (V × W)) : EuclideanSpace ℝ (V × W) :=
  ofFun (fun p => (∑ w, x (p.1, w)) / (Fintype.card W))

@[simp] theorem parPart_apply (x : EuclideanSpace ℝ (V × W)) (p : V × W) :
    parPart x p = (∑ w, x (p.1, w)) / (Fintype.card W) := rfl

/-- The global perpendicular part `x^⊥ = x - x^∥`. -/
def perpPart (x : EuclideanSpace ℝ (V × W)) : EuclideanSpace ℝ (V × W) :=
  x - parPart x

@[simp] theorem perpPart_apply (x : EuclideanSpace ℝ (V × W)) (p : V × W) :
    perpPart x p = x p - (∑ w, x (p.1, w)) / (Fintype.card W) := by
  simp [perpPart]

/-! ### Per-fiber parallel/perp decomposition in `ℝ^W` -/

/-- The average of a fiber `y ∈ ℝ^W`. -/
def fiberAvg (y : EuclideanSpace ℝ W) : ℝ := (∑ w, y w) / (Fintype.card W)

/-- The parallel part of a fiber: `y^∥ = (avg y) • 𝟙_W`. -/
def fiberPar (y : EuclideanSpace ℝ W) : EuclideanSpace ℝ W := (fiberAvg y) • fiberOnes

/-- The perpendicular part of a fiber: `y^⊥ = y - y^∥`. -/
def fiberPerp (y : EuclideanSpace ℝ W) : EuclideanSpace ℝ W := y - fiberPar y

@[simp] theorem fiberPar_apply (y : EuclideanSpace ℝ W) (w : W) :
    fiberPar y w = fiberAvg y := by simp [fiberPar]

@[simp] theorem fiberPerp_apply (y : EuclideanSpace ℝ W) (w : W) :
    fiberPerp y w = y w - fiberAvg y := by simp [fiberPerp]

/-- The fiber decomposition `y = y^∥ + y^⊥`. -/
theorem fiber_add_decomp (y : EuclideanSpace ℝ W) : fiberPar y + fiberPerp y = y := by
  simp [fiberPerp]

/-- The sum of the entries of a perpendicular fiber is `0`. -/
theorem sum_fiberPerp (y : EuclideanSpace ℝ W) [Nonempty W] :
    ∑ w, fiberPerp y w = 0 := by
  simp only [fiberPerp_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [fiberAvg]
  have hW : (Fintype.card W : ℝ) ≠ 0 := by
    simp [Fintype.card_ne_zero]
  field_simp
  ring

/-- `𝟙_W` is orthogonal to any perpendicular fiber. -/
theorem inner_fiberOnes_fiberPerp (y : EuclideanSpace ℝ W) [Nonempty W] :
    (inner ℝ (fiberOnes : EuclideanSpace ℝ W) (fiberPerp y) : ℝ) = 0 := by
  rw [inner_eq_sum]
  simp only [fiberOnes_apply, one_mul]
  exact sum_fiberPerp y

/-- Per-fiber orthogonality: `⟪y^∥, y^⊥⟫ = 0`. -/
theorem inner_fiberPar_fiberPerp (y : EuclideanSpace ℝ W) [Nonempty W] :
    (inner ℝ (fiberPar y) (fiberPerp y) : ℝ) = 0 := by
  rw [fiberPar, inner_smul_left]
  simp [inner_fiberOnes_fiberPerp y]

/-- Per-fiber Pythagoras: `‖y‖² = ‖y^∥‖² + ‖y^⊥‖²`. -/
theorem fiber_norm_sq (y : EuclideanSpace ℝ W) [Nonempty W] :
    ‖y‖ ^ 2 = ‖fiberPar y‖ ^ 2 + ‖fiberPerp y‖ ^ 2 := by
  have h1 : (inner ℝ (fiberPar y) (fiberPerp y) : ℝ) = 0 := inner_fiberPar_fiberPerp y
  have h2 : (inner ℝ (fiberPerp y) (fiberPar y) : ℝ) = 0 := by
    rw [real_inner_comm]; exact h1
  have key : ‖fiberPar y + fiberPerp y‖ ^ 2 = ‖fiberPar y‖ ^ 2 + ‖fiberPerp y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_add_self,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1, h2]
    ring
  calc ‖y‖ ^ 2 = ‖fiberPar y + fiberPerp y‖ ^ 2 := by rw [fiber_add_decomp]
    _ = ‖fiberPar y‖ ^ 2 + ‖fiberPerp y‖ ^ 2 := key

/-! ### The tensor product and the `parPart = (Clouds x ⊗ 𝟙)/|W|` relation -/

/-- The (pure) tensor product `a ⊗ b ∈ ℝ^{V×W}` of `a ∈ ℝ^V` and `b ∈ ℝ^W`:
`(a ⊗ b)(v,w) = a v * b w`. -/
def tensorProd (a : EuclideanSpace ℝ V) (b : EuclideanSpace ℝ W) :
    EuclideanSpace ℝ (V × W) :=
  ofFun (fun p => a p.1 * b p.2)

@[simp] theorem tensorProd_apply (a : EuclideanSpace ℝ V) (b : EuclideanSpace ℝ W)
    (p : V × W) : tensorProd a b p = a p.1 * b p.2 := rfl

/-- The paper's relation (§4): `x^∥ = (Clouds x ⊗ 𝟙_W) / |W|`. -/
theorem parPart_eq_clouds_tensor (x : EuclideanSpace ℝ (V × W)) :
    parPart x = (Fintype.card W : ℝ)⁻¹ • tensorProd (Clouds x) (fiberOnes : EuclideanSpace ℝ W) := by
  ext p
  simp [div_eq_inv_mul]

/-! ### Assembling the global decomposition from the per-cloud fibers -/

/-- The global inner product over `V × W` splits as a sum of per-fiber inner products. -/
theorem inner_eq_sum_fiber (x z : EuclideanSpace ℝ (V × W)) :
    (inner ℝ x z : ℝ) = ∑ v, (inner ℝ (fiber x v) (fiber z v) : ℝ) := by
  rw [inner_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro v _
  simp [inner_eq_sum]

/-- The global squared norm splits as a sum of per-fiber squared norms. -/
theorem norm_sq_eq_sum_fiber (x : EuclideanSpace ℝ (V × W)) :
    ‖x‖ ^ 2 = ∑ v, ‖fiber x v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fiber]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [real_inner_self_eq_norm_sq]

/-- The fiber of the parallel part is the per-fiber parallel part. -/
theorem fiber_parPart (x : EuclideanSpace ℝ (V × W)) (v : V) :
    fiber (parPart x) v = fiberPar (fiber x v) := by
  ext w
  simp [fiberAvg]

/-- The fiber of the perpendicular part is the per-fiber perpendicular part. -/
theorem fiber_perpPart (x : EuclideanSpace ℝ (V × W)) (v : V) :
    fiber (perpPart x) v = fiberPerp (fiber x v) := by
  ext w
  simp [fiberPerp, fiberAvg]

/-- The global decomposition `x = x^∥ + x^⊥`. -/
theorem add_decomp (x : EuclideanSpace ℝ (V × W)) : parPart x + perpPart x = x := by
  simp [perpPart]

/-- Global orthogonality of the parallel and perpendicular parts: `⟪x^∥, x^⊥⟫ = 0`. -/
theorem inner_parPart_perpPart (x : EuclideanSpace ℝ (V × W)) [Nonempty W] :
    (inner ℝ (parPart x) (perpPart x) : ℝ) = 0 := by
  rw [inner_eq_sum_fiber]
  refine Finset.sum_eq_zero ?_
  intro v _
  rw [fiber_parPart, fiber_perpPart]
  exact inner_fiberPar_fiberPerp (fiber x v)

/-- Global Pythagoras: `‖x‖² = ‖x^∥‖² + ‖x^⊥‖²`. -/
theorem norm_sq_decomp (x : EuclideanSpace ℝ (V × W)) [Nonempty W] :
    ‖x‖ ^ 2 = ‖parPart x‖ ^ 2 + ‖perpPart x‖ ^ 2 := by
  have h1 : (inner ℝ (parPart x) (perpPart x) : ℝ) = 0 := inner_parPart_perpPart x
  have h2 : (inner ℝ (perpPart x) (parPart x) : ℝ) = 0 := by rw [real_inner_comm]; exact h1
  have key : ‖parPart x + perpPart x‖ ^ 2 = ‖parPart x‖ ^ 2 + ‖perpPart x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_add_self,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1, h2]
    ring
  calc ‖x‖ ^ 2 = ‖parPart x + perpPart x‖ ^ 2 := by rw [add_decomp]
    _ = ‖parPart x‖ ^ 2 + ‖perpPart x‖ ^ 2 := key

/-- `perpPart x` is always orthogonal to the global all-ones vector `𝟙_{V×W}`
(each fiber of `perpPart x` sums to zero). -/
theorem inner_fiberOnes_perpPart (x : EuclideanSpace ℝ (V × W)) [Nonempty W] :
    (inner ℝ (fiberOnes : EuclideanSpace ℝ (V × W)) (perpPart x) : ℝ) = 0 := by
  rw [inner_eq_sum_fiber]
  refine Finset.sum_eq_zero ?_
  intro v _
  have hfib : fiber (fiberOnes : EuclideanSpace ℝ (V × W)) v = (fiberOnes : EuclideanSpace ℝ W) := by
    ext w; simp
  rw [hfib, fiber_perpPart]
  exact inner_fiberOnes_fiberPerp (fiber x v)

/-- The cloud marginal `Clouds x` is orthogonal to `𝟙_V` whenever `x ⊥ 𝟙_{V×W}`. -/
theorem inner_fiberOnes_clouds (x : EuclideanSpace ℝ (V × W))
    (hx : (inner ℝ (fiberOnes : EuclideanSpace ℝ (V × W)) x : ℝ) = 0) :
    (inner ℝ (fiberOnes : EuclideanSpace ℝ V) (Clouds x) : ℝ) = 0 := by
  rw [inner_eq_sum] at hx ⊢
  simp only [Clouds_apply, fiberOnes_apply, one_mul] at hx ⊢
  rw [← hx, Fintype.sum_prod_type]

/-! ### The `I_V ⊗ B` operator and its contraction properties

Given a linear operator `B` on `ℝ^W`, the lifted operator `liftB B = I_V ⊗ B`
acts within each cloud: `(liftB B x)_v = B (x_v)`. -/

/-- The lifted operator `I_V ⊗ B`: it applies `B` to each fiber.  Built as a linear map. -/
def liftB (B : EuclideanSpace ℝ W →ₗ[ℝ] EuclideanSpace ℝ W) :
    EuclideanSpace ℝ (V × W) →ₗ[ℝ] EuclideanSpace ℝ (V × W) where
  toFun x := ofFun (fun p => B (fiber x p.1) p.2)
  map_add' x y := by
    ext p
    have : fiber (x + y) p.1 = fiber x p.1 + fiber y p.1 := by ext w; simp
    simp [this]
  map_smul' c x := by
    ext p
    have : fiber (c • x) p.1 = c • fiber x p.1 := by ext w; simp
    simp [this]

@[simp] theorem liftB_apply (B : EuclideanSpace ℝ W →ₗ[ℝ] EuclideanSpace ℝ W)
    (x : EuclideanSpace ℝ (V × W)) (p : V × W) :
    liftB B x p = B (fiber x p.1) p.2 := rfl

/-- The fiber of `liftB B x` over cloud `v` is `B` applied to the fiber of `x`. -/
theorem fiber_liftB (B : EuclideanSpace ℝ W →ₗ[ℝ] EuclideanSpace ℝ W)
    (x : EuclideanSpace ℝ (V × W)) (v : V) :
    fiber (liftB (V := V) B x) v = B (fiber x v) := by
  ext w; simp

/-- `liftB B` is self-adjoint whenever `B` is. -/
theorem liftB_isSymmetric (B : EuclideanSpace ℝ W →ₗ[ℝ] EuclideanSpace ℝ W)
    (hB : B.IsSymmetric) : (liftB (V := V) B).IsSymmetric := by
  intro x y
  rw [inner_eq_sum_fiber, inner_eq_sum_fiber]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [fiber_liftB, fiber_liftB]
  exact hB (fiber x v) (fiber y v)

/-- `liftB B` fixes the parallel part, provided `B 𝟙_W = 𝟙_W` (since each parallel fiber
is a multiple of `𝟙_W`). -/
theorem liftB_parPart (B : EuclideanSpace ℝ W →ₗ[ℝ] EuclideanSpace ℝ W)
    (hB : B fiberOnes = fiberOnes) (x : EuclideanSpace ℝ (V × W)) :
    liftB (V := V) B (parPart x) = parPart x := by
  apply (EuclideanSpace.equiv (V × W) ℝ).injective
  funext p
  have hfib : fiber (parPart x) p.1 = (fiberAvg (fiber x p.1)) • fiberOnes := by
    rw [fiber_parPart]; rfl
  show (liftB (V := V) B (parPart x)) p = (parPart x) p
  rw [liftB_apply, hfib, map_smul, hB]
  simp [fiberAvg]

/-- The lifted operator contracts the perpendicular part: if `B` contracts every fiber
that is orthogonal to `𝟙_W` by a factor `μ ≥ 0`, then `‖liftB B x^⊥‖ ≤ μ ‖x^⊥‖`. -/
theorem liftB_perpPart_norm_le (B : EuclideanSpace ℝ W →ₗ[ℝ] EuclideanSpace ℝ W)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hcontract : ∀ y : EuclideanSpace ℝ W,
      (inner ℝ (fiberOnes : EuclideanSpace ℝ W) y : ℝ) = 0 → ‖B y‖ ≤ μ * ‖y‖)
    (x : EuclideanSpace ℝ (V × W)) [Nonempty W] :
    ‖liftB (V := V) B (perpPart x)‖ ≤ μ * ‖perpPart x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : (0:ℝ) ≤ μ * ‖perpPart x‖)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, norm_sq_eq_sum_fiber, norm_sq_eq_sum_fiber, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro v _
  rw [fiber_liftB]
  have hperp : (inner ℝ (fiberOnes : EuclideanSpace ℝ W) (fiber (perpPart x) v) : ℝ) = 0 := by
    rw [fiber_perpPart]; exact inner_fiberOnes_fiberPerp (fiber x v)
  have hbound := hcontract (fiber (perpPart x) v) hperp
  have hsq : ‖B (fiber (perpPart x) v)‖ ^ 2 ≤ (μ * ‖fiber (perpPart x) v‖) ^ 2 := by
    apply sq_le_sq'
    · nlinarith [norm_nonneg (B (fiber (perpPart x) v)), mul_nonneg hμ (norm_nonneg (fiber (perpPart x) v))]
    · exact hbound
  calc ‖B (fiber (perpPart x) v)‖ ^ 2 ≤ (μ * ‖fiber (perpPart x) v‖) ^ 2 := hsq
    _ = μ ^ 2 * ‖fiber (perpPart x) v‖ ^ 2 := by ring

/-! ### Permutation operators (the operator `Ã` of RVW §4)

For a permutation `σ` of the index set, the permutation operator `P_σ x = x ∘ σ`
preserves norms; if `σ` is an involution it is self-adjoint.  Stated for a general
finite index type `ι` (instantiated at `V × W` in the application). -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The permutation operator `P_σ` on `ℝ^ι`: `(P_σ x) p = x (σ p)`. Built as a linear map. -/
def permOp (σ : ι ≃ ι) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := ofFun (fun p => x (σ p))
  map_add' x y := by ext p; simp
  map_smul' c x := by ext p; simp

@[simp] theorem permOp_apply (σ : ι ≃ ι) (x : EuclideanSpace ℝ ι) (p : ι) :
    permOp σ x p = x (σ p) := rfl

/-- The permutation operator is norm-preserving: `‖P_σ x‖ = ‖x‖`. -/
theorem permOp_norm (σ : ι ≃ ι) (x : EuclideanSpace ℝ ι) :
    ‖permOp σ x‖ = ‖x‖ := by
  have h : ‖permOp σ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    simp only [permOp_apply]
    exact Equiv.sum_comp σ (fun p => x p ^ 2)
  have hnn1 : (0:ℝ) ≤ ‖permOp σ x‖ := norm_nonneg _
  have hnn2 : (0:ℝ) ≤ ‖x‖ := norm_nonneg _
  nlinarith [h, hnn1, hnn2]

/-- The adjoint pairing of a permutation operator: `⟪P_σ x, y⟫ = ⟪x, P_{σ⁻¹} y⟫`. -/
theorem inner_permOp (σ : ι ≃ ι) (x y : EuclideanSpace ℝ ι) :
    (inner ℝ (permOp σ x) y : ℝ) = (inner ℝ x (permOp σ.symm y) : ℝ) := by
  rw [inner_eq_sum, inner_eq_sum]
  simp only [permOp_apply]
  rw [← Equiv.sum_comp σ.symm (fun p => x (σ p) * y p)]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [Equiv.apply_symm_apply]

/-- For an involution `σ`, the permutation operator is self-adjoint:
`⟪P_σ x, y⟫ = ⟪x, P_σ y⟫`. -/
theorem permOp_isSymmetric (σ : ι ≃ ι) (hσ : Function.Involutive σ) :
    (permOp σ).IsSymmetric := by
  intro x y
  rw [inner_permOp]
  have : σ.symm = σ := by
    ext p
    exact (hσ.injective (by rw [hσ p]; simp [Equiv.apply_symm_apply]))
  rw [this]

end Expanders.ZigZag

