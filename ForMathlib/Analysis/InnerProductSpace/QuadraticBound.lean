import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Lower bounds from a quadratic annihilating polynomial

If a symmetric operator satisfies the polynomial with roots `a < b`
at a vector, then its quadratic form on that vector is at least
`a` times the squared norm. The same conclusion holds modulo an
invariant subspace when the vector is orthogonal to that subspace.
-/

open scoped InnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem IsSymmetric.mem_orthogonal_of_invariant {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {S : Submodule ℝ E} (hS : ∀ x ∈ S, T x ∈ S)
    {x : E} (hx : x ∈ Sᗮ) : T x ∈ Sᗮ := by
  rw [Submodule.mem_orthogonal'] at hx ⊢
  intro y hy
  rw [hT]
  exact hx _ (hS _ hy)

theorem IsSymmetric.starProjection_apply_comm_of_invariant {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {S : Submodule ℝ E} [S.HasOrthogonalProjection]
    (hS : ∀ x ∈ S, T x ∈ S) (x : E) :
    S.starProjection (T x) = T (S.starProjection x) := by
  apply S.eq_starProjection_of_mem_orthogonal
  · exact hS _ (S.starProjection_apply_mem x)
  · rw [← map_sub T]
    exact hT.mem_orthogonal_of_invariant hS (S.sub_starProjection_mem_orthogonal x)

/-- On the orthogonal complement of the invariant subspace, an
annihilating polynomial modulo that subspace vanishes exactly. -/
theorem IsSymmetric.eq_smul_shift_of_quadratic_mem {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {S : Submodule ℝ E} (hS : ∀ z ∈ S, T z ∈ S)
    {x : E} (hx : x ∈ Sᗮ) {a b : ℝ}
    (hpoly : T (T x - a • x) - b • (T x - a • x) ∈ S) :
    T (T x - a • x) = b • (T x - a • x) := by
  let y := T x - a • x
  have hy : y ∈ Sᗮ :=
    Sᗮ.sub_mem (hT.mem_orthogonal_of_invariant hS hx) (Sᗮ.smul_mem a hx)
  have horth : T y - b • y ∈ Sᗮ :=
    Sᗮ.sub_mem (hT.mem_orthogonal_of_invariant hS hy) (Sᗮ.smul_mem b hy)
  have hzero : T y - b • y = 0 := by
    have h := (Submodule.mem_orthogonal' S _).1 horth _ hpoly
    exact inner_self_eq_zero.1 h
  exact sub_eq_zero.1 hzero

/-- A quadratic polynomial with distinct real roots gives a lower bound
on the symmetric quadratic form, including on an invariant quotient. -/
theorem IsSymmetric.mul_inner_self_le_of_quadratic_mem {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {S : Submodule ℝ E} (hS : ∀ z ∈ S, T z ∈ S)
    {x : E} (hx : x ∈ Sᗮ) {a b : ℝ} (hab : a < b)
    (hpoly : T (T x - a • x) - b • (T x - a • x) ∈ S) :
    a * ⟪x, x⟫_ℝ ≤ ⟪x, T x⟫_ℝ := by
  let y := T x - a • x
  have heig : T y = b • y := hT.eq_smul_shift_of_quadratic_mem hS hx hpoly
  have hnorm : ⟪y, y⟫_ℝ = (b - a) * ⟪x, y⟫_ℝ := by
    change ⟪T x - a • x, y⟫_ℝ = _
    rw [inner_sub_left, hT, heig, real_inner_smul_right, real_inner_smul_left, sub_mul]
  have hnonneg : 0 ≤ ⟪x, y⟫_ℝ :=
    nonneg_of_mul_nonneg_right (hnorm ▸ real_inner_self_nonneg) (sub_pos.2 hab)
  change 0 ≤ ⟪x, T x - a • x⟫_ℝ at hnonneg
  rwa [inner_sub_right, real_inner_smul_right, sub_nonneg] at hnonneg

end LinearMap
