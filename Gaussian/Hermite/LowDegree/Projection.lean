import Gaussian.Hermite.Expansion.Parseval
import Gaussian.Hermite.Multi.L2
import Gaussian.Hermite.Multi.Index
open Finset

/-!
# Low-degree projection of Hermite expansions

This file defines the projection of `L²(γⁿ)` onto Hermite polynomials of degree `≤ d` and proves
its basic properties:

* `lowDegreeMultiIndexFinset n d`, the finite set of multi-indices `α : Fin n → ℕ` with
  `multiDegree α ≤ d`;
* `lowDegreeProjL2 d`, the projection `F ↦ ∑_{|α| ≤ d} ⟪H_α, F⟫ H_α` in the orthonormal basis
  `hermiteL2`, with its coefficients, idempotence and norm;
* `lowDegreeDiagL2 ρ d`, the truncated noise operator `F ↦ ∑_{|α| ≤ d} ρ^{|α|} ⟪H_α, F⟫ H_α`, and
  the bound `ρ^{2d} ‖proj F‖² ≤ ‖lowDegreeDiagL2 ρ d F‖²` for `0 ≤ ρ ≤ 1`;
* the decomposition of `f ∈ L²(γⁿ)` into the orthogonal parts `lowDegreeTruncL2` and
  `highDegreePartL2`, and the resulting Pythagorean identity.
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-! ## Multi-index finsets of bounded degree -/

/-- The coordinatewise coercion `(Fin n → Fin (d+1)) ↪ (Fin n → ℕ)`. -/
def boundedMultiIndexEmbedding (n d : ℕ) : (Fin n → Fin (d + 1)) ↪ (Fin n → ℕ) where
  toFun f := fun i => (f i : ℕ)
  inj' := by
    intro f g h
    funext i
    apply Fin.ext
    have := congrArg (fun t => t i) h
    simpa using this

/-- All multi-indices whose coordinates are at most `d`. -/
def boundedMultiIndexFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.univ : Finset (Fin n → Fin (d + 1))).map (boundedMultiIndexEmbedding n d)

/-- The finset of all multi-indices `α` with `multiDegree α ≤ d`. -/
def lowDegreeMultiIndexFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  (boundedMultiIndexFinset n d).filter (fun α => multiDegree (n := n) α ≤ d)

/-- The orthogonal projection of `L²(γⁿ)` onto Hermite degree `≤ d`:
`F ↦ ∑_{|α| ≤ d} ⟪H_α, F⟫ H_α`. -/
noncomputable def lowDegreeProjL2 (d : ℕ) :
    ((Fin n → ℝ) →₂[μg] ℝ) →ₗ[ℝ] ((Fin n → ℝ) →₂[μg] ℝ) where
  toFun F :=
    ∑ α ∈ lowDegreeMultiIndexFinset n d, (⟪hermiteL2 (n := n) α, F⟫_ℝ) • hermiteL2 (n := n) α
  map_add' F G := by
    classical
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c F := by
    classical
    -- Factor out the scalar using `Finset.smul_sum` and simplify the coefficients.
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro α hα
    simp only [inner_smul_right, ringHom_apply, smul_smul]

/-! ## Coefficients and norm of the low-degree projection -/

lemma multiDegree_le_of_mem_lowDegreeMultiIndexFinset {d : ℕ} {α : Fin n → ℕ}
    (hα : α ∈ lowDegreeMultiIndexFinset n d) : multiDegree (n := n) α ≤ d := by
  simpa [lowDegreeMultiIndexFinset] using (Finset.mem_filter.mp hα).2

lemma mem_lowDegreeMultiIndexFinset_of_multiDegree_le {d : ℕ} {α : Fin n → ℕ}
    (hα : multiDegree (n := n) α ≤ d) : α ∈ lowDegreeMultiIndexFinset n d := by
  classical
  have hcoord : ∀ i : Fin n, α i ≤ d := by
    intro i
    have hi : α i ≤ multiDegree (n := n) α := by
      unfold multiDegree
      -- `α i` is one term in the sum defining `multiDegree`.
      simpa using
        (Finset.single_le_sum (s := (Finset.univ : Finset (Fin n))) (a := i)
          (f := fun j : Fin n => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact hi.trans hα
  let f : Fin n → Fin (d + 1) := fun i => ⟨α i, Nat.lt_succ_of_le (hcoord i)⟩
  have hmem_bounded : α ∈ boundedMultiIndexFinset n d := by
    refine Finset.mem_map.2 ?_
    refine ⟨f, Finset.mem_univ _, ?_⟩
    ext i
    rfl
  exact by
    simp only [lowDegreeMultiIndexFinset, Finset.mem_filter, hmem_bounded, hα, and_self]

lemma inner_hermiteL2_lowDegreeProjL2 (d : ℕ) (F : (Fin n → ℝ) →₂[μg] ℝ) (β : Fin n → ℕ) :
    ⟪hermiteL2 (n := n) β, lowDegreeProjL2 d F⟫_ℝ =
      if multiDegree (n := n) β ≤ d then ⟪hermiteL2 (n := n) β, F⟫_ℝ else 0 := by
  classical
  set s : Finset (Fin n → ℕ) := lowDegreeMultiIndexFinset n d
  have hv : Orthonormal ℝ (hermiteL2 (n := n)) := hermiteL2_orthonormal (n := n)
  by_cases hdeg : multiDegree (n := n) β ≤ d
  · have hmem : β ∈ s := by
      simpa [s] using mem_lowDegreeMultiIndexFinset_of_multiDegree_le (n := n) (d := d) hdeg
    -- Coefficient-picking for orthonormal sums.
    simpa [lowDegreeProjL2, s, hdeg] using
      (hv.inner_right_sum (l := fun α => ⟪hermiteL2 (n := n) α, F⟫_ℝ) (s := s) (i := β) hmem)
  · have hnotmem : β ∉ s := by
      intro hmem
      have : multiDegree (n := n) β ≤ d :=
        multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) (α := β)
          (by simpa [s] using hmem)
      exact hdeg this
    have hvite := (orthonormal_iff_ite (𝕜 := ℝ) (v := hermiteL2 (n := n))).1 hv
    have hinner_basis : ∀ α ∈ s, ⟪hermiteL2 (n := n) β, hermiteL2 (n := n) α⟫_ℝ = 0 := by
      intro α hα
      have hne : β ≠ α := by
        intro hEq
        subst hEq
        exact hnotmem hα
      simp only [hvite, hne, ↓reduceIte]
    -- Expand the inner product and kill every term using `β ∉ s`.
    have :
        ⟪hermiteL2 (n := n) β, lowDegreeProjL2 (n := n) d F⟫_ℝ = 0 := by
      calc
        ⟪hermiteL2 (n := n) β, lowDegreeProjL2 (n := n) d F⟫_ℝ =
            ∑ α ∈ s,
              ⟪hermiteL2 (n := n) β,
                (⟪hermiteL2 (n := n) α, F⟫_ℝ) • hermiteL2 (n := n) α⟫_ℝ := by
              simp only [lowDegreeProjL2, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, s]
        _ = ∑ α ∈ s, (⟪hermiteL2 (n := n) α, F⟫_ℝ) * ⟪hermiteL2 (n := n) β, hermiteL2 (n := n) α⟫_ℝ := by
              simp only [inner_smul_right]
        _ = 0 := by
              refine Finset.sum_eq_zero ?_
              intro α hα
              simp only [hinner_basis α hα, mul_zero]
    simpa only [hdeg, ↓reduceIte] using this

lemma lowDegreeProjL2_idem (d : ℕ) (F : (Fin n → ℝ) →₂[μg] ℝ) :
    lowDegreeProjL2 d (lowDegreeProjL2 d F) = lowDegreeProjL2 d F := by
  classical
  set s : Finset (Fin n → ℕ) := lowDegreeMultiIndexFinset n d
  have hv : Orthonormal ℝ (hermiteL2 (n := n)) := hermiteL2_orthonormal (n := n)
  have hdeg : ∀ α ∈ s, multiDegree (n := n) α ≤ d := by
    intro α hα
    exact
      multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) (α := α)
        (by simpa only [s] using hα)
  -- Expand both sides as a sum over the same index set, then rewrite the coefficients.
  simp only [lowDegreeProjL2, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl ?_
  intro α hα
  have hαs : α ∈ s := by simpa [s] using hα
  have hcoeff :
      ⟪hermiteL2 (n := n) α, lowDegreeProjL2 (n := n) d F⟫_ℝ = ⟪hermiteL2 (n := n) α, F⟫_ℝ := by
    simp only [inner_hermiteL2_lowDegreeProjL2, hdeg α hα, ↓reduceIte]
  have hvite := (orthonormal_iff_ite (𝕜 := ℝ) (v := hermiteL2 (n := n))).1 hv
  have hproj_basis :
      (∑ α_1 ∈ s,
          ⟪hermiteL2 (n := n) α_1, hermiteL2 (n := n) α⟫_ℝ • hermiteL2 (n := n) α_1) =
        hermiteL2 (n := n) α := by
    simp only [hvite, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', hαs, ↓reduceIte]
  -- The remaining sum is exactly the projection of `hermiteL2 α`, which is unchanged since `α ∈ s`.
  have hproj_basis' :
      (∑ α_1 ∈ lowDegreeMultiIndexFinset n d,
          ⟪hermiteL2 (n := n) α_1, hermiteL2 (n := n) α⟫_ℝ • hermiteL2 (n := n) α_1) =
        hermiteL2 (n := n) α := by
    simpa only using hproj_basis
  simp only [hproj_basis']

/-- The truncated noise operator on `L²(γⁿ)`: `F ↦ ∑_{|α| ≤ d} ρ^{|α|} ⟪H_α, F⟫ H_α`, a
finite-rank linear map. -/
noncomputable def lowDegreeDiagL2 (ρ : ℝ) (d : ℕ) :
    ((Fin n → ℝ) →₂[μg] ℝ) →ₗ[ℝ] ((Fin n → ℝ) →₂[μg] ℝ) where
  toFun F :=
    ∑ α ∈ lowDegreeMultiIndexFinset n d,
      (ρ ^ (multiDegree (n := n) α) * ⟪hermiteL2 (n := n) α, F⟫_ℝ) • hermiteL2 (n := n) α
  map_add' F G := by
    classical
    simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c F := by
    classical
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro α hα
    -- The coefficient is linear in `F`, then `smul_smul` combines the scalars.
    simp only [inner_smul_right, mul_left_comm, ringHom_apply, smul_smul]

lemma norm_sq_lowDegreeDiagL2 (ρ : ℝ) (d : ℕ) (F : (Fin n → ℝ) →₂[μg] ℝ) :
    ‖lowDegreeDiagL2 ρ d F‖ ^ 2 =
      ∑ α ∈ lowDegreeMultiIndexFinset n d,
        (ρ ^ (multiDegree (n := n) α) * ⟪hermiteL2 (n := n) α, F⟫_ℝ) ^ 2 := by
  classical
  set s : Finset (Fin n → ℕ) := lowDegreeMultiIndexFinset n d
  have hv : Orthonormal ℝ (hermiteL2 (n := n)) := hermiteL2_orthonormal (n := n)
  -- `‖x‖^2 = ⟪x, x⟫_ℝ`, then evaluate the inner product using orthonormality.
  rw [(real_inner_self_eq_norm_sq (x := lowDegreeDiagL2 (n := n) ρ d F)).symm]
  simpa only [lowDegreeDiagL2, LinearMap.coe_mk, AddHom.coe_mk, inner_self_eq_norm_sq_to_K,
    ringHom_apply, pow_two, mul_left_comm, mul_comm] using
    (hv.inner_sum (l₁ := fun α => ρ ^ (multiDegree (n := n) α) * ⟪hermiteL2 (n := n) α, F⟫_ℝ) (l₂ :=
      fun α => ρ ^ (multiDegree (n := n) α) * ⟪hermiteL2 (n := n) α, F⟫_ℝ) s)

lemma norm_sq_lowDegreeProjL2 (d : ℕ) (F : (Fin n → ℝ) →₂[μg] ℝ) :
    ‖lowDegreeProjL2 d F‖ ^ 2 =
      ∑ α ∈ lowDegreeMultiIndexFinset n d, (⟪hermiteL2 (n := n) α, F⟫_ℝ) ^ 2 := by
  classical
  set s : Finset (Fin n → ℕ) := lowDegreeMultiIndexFinset n d
  have hv : Orthonormal ℝ (hermiteL2 (n := n)) := hermiteL2_orthonormal (n := n)
  rw [(real_inner_self_eq_norm_sq (x := lowDegreeProjL2 (n := n) d F)).symm]
  simpa only [lowDegreeProjL2, LinearMap.coe_mk, AddHom.coe_mk, inner_self_eq_norm_sq_to_K,
    ringHom_apply, pow_two] using
    (hv.inner_sum (l₁ := fun α => ⟪hermiteL2 (n := n) α, F⟫_ℝ) (l₂ := fun α =>
      ⟪hermiteL2 (n := n) α, F⟫_ℝ) s)

/-- For `0 ≤ ρ ≤ 1`, `ρ^{2d} ‖proj_{≤d} F‖² ≤ ‖lowDegreeDiagL2 ρ d F‖²`. -/
lemma lowDegreeProjL2_diag_lower (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (d : ℕ)
    (F : (Fin n → ℝ) →₂[μg] ℝ) :
    ρ ^ (2 * d) * ‖lowDegreeProjL2 d F‖ ^ 2 ≤ ‖lowDegreeDiagL2 ρ d F‖ ^ 2 := by
  classical
  -- Reduce to the coefficient sums and compare termwise using `|α| ≤ d`.
  rw [norm_sq_lowDegreeProjL2 (n := n) (d := d) F, norm_sq_lowDegreeDiagL2 (n := n) (ρ := ρ) (d := d) F]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α hα
  have hdeg :
      multiDegree (n := n) α ≤ d :=
    multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) (α := α) hα
  have hpow : ρ ^ (2 * d) ≤ ρ ^ (2 * multiDegree (n := n) α) := by
    apply pow_le_pow_of_le_one hρ0 hρ1
    nlinarith [hdeg]
  -- Rewrite the RHS term as `ρ^(2|α|) * (inner)^2` and compare.
  have : (ρ ^ (multiDegree (n := n) α) * ⟪hermiteL2 (n := n) α, F⟫_ℝ) ^ 2 =
      ρ ^ (2 * multiDegree (n := n) α) * (⟪hermiteL2 (n := n) α, F⟫_ℝ) ^ 2 := by
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

lemma lowDegreeProjL2_le_inv_mul_diag (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (d : ℕ)
    (F : (Fin n → ℝ) →₂[μg] ℝ) :
    ‖lowDegreeProjL2 d F‖ ^ 2 ≤ (ρ ^ (2 * d))⁻¹ * ‖lowDegreeDiagL2 ρ d F‖ ^ 2 := by
  have hρ0 : 0 ≤ ρ := le_of_lt hρ
  have hpos : 0 < ρ ^ (2 * d) := pow_pos hρ _
  have hlower := lowDegreeProjL2_diag_lower (n := n) (ρ := ρ) (d := d) (F := F) hρ0 hρ1
  have hinvpos : 0 < (ρ ^ (2 * d))⁻¹ := inv_pos.mpr hpos
  -- Multiply both sides of `hlower` by the positive inverse.
  calc
    ‖lowDegreeProjL2 (n := n) d F‖ ^ 2 =
        (ρ ^ (2 * d))⁻¹ * (ρ ^ (2 * d) * ‖lowDegreeProjL2 (n := n) d F‖ ^ 2) := by
          field_simp [ne_of_gt hpos]
    _ ≤ (ρ ^ (2 * d))⁻¹ * ‖lowDegreeDiagL2 (n := n) ρ d F‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_left hlower (le_of_lt hinvpos)

/-! ## Low-degree truncation in `L²(γⁿ)` -/

/-- The low-degree part `proj_{≤d} f` of `f ∈ L²(γⁿ)`, as an element of `L²(γⁿ)`. -/
noncomputable def lowDegreeTruncL2 (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    (Fin n → ℝ) →₂[μg] ℝ :=
  lowDegreeProjL2 d (hf.toLp f)

lemma lowDegreeTruncL2_def (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    lowDegreeTruncL2 (n := n) d f hf =
      ∑ α ∈ lowDegreeMultiIndexFinset n d,
        (⟪hermiteL2 (n := n) α, hf.toLp f⟫_ℝ) • hermiteL2 (n := n) α := by
  simp [lowDegreeTruncL2, lowDegreeProjL2]

/-- The high-degree part `f - proj_{≤d} f` of `f ∈ L²(γⁿ)`. -/
noncomputable def highDegreePartL2 (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    (Fin n → ℝ) →₂[μg] ℝ :=
  hf.toLp f - lowDegreeTruncL2 (n := n) d f hf

lemma toLp_eq_lowDegreeTruncL2_add_highDegreePartL2 (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 μg) :
    hf.toLp f = lowDegreeTruncL2 (n := n) d f hf + highDegreePartL2 (n := n) d f hf := by
  simp only [highDegreePartL2, sub_eq_add_neg, add_comm, add_neg_cancel_left]

lemma inner_hermiteL2_lowDegreeTruncL2 (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg)
    (β : Fin n → ℕ) :
    ⟪hermiteL2 (n := n) β, lowDegreeTruncL2 (n := n) d f hf⟫_ℝ =
      if multiDegree (n := n) β ≤ d then ⟪hermiteL2 (n := n) β, hf.toLp f⟫_ℝ else 0 := by
  simpa only [lowDegreeTruncL2] using
    (inner_hermiteL2_lowDegreeProjL2 (n := n) (d := d) (F := hf.toLp f) β)

lemma inner_hermiteL2_highDegreePartL2_of_multiDegree_le (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 μg) {β : Fin n → ℕ} (hβ : multiDegree (n := n) β ≤ d) :
    ⟪hermiteL2 (n := n) β, highDegreePartL2 (n := n) d f hf⟫_ℝ = 0 := by
  have htrunc := inner_hermiteL2_lowDegreeTruncL2 (n := n) (d := d) f hf β
  unfold highDegreePartL2
  -- `⟪Hβ, f - trunc⟫ = ⟪Hβ, f⟫ - ⟪Hβ, trunc⟫`.
  simp only [inner_sub_right, htrunc, hβ, ↓reduceIte, sub_self]

lemma inner_lowDegreeTruncL2_highDegreePartL2 (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    ⟪lowDegreeTruncL2 (n := n) d f hf, highDegreePartL2 (n := n) d f hf⟫_ℝ = 0 := by
  classical
  set s : Finset (Fin n → ℕ) := lowDegreeMultiIndexFinset n d
  -- Each basis element of degree `≤ d` is orthogonal to the high-degree part.
  have hdeg : ∀ α ∈ s, multiDegree (n := n) α ≤ d := by
    intro α hα
    exact multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) (α := α) (by simpa [s] using hα)
  have hinner0 :
      ∀ α ∈ s, ⟪hermiteL2 (n := n) α, highDegreePartL2 (n := n) d f hf⟫_ℝ = 0 := by
    intro α hα
    exact inner_hermiteL2_highDegreePartL2_of_multiDegree_le (n := n) (d := d) f hf (hdeg α hα)
  -- Expand the inner product and kill each term using `hinner0`.
  calc
    ⟪lowDegreeTruncL2 (n := n) d f hf, highDegreePartL2 (n := n) d f hf⟫_ℝ =
        ∑ α ∈ s,
          ⟪(⟪hermiteL2 (n := n) α, hf.toLp f⟫_ℝ) • hermiteL2 (n := n) α,
            highDegreePartL2 (n := n) d f hf⟫_ℝ := by
          simp only [lowDegreeTruncL2, lowDegreeProjL2, LinearMap.coe_mk, AddHom.coe_mk, sum_inner,
            s]
    _ = 0 := by
          refine Finset.sum_eq_zero ?_
          intro α hα
          simp only [inner_smul_left, ringHom_apply, hinner0 α (by simpa [s] using hα), mul_zero]

/-! ## Norm identities -/

lemma norm_sq_lowDegreeTruncL2 (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    ‖lowDegreeTruncL2 (n := n) d f hf‖ ^ 2 =
      ∑ α ∈ lowDegreeMultiIndexFinset n d, (⟪hermiteL2 (n := n) α, hf.toLp f⟫_ℝ) ^ 2 := by
  simpa only [lowDegreeTruncL2] using (norm_sq_lowDegreeProjL2 (n := n) (d := d) (F := hf.toLp f))

/-- Pythagoras for the degree split: `‖f‖² = ‖proj_{≤d} f‖² + ‖f - proj_{≤d} f‖²`. -/
lemma norm_sq_toLp_eq_add_norm_sq_lowDegreeTruncL2_add_highDegreePartL2
    (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    ‖hf.toLp f‖ ^ 2 =
      ‖lowDegreeTruncL2 (n := n) d f hf‖ ^ 2 + ‖highDegreePartL2 (n := n) d f hf‖ ^ 2 := by
  have hdecomp := toLp_eq_lowDegreeTruncL2_add_highDegreePartL2 (n := n) d f hf
  have horth := inner_lowDegreeTruncL2_highDegreePartL2 (n := n) d f hf
  have hpyth_mul :
      ‖lowDegreeTruncL2 (n := n) d f hf + highDegreePartL2 (n := n) d f hf‖ *
          ‖lowDegreeTruncL2 (n := n) d f hf + highDegreePartL2 (n := n) d f hf‖ =
        ‖lowDegreeTruncL2 (n := n) d f hf‖ * ‖lowDegreeTruncL2 (n := n) d f hf‖ +
          ‖highDegreePartL2 (n := n) d f hf‖ * ‖highDegreePartL2 (n := n) d f hf‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (x := lowDegreeTruncL2 (n := n) d f hf) (y := highDegreePartL2 (n := n) d f hf) horth
  have hpyth_pow :
      ‖lowDegreeTruncL2 (n := n) d f hf + highDegreePartL2 (n := n) d f hf‖ ^ 2 =
        ‖lowDegreeTruncL2 (n := n) d f hf‖ ^ 2 + ‖highDegreePartL2 (n := n) d f hf‖ ^ 2 := by
    simpa only [pow_two] using hpyth_mul
  simpa only [hdecomp] using hpyth_pow

end
end Hermite
end Gaussian
