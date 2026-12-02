import Expanders.ZigZag.Dinur.EdgeExpander
import PCP.Dinur.Cheeger.Converse

/-!
# The eigenvalue correspondence `μ₂ ≤ 2D·λ`

`Expanders.ZigZag.Dinur.EdgeExpander` reduces the conversion of a Reingold–Vadhan–Wigderson
(RVW, "Entropy waves, the zig-zag graph product, and new constant-degree expanders") spectral
expander into a Dinur edge expander to a single scalar hypothesis

  `hμ : (toConstraintGraph G).secondSignedEigenvalue i₀ ≤ (2*D : ℝ) * lam`.

This module *proves* that hypothesis with `lam := lambda2 G`, the RVW variational
second eigenvalue, for any rotation graph `G : RotationGraph V D` (`0 < D`),
provided the distinguished top index `i₀` is the all-ones top eigenvector (so that
every other eigenvector is orthogonal to the all-ones vector).

## The chain

For `i ≠ i₀`, let `v := eigenvectorBasis i` (unit norm, orthogonal to
`eigenvectorBasis i₀`).

* `eigenvalues i = ⟪v, A v⟫`                       (`quadForm_eigenvectorBasis`)
* `⟪v, A v⟫ = 2D · ⟪v, M v⟫`                        (`quadForm_adjCountMatrix_eq`)
* `⟪v, M v⟫ ≤ |⟪v, M v⟫| ≤ lambda2 G · ‖v‖² = lambda2 G`
  (`abs_inner_le_lambda2_mul_norm_sq`, using `v ⟂ allOnes` and `‖v‖ = 1`)

so `eigenvalues i ≤ 2D · lambda2 G`.  The all-ones top eigenvector hypothesis
`htop` is what makes `v ⟂ allOnes` hold (orthonormality of the eigenbasis plus
the identification of `v_{i₀}` with the normalized all-ones vector).  Taking the
`sup'` over `i ≠ i₀` (`Finset.sup'_le`) and handling the degenerate one-vertex
case (`2D·lambda2 ≥ 0`) gives
`secondSignedEigenvalue i₀ ≤ 2D · lambda2 G`.

The all-ones top eigenvector shape (Perron–Frobenius) remains a hypothesis here, as in
`edgeExpansion_ge_of_lambda2_lt_one`; `Expanders.ZigZag.Dinur.PerronTop` proves it.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

open scoped RealInnerProductSpace in
/-- The normalized all-ones top eigenvector at `i₀` equals `(√card)⁻¹ • allOnes V`.
This is just `htop` with `indicatorVec univ` rewritten as `allOnes V` (both are the
constant-`1` vector). -/
theorem eigenvectorBasis_eq_smul_allOnes (G : RotationGraph V D) (i₀ : V)
    (htop :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ •
            indicatorVec (Finset.univ : Finset V)) :
    ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V)
      = (Real.sqrt (Fintype.card V))⁻¹ • allOnes V := by
  rw [htop]
  congr 1
  ext v
  simp [indicatorVec_apply, allOnes_apply]

open scoped RealInnerProductSpace in
/-- For `i ≠ i₀` (with `i₀` the all-ones top index), the `i`-th eigenvector is
orthogonal to the all-ones vector: `⟪v_i, allOnes V⟫ = 0`.  Orthonormality of the
eigenbasis gives `⟪v_i, v_{i₀}⟫ = 0`, and `v_{i₀}` is a nonzero scalar multiple of
`allOnes V`. -/
theorem inner_eigenvectorBasis_allOnes_eq_zero (G : RotationGraph V D) (i₀ i : V)
    (hi : i ≠ i₀)
    (htop :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ •
            indicatorVec (Finset.univ : Finset V)) :
    (inner ℝ
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i :
          EuclideanSpace ℝ V)
      (allOnes V) : ℝ) = 0 := by
  set v := fun j =>
    ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis j :
        EuclideanSpace ℝ V) with hv
  -- card V is positive (i₀ inhabits V), so √card ≠ 0
  have hcardpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hsqrt : Real.sqrt (Fintype.card V) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast hcardpos
    positivity
  have hscalar : ((Real.sqrt (Fintype.card V))⁻¹) ≠ 0 := inv_ne_zero hsqrt
  -- v i₀ = c • allOnes, with c ≠ 0
  have htop' : v i₀ = (Real.sqrt (Fintype.card V))⁻¹ • allOnes V :=
    eigenvectorBasis_eq_smul_allOnes G i₀ htop
  -- orthonormality: ⟪v i, v i₀⟫ = 0
  have hortho : (inner ℝ (v i) (v i₀) : ℝ) = 0 :=
    (toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis.orthonormal.inner_eq_zero hi
  -- transfer: ⟪v i, v i₀⟫ = c • ⟪v i, allOnes⟫
  rw [htop', inner_smul_right] at hortho
  exact (mul_eq_zero.mp hortho).resolve_left hscalar

open scoped RealInnerProductSpace in
/-- **Per-eigenvalue bound.**  For `i ≠ i₀` (with `i₀` the all-ones top index), the
`i`-th Dinur signed eigenvalue of the converted graph is `≤ 2D · lambda2 G`. -/
theorem eigenvalues_le (hD : 0 < D) (G : RotationGraph V D) (i₀ i : V)
    (hi : i ≠ i₀)
    (htop :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ •
            indicatorVec (Finset.univ : Finset V)) :
    (toConstraintGraph G).eigenvalues i ≤ (2 * D : ℝ) * lambda2 G := by
  set v := ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i :
      EuclideanSpace ℝ V) with hv
  -- eigenvalues i = ⟪v, A v⟫ = 2D · ⟪v, M v⟫
  have hquad : (toConstraintGraph G).eigenvalues i =
      (2 * D : ℝ) * (inner ℝ v (normalizedOp G v) : ℝ) := by
    rw [← quadForm_eigenvectorBasis (toConstraintGraph G) i,
      quadForm_adjCountMatrix_eq hD G v]
  -- v ⟂ allOnes and ‖v‖ = 1
  have hperp : (inner ℝ v (allOnes V) : ℝ) = 0 :=
    inner_eigenvectorBasis_allOnes_eq_zero G i₀ i hi htop
  have hnorm : ‖v‖ ^ 2 = 1 := normSq_eigenvectorBasis (toConstraintGraph G) i
  -- ⟪v, M v⟫ ≤ |⟪v, M v⟫| ≤ lambda2 · ‖v‖² = lambda2
  have habs := abs_inner_le_lambda2_mul_norm_sq hD G v hperp
  rw [hnorm, mul_one] at habs
  have hle : (inner ℝ v (normalizedOp G v) : ℝ) ≤ lambda2 G :=
    le_trans (le_abs_self _) habs
  have h2D : (0 : ℝ) ≤ 2 * D := by positivity
  rw [hquad]
  exact mul_le_mul_of_nonneg_left hle h2D

open scoped RealInnerProductSpace in
/-- **The eigenvalue correspondence `μ₂ ≤ 2D·λ`.** For an RVW rotation
graph `G` with `0 < D` whose distinguished top index `i₀` carries the all-ones top
eigenvector, the Dinur signed second eigenvalue of the converted graph is bounded by `2D`
times RVW's variational second eigenvalue `lambda2 G`:
`secondSignedEigenvalue i₀ ≤ 2D · lambda2 G`.

This is the `hμ` hypothesis of `edgeExpansion_ge_of_lambda2_lt_one`, derived from the
all-ones top eigenvector hypothesis. -/
theorem secondSignedEigenvalue_le_lambda2 (hD : 0 < D) (G : RotationGraph V D)
    (i₀ : V)
    (htop :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ •
            indicatorVec (Finset.univ : Finset V)) :
    (toConstraintGraph G).secondSignedEigenvalue i₀ ≤ (2 * D : ℝ) * lambda2 G := by
  rw [secondSignedEigenvalue]
  split_ifs with hne
  · -- at least two vertices: bound the `sup'` by each member
    apply Finset.sup'_le
    intro i hi
    have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    exact eigenvalues_le hD G i₀ i hine htop
  · -- one vertex: `0 ≤ 2D·lambda2`
    have h2D : (0 : ℝ) ≤ 2 * D := by positivity
    exact mul_nonneg h2D (lambda2_nonneg G)

/-- **RVW spectral expander ⟶ Dinur edge expander, without the hypothesis `hμ`.**  An RVW
rotation graph `G` with `0 < D` on at least two vertices, with an all-ones top eigenvector at
`i₀` and spectral gap `lambda2 G < 1`, yields a constraint graph with strictly positive edge
expansion `edgeExpansion ≥ D·(1 − lambda2 G) > 0`.  This is
`edgeExpansion_ge_of_lambda2_lt_one` with its eigenvalue-correspondence hypothesis
supplied by `secondSignedEigenvalue_le_lambda2`. The all-ones top
eigenvector remains an explicit Perron–Frobenius hypothesis. -/
theorem edgeExpansion_ge_of_lambda2 (hD : 0 < D) (G : RotationGraph V D)
    (i₀ : V) (hV2 : 2 ≤ Fintype.card V)
    (htop :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ •
            indicatorVec (Finset.univ : Finset V))
    (hlam : lambda2 G < 1) :
    (D : ℝ) * (1 - lambda2 G) ≤ (toConstraintGraph G).edgeExpansion ∧
      0 < (toConstraintGraph G).edgeExpansion :=
  edgeExpansion_ge_of_lambda2_lt_one hD G i₀ hV2 (lambda2 G) htop
    (secondSignedEigenvalue_le_lambda2 hD G i₀ htop) hlam
