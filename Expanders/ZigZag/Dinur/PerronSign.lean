import Expanders.ZigZag.Dinur.EdgeExpander
import Expanders.ZigZag.Dinur.SignedEigenvalue
import PCP.Dinur.Spectral.PerronAllOnes

/-!
# Sign-free RVW ⟶ Dinur edge-expander conversion (eliminating `hsign`)

The conversion `edgeExpansion_ge_of_connected` (`Expanders.ZigZag.Dinur.PerronTop`) of a
Reingold–Vadhan–Wigderson (RVW) spectral expander into a Dinur edge expander
takes the hypothesis

  `hsign : ∀ i₀ c, eigenvectorBasis i₀ = c • 𝟙 → 0 ≤ c`,

the *Perron-positivity sign normalization*.  It is needed there only because the
Cheeger step is phrased against the *exact* normalized top eigenvector
`(√n)⁻¹ • 𝟙`, and mathlib's sorted `eigenvectorBasis` leaves the
global sign of the all-ones scale `c` undetermined (`c = ±(√n)⁻¹` are both valid).

**Why `hsign` is unnecessary.**  The normalized top-eigenvector hypothesis
`htop : eigenvectorBasis i₀ = (√n)⁻¹ • 𝟙` is used in two steps of the conversion:

* `secondSignedEigenvalue_le_lambda2` (eigenvalue correspondence `μ₂ ≤ 2D·λ`):
  uses `htop` only via `inner_eigenvectorBasis_allOnes_eq_zero`, i.e. only to know
  that *every other* eigenvector is orthogonal to `𝟙`.  This follows from
  `eigenvectorBasis i₀ = c • 𝟙` with `c ≠ 0`; the sign of `c` is never used.

* `gap_le_two_edgeExpansion` (easy Cheeger `2D − μ₂ ≤ 2h`): uses `htop` only via
  `perp_cutTestVec_of_top`, i.e. only to know that the balanced cut test vector
  `x_S` is orthogonal to `eigenvectorBasis i₀`.  Since `⟪c • 𝟙, x_S⟫ = c·⟪𝟙, x_S⟫
  = c·0 = 0` for any scalar `c`, this also needs only the `c • 𝟙` shape, not
  the sign.

So the Cheeger argument uses the top eigenvector only through
orthogonality facts that do not depend on the sign.  We therefore use the **up-to-scale**
Perron result `exists_top_index_eigenvectorBasis_eq_smul_allOnes` (connectivity only, no
sign), which yields `eigenvectorBasis i₀ = c • 𝟙` with `|c| = (√n)⁻¹` (hence `c ≠ 0`),
and re-derive both bounds from the `c • 𝟙` form.

The result is `edgeExpansion_ge_of_connected_signfree`:
`edgeExpansion ≥ D·(1 − λ) > 0` from connectivity (`hirr`) and the spectral gap
(`hlam`) alone, without `hsign`.
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

open scoped RealInnerProductSpace in
/-- **Sign-free orthogonality to the cut test vector.**  If the eigenbasis member at
`i₀` is *any* scalar multiple `c • 𝟙` of the all-ones vector, then the balanced cut
test vector `x_S` is orthogonal to it: `⟪eigenvectorBasis i₀, x_S⟫ = 0`.  The proof
factors the scalar out (`⟪c • 𝟙, x_S⟫ = conj c · ⟪𝟙, x_S⟫`) and uses
`inner_allOnes_cutTestVec` (`⟪𝟙, x_S⟫ = 0`); the sign of `c` plays no role. -/
theorem inner_eigenvectorBasis_cutTestVec_eq_zero_of_smul (G : RotationGraph V D)
    (i₀ : V) (c : ℝ) (hV : 0 < Fintype.card V)
    (hsmul :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V))
    (S : Finset V) :
    (⟪((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V),
        cutTestVec S⟫) = 0 := by
  rw [hsmul, inner_smul_left, inner_allOnes_cutTestVec S hV]
  simp

open scoped RealInnerProductSpace in
/-- **Sign-free cut-Rayleigh gap bound.**  The easy-Cheeger Rayleigh inequality
`(2D) − μ₂ ≤ cut(S)/‖x_S‖²` for a proper cut `S`, with the top eigenvector supplied
only up to scale (`c • 𝟙`).  This is `gap_le_cutRayleigh` with its orthogonality
input `perp_cutTestVec_of_top` replaced by the sign-free
`inner_eigenvectorBasis_cutTestVec_eq_zero_of_smul`. -/
theorem gap_le_cutRayleigh_of_smul (G : RotationGraph V D) (i₀ : V) (c : ℝ)
    (hV : 0 < Fintype.card V)
    (hsmul :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V))
    (S : Finset V) (hpos : 0 < ‖cutTestVec S‖ ^ 2) :
    (2 * D : ℝ) - (toConstraintGraph G).secondSignedEigenvalue i₀ ≤
      ((toConstraintGraph G).cutEdgeCount S : ℝ) / ‖cutTestVec S‖ ^ 2 := by
  have hreg := isRegular_toConstraintGraph G
  -- `quadForm ≤ μ₂ · ‖x_S‖²` from the sign-free orthogonality
  have hperp := inner_eigenvectorBasis_cutTestVec_eq_zero_of_smul G i₀ c hV hsmul S
  have hquad :
      (⟪cutTestVec S,
        Matrix.toEuclideanLin (toConstraintGraph G).adjCountMatrix (cutTestVec S)⟫) ≤
        (toConstraintGraph G).secondSignedEigenvalue i₀ * ‖cutTestVec S‖ ^ 2 :=
    quadForm_le_secondSignedEigenvalue (toConstraintGraph G) i₀ (cutTestVec S) hperp
  have hray_le :
      (⟪cutTestVec S,
        Matrix.toEuclideanLin (toConstraintGraph G).adjCountMatrix (cutTestVec S)⟫) /
        ‖cutTestVec S‖ ^ 2 ≤ (toConstraintGraph G).secondSignedEigenvalue i₀ := by
    rw [div_le_iff₀ hpos]; exact hquad
  rw [rayleigh_cutTestVec_eq hreg S hpos] at hray_le
  -- `hreg`'s degree is `2*D`; the Rayleigh form gives `(2D) - cut/‖x_S‖²`
  have hcast : ((2 * D : ℕ) : ℝ) = (2 * D : ℝ) := by push_cast; ring
  rw [hcast] at hray_le
  linarith

open scoped RealInnerProductSpace in
/-- **Sign-free per-cut easy-Cheeger bound** `(2D) − μ₂ ≤ 2·cut(S)/|S|` for a proper
admissible cut, with the top eigenvector supplied only up to scale (`c • 𝟙`).  Chains
`gap_le_cutRayleigh_of_smul` with `cutRayleigh_le_two_expansionRatio`. -/
theorem gap_le_two_expansionRatio_of_smul (G : RotationGraph V D) (i₀ : V) (c : ℝ)
    (hV : 0 < Fintype.card V)
    (hsmul :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V))
    (S : Finset V) (hne : S.Nonempty) (hadm : 2 * S.card ≤ Fintype.card V) :
    (2 * D : ℝ) - (toConstraintGraph G).secondSignedEigenvalue i₀ ≤
      2 * (((toConstraintGraph G).cutEdgeCount S : ℝ) / S.card) := by
  have hhalf : (S.card : ℝ) / 2 ≤ ‖cutTestVec S‖ ^ 2 :=
    normSq_cutTestVec_ge_half S hV hadm
  have hcard0 : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hnormpos : (0 : ℝ) < ‖cutTestVec S‖ ^ 2 := by
    have : (0 : ℝ) < (S.card : ℝ) / 2 := by positivity
    linarith
  calc
    (2 * D : ℝ) - (toConstraintGraph G).secondSignedEigenvalue i₀
        ≤ ((toConstraintGraph G).cutEdgeCount S : ℝ) / ‖cutTestVec S‖ ^ 2 :=
          gap_le_cutRayleigh_of_smul G i₀ c hV hsmul S hnormpos
    _ ≤ 2 * (((toConstraintGraph G).cutEdgeCount S : ℝ) / S.card) :=
          cutRayleigh_le_two_expansionRatio S hV hne hadm

open scoped RealInnerProductSpace in
/-- **Sign-free easy-Cheeger inequality** `(2D) − μ₂ ≤ 2·h(G)` for the converted RVW
graph on `≥ 2` vertices, with the top eigenvector supplied only up to scale
(`c • 𝟙`).  This mirrors `gap_le_two_edgeExpansion`, taking the minimum over
admissible cuts of the per-cut bound `gap_le_two_expansionRatio_of_smul`. -/
theorem gap_le_two_edgeExpansion_of_smul (G : RotationGraph V D) (i₀ : V) (c : ℝ)
    (hV2 : 2 ≤ Fintype.card V)
    (hsmul :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V)) :
    (2 * D : ℝ) - (toConstraintGraph G).secondSignedEigenvalue i₀ ≤
      2 * (toConstraintGraph G).edgeExpansion := by
  have hV : 0 < Fintype.card V := by omega
  rw [edgeExpansion]
  set cuts : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter
      (fun X => X.Nonempty ∧ 2 * X.card ≤ Fintype.card V) with hcuts
  have hsingleton : ∃ v : V, ({v} : Finset V) ∈ cuts := by
    obtain ⟨v⟩ := Finset.card_pos.mp hV
    refine ⟨v, ?_⟩
    rw [hcuts, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.singleton_nonempty v, ?_⟩
    rw [Finset.card_singleton]; omega
  have hne : cuts.Nonempty := hsingleton.elim fun v hv => ⟨_, hv⟩
  rw [dite_eq_left hne]
  rw [show (2 : ℝ) * cuts.inf' hne (fun X => ((toConstraintGraph G).cutEdgeCount X : ℝ) / X.card)
        = cuts.inf' hne (fun X => ((toConstraintGraph G).cutEdgeCount X : ℝ) / X.card) * 2 from by
        ring]
  rw [← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Finset.le_inf'
  intro X hX
  have hmem := Finset.mem_filter.mp hX
  have hgap := gap_le_two_expansionRatio_of_smul G i₀ c hV hsmul X hmem.2.1 hmem.2.2
  linarith

open scoped RealInnerProductSpace in
/-- **Sign-free eigenvalue correspondence** `μ₂ ≤ 2D·λ` with the top eigenvector
supplied only up to scale (`c • 𝟙`, `c ≠ 0`).  Identical to
`secondSignedEigenvalue_le_lambda2`, but the per-eigenvalue orthogonality
`⟪v_i, 𝟙⟫ = 0` is re-derived from `c • 𝟙` with `c ≠ 0` (orthonormality plus a
nonzero scalar), so no sign assumption is needed. -/
theorem secondSignedEigenvalue_le_lambda2_of_smul (hD : 0 < D) (G : RotationGraph V D)
    (i₀ : V) (c : ℝ) (hc : c ≠ 0)
    (hsmul :
      ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
          EuclideanSpace ℝ V)
        = c • indicatorVec (Finset.univ : Finset V)) :
    (toConstraintGraph G).secondSignedEigenvalue i₀ ≤ (2 * D : ℝ) * lambda2 G := by
  rw [secondSignedEigenvalue]
  split_ifs with hne
  · apply Finset.sup'_le
    intro i hi
    have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    -- per-eigenvalue bound: re-derive `⟪v_i, allOnes⟫ = 0` from `c • 𝟙`, `c ≠ 0`
    set v := ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i :
        EuclideanSpace ℝ V) with hv
    have hquad : (toConstraintGraph G).eigenvalues i =
        (2 * D : ℝ) * (inner ℝ v (normalizedOp G v) : ℝ) := by
      rw [← quadForm_eigenvectorBasis (toConstraintGraph G) i,
        quadForm_adjCountMatrix_eq hD G v]
    have hperp : (inner ℝ v (allOnes V) : ℝ) = 0 := by
      have hsmul' :
          ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
              EuclideanSpace ℝ V)
            = c • allOnes V := by
        rw [hsmul]; congr 1; ext j; simp [indicatorVec_apply, allOnes_apply]
      have hortho : (inner ℝ v
          ((toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
              EuclideanSpace ℝ V) : ℝ) = 0 :=
        (toConstraintGraph G).isHermitian_adjCountMatrix.eigenvectorBasis.orthonormal.inner_eq_zero hine
      rw [hsmul', inner_smul_right] at hortho
      exact (mul_eq_zero.mp hortho).resolve_left hc
    have hnorm : ‖v‖ ^ 2 = 1 := normSq_eigenvectorBasis (toConstraintGraph G) i
    have habs := abs_inner_le_lambda2_mul_norm_sq hD G v hperp
    rw [hnorm, mul_one] at habs
    have hle : (inner ℝ v (normalizedOp G v) : ℝ) ≤ lambda2 G :=
      le_trans (le_abs_self _) habs
    have h2D : (0 : ℝ) ≤ 2 * D := by positivity
    rw [hquad]
    exact mul_le_mul_of_nonneg_left hle h2D
  · have h2D : (0 : ℝ) ≤ 2 * D := by positivity
    exact mul_nonneg h2D (lambda2_nonneg G)

/-! ## The sign-free conversion: `edgeExpansion ≥ D·(1 − λ) > 0` without `hsign` -/

open scoped RealInnerProductSpace in
/-- **Sign-free RVW ⟶ Dinur edge-expander conversion.**  For a connected (`hirr`) RVW
rotation graph `G` with `0 < D`, vertex count `≥ 2`, and spectral gap
`lambda2 G < 1`, the converted constraint graph has strictly positive edge expansion
`edgeExpansion ≥ D·(1 − lambda2 G) > 0`.

This is `Expanders.ZigZag.edgeExpansion_ge_of_connected` without the Perron sign hypothesis
`hsign`.  The all-ones top eigenvector is supplied only *up to scale* by the
connectivity-only result `exists_top_index_eigenvectorBasis_eq_smul_allOnes` (no sign
normalization), and both steps — the easy-Cheeger gap bound
(`gap_le_two_edgeExpansion_of_smul`) and the eigenvalue correspondence
(`secondSignedEigenvalue_le_lambda2_of_smul`) — use only the *orthogonality* facts implied
by the `c • 𝟙` shape (with `c ≠ 0` from `|c| = (√n)⁻¹`). -/
theorem edgeExpansion_ge_of_connected_signfree [Nonempty V] (hD : 0 < D)
    (G : RotationGraph V D) (hV2 : 2 ≤ Fintype.card V)
    (hirr : (toConstraintGraph G).adjCountMatrix.IsIrreducible)
    (hlam : lambda2 G < 1) :
    (D : ℝ) * (1 - lambda2 G) ≤ (toConstraintGraph G).edgeExpansion ∧
      0 < (toConstraintGraph G).edgeExpansion := by
  have hV : 0 < Fintype.card V := by omega
  -- up-to-scale Perron result: no sign hypothesis
  obtain ⟨i₀, c, _hval, hsmul⟩ :=
    exists_top_index_eigenvectorBasis_eq_smul_allOnes
      (isRegular_toConstraintGraph G) hirr
  -- `c ≠ 0` since `|c| = (√n)⁻¹ ≠ 0`
  have hcabs : |c| = (Real.sqrt (Fintype.card V))⁻¹ :=
    abs_scale_eq_of_eigenvectorBasis_eq_smul i₀ c hsmul
  have hc : c ≠ 0 := by
    intro h
    rw [h, abs_zero] at hcabs
    have hsqrt : (0 : ℝ) < Real.sqrt (Fintype.card V) := by
      apply Real.sqrt_pos.mpr; exact_mod_cast hV
    have : (0 : ℝ) < (Real.sqrt (Fintype.card V))⁻¹ := by positivity
    rw [← hcabs] at this; exact lt_irrefl _ this
  -- easy Cheeger: `(2D) − μ₂ ≤ 2·h`
  have hcheeger := gap_le_two_edgeExpansion_of_smul G i₀ c hV2 hsmul
  -- eigenvalue correspondence: `μ₂ ≤ 2D·λ`
  have hμ := secondSignedEigenvalue_le_lambda2_of_smul hD G i₀ c hc hsmul
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hbound : (D : ℝ) * (1 - lambda2 G) ≤ (toConstraintGraph G).edgeExpansion := by
    nlinarith [hcheeger, hμ]
  refine ⟨hbound, ?_⟩
  have hpos : (0 : ℝ) < (D : ℝ) * (1 - lambda2 G) := by
    apply mul_pos hDpos; linarith
  linarith

end Expanders.ZigZag
