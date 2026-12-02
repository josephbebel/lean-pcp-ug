import Grassmann.BilinearForms.Fiber.Cofactor.CofactorOutputCosets
import Grassmann.BilinearForms.Fiber.Family.CommonFamilyGrouping

/-! Part I, Section 6: distinct full-row output anchors meet only in two columns. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical

/-- Distinct nonzero full-row output anchors with the same two column labels
meet only in the sum of those column spaces. -/
theorem tensorCommonPFamilySpace_inter_le_twoColumns {p q r : ℕ}
    (xi eta : Fin p → F2) (hxi : xi ≠ 0) (heta : eta ≠ 0) (hne : xi ≠ eta)
    (b b' : NonzeroVector q) :
    tensorCommonPFamilySpace (r := r) xi b b' ⊓
        tensorCommonPFamilySpace eta b b' ≤
      tensorStrip (p := p) (r := r) 0 b.val ⊔ tensorStrip 0 b'.val := by
  intro X hX
  obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp hX.1
  obtain ⟨U, hU, V, hV, hUV⟩ := Submodule.mem_sup.mp hY
  obtain ⟨B, hB⟩ := (mem_tensorStrip_row_iff _ _).mp hU
  obtain ⟨C, hC⟩ := (mem_tensorStrip_column_iff _ _).mp hV
  obtain ⟨C', hC'⟩ := (mem_tensorStrip_column_iff _ _).mp hZ
  have hreprXi : X = tensorOfU xi B + tensorOfV b.val C + tensorOfV b'.val C' := by
    rw [← hYZ, ← hUV, hB, hC, hC']
  obtain ⟨Y', hY', Z', hZ', hY'Z'⟩ := Submodule.mem_sup.mp hX.2
  obtain ⟨U', hU', V', hV', hU'V'⟩ := Submodule.mem_sup.mp hY'
  obtain ⟨D, hD⟩ := (mem_tensorStrip_row_iff _ _).mp hU'
  obtain ⟨E, hE⟩ := (mem_tensorStrip_column_iff _ _).mp hV'
  obtain ⟨E', hE'⟩ := (mem_tensorStrip_column_iff _ _).mp hZ'
  have hreprEta : X = tensorOfU eta D + tensorOfV b.val E + tensorOfV b'.val E' := by
    rw [← hY'Z', ← hU'V', hD, hE, hE']
  obtain ⟨x, _, hxXi, hxEta, _, _⟩ :=
    exists_dualVectors_of_ne hxi heta hne
  have he := congrArg (tensorContractU x) (hreprXi.symm.trans hreprEta)
  simp only [tensorContractU_add, tensorContractU_tensorOfU,
    tensorContractU_tensorOfV_eq_outerProduct, dotProduct_comm x xi,
    dotProduct_comm x eta, hxXi, hxEta] at he
  have htwo : (2 : F2) = 0 := by
    convert f2_add_self (1 : F2) using 1
    ring
  have hBcols : B ∈ cofactorColumnPairSpace b.val b'.val := by
    refine ⟨rowReadout x C + rowReadout x E,
      rowReadout x C' + rowReadout x E', ?_⟩
    ext j k
    have hjk := congrFun (congrFun he j) k
    change (1 * B j k + b.val j * rowReadout x C k) +
      b'.val j * rowReadout x C' k =
      (0 * D j k + b.val j * rowReadout x E k) +
        b'.val j * rowReadout x E' k at hjk
    simp only [one_mul, zero_mul, zero_add] at hjk
    change B j k = b.val j * (rowReadout x C k + rowReadout x E k) +
      b'.val j * (rowReadout x C' k + rowReadout x E' k)
    linear_combination (norm := (ring_nf; simp [htwo])) hjk
  rw [hreprXi]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact tensorOfU_mem_twoColumns_of_mem_cofactorColumnPairSpace
        xi b.val b'.val B hBcols
    · exact Submodule.mem_sup_left
        ((mem_tensorStrip_column_iff _ _).mpr ⟨C, rfl⟩)
  · exact Submodule.mem_sup_right
      ((mem_tensorStrip_column_iff _ _).mpr ⟨C', rfl⟩)

/-- A tensor lying in two distinct nonzero full-row output anchors has
Q-flattening rank at most two. -/
theorem rankQ_le_two_of_mem_tensorCommonPFamilySpace_inter {p q r : ℕ}
    (xi eta : Fin p → F2) (hxi : xi ≠ 0) (heta : eta ≠ 0) (hne : xi ≠ eta)
    (b b' : NonzeroVector q) (X : TensorSpace p q r)
    (hX : X ∈ tensorCommonPFamilySpace xi b b')
    (hX' : X ∈ tensorCommonPFamilySpace eta b b') :
    (tensorFlattenV p q r X).rank ≤ 2 := by
  have hcols := tensorCommonPFamilySpace_inter_le_twoColumns
    xi eta hxi heta hne b b' ⟨hX, hX'⟩
  obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp hcols
  obtain ⟨C, hC⟩ := (mem_tensorStrip_column_iff _ _).mp hY
  obtain ⟨C', hC'⟩ := (mem_tensorStrip_column_iff _ _).mp hZ
  rw [hC, hC'] at hYZ
  let V := Submodule.span F2 ({b.val, b'.val} : Set (Fin q → F2))
  have hmode : tensorQModeSpace X ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ik, rfl⟩
    let i := (finProdFinEquiv.symm ik).1
    let k := (finProdFinEquiv.symm ik).2
    have he : (tensorFlattenV p q r X).col ik =
        C i k • b.val + C' i k • b'.val := by
      ext j
      have hjk := congrFun (congrFun (congrFun hYZ i) j) k
      change b.val j * C i k + b'.val j * C' i k = X i j k at hjk
      change X i j k = C i k * b.val j + C' i k * b'.val j
      rw [← hjk]
      ring
    rw [he]
    apply V.add_mem
    · exact V.smul_mem _ (Submodule.subset_span (by simp))
    · exact V.smul_mem _ (Submodule.subset_span (by simp))
  have hdim := Submodule.finrank_mono hmode
  have hV : Module.finrank F2 V ≤ 2 := by
    have h := finrank_span_finset_le_card
      (R := F2) ({b.val, b'.val} : Finset (Fin q → F2))
    simp only [Finset.coe_insert, Finset.coe_singleton] at h
    exact h.trans Finset.card_le_two
  rw [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank F2 (tensorQModeSpace X) ≤ 2
  exact hdim.trans hV

end Grassmann.BilinearForms
