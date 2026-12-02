import Grassmann.BilinearForms.Fiber.Strip.CenteredStripGeometry
import Grassmann.BilinearForms.Fiber.Cylinder.AnchorStripQuotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Saturation of the R row space in a three-dimensional low-output window. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- Distinct factors in both cuts leave exactly the two cross cells. -/
theorem tensorStrip_distinct_intersection_two_cells {p q r : ℕ}
    (a a' : NonzeroVector p) (b b' : NonzeroVector q)
    (haa' : a ≠ a') (hbb' : b ≠ b') (A : TensorSpace p q r)
    (hA : A ∈ tensorStrip a.val b.val) (hA' : A ∈ tensorStrip a'.val b'.val) :
    ∃ z w : Fin r → F2,
      A = pureTensor a.val b'.val z + pureTensor a'.val b.val w := by
  obtain ⟨B0, B1, hrows⟩ := mem_two_rows_of_mem_two_tensorStrips
    a.val a'.val b b' hbb' A hA hA'
  obtain ⟨B, D, h⟩ := hA
  obtain ⟨B', D', h'⟩ := hA'
  obtain ⟨x, y, hax, ha'x, hay, ha'y⟩ :=
    exists_dualVectors_of_ne a.property a'.property (fun he => haa' (Subtype.ext he))
  have h0 := congrArg (tensorContractU x) (hrows.symm.trans h')
  rw [tensorContractU_add, tensorContractU_add, tensorContractU_tensorOfU,
    tensorContractU_tensorOfU, tensorContractU_tensorOfU,
    tensorContractU_tensorOfV_eq_outerProduct,
    dotProduct_comm x a.val, dotProduct_comm x a'.val, hax, ha'x] at h0
  have h1 := congrArg (tensorContractU y) (hrows.symm.trans h)
  rw [tensorContractU_add, tensorContractU_add, tensorContractU_tensorOfU,
    tensorContractU_tensorOfU, tensorContractU_tensorOfU,
    tensorContractU_tensorOfV_eq_outerProduct,
    dotProduct_comm y a.val, dotProduct_comm y a'.val, hay, ha'y] at h1
  have hB0 : B0 = outerProduct b'.val (rowReadout x D') := by
    ext j k
    have hk := congrFun (congrFun h0 j) k
    change 1 * B0 j k + 0 * B1 j k =
      0 * B' j k + outerProduct b'.val (rowReadout x D') j k at hk
    simp only [one_mul, zero_mul, add_zero, zero_add] at hk
    exact hk
  have hB1 : B1 = outerProduct b.val (rowReadout y D) := by
    ext j k
    have hk := congrFun (congrFun h1 j) k
    change 0 * B0 j k + 1 * B1 j k =
      0 * B j k + outerProduct b.val (rowReadout y D) j k at hk
    simp only [one_mul, zero_mul, zero_add] at hk
    exact hk
  refine ⟨rowReadout x D', rowReadout y D, ?_⟩
  rw [hrows, hB0, hB1]
  ext i j k
  simp only [tensorOfU, outerProduct, pureTensor, Pi.add_apply]
  ring

/-- The R-flattening of a distinct-factor strip intersection has rank at most two. -/
theorem tensorStrip_distinct_intersection_rankR_le_two {p q r : ℕ}
    (a a' : NonzeroVector p) (b b' : NonzeroVector q)
    (haa' : a ≠ a') (hbb' : b ≠ b') (A : TensorSpace p q r)
    (hA : A ∈ tensorStrip a.val b.val) (hA' : A ∈ tensorStrip a'.val b'.val) :
    (tensorFlattenUV p q r A).rank ≤ 2 := by
  obtain ⟨z, w, h⟩ := tensorStrip_distinct_intersection_two_cells a a' b b' haa' hbb' A hA hA'
  rw [Matrix.rank_eq_finrank_span_row]
  let E := Submodule.span F2 ({z,w} : Set (Fin r → F2))
  have hle : Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row) ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ij, rfl⟩
    have he : (tensorFlattenUV p q r A).row ij =
        (a.val (finProdFinEquiv.symm ij).1 * b'.val (finProdFinEquiv.symm ij).2) • z +
        (a'.val (finProdFinEquiv.symm ij).1 * b.val (finProdFinEquiv.symm ij).2) • w := by
      rw [h]
      funext k
      simp only [Matrix.row_apply', tensorFlattenUV_apply, Pi.smul_apply, smul_eq_mul,
        Pi.add_apply, pureTensor]
    rw [he]
    exact E.add_mem (E.smul_mem _ (Submodule.subset_span (by simp)))
      (E.smul_mem _ (Submodule.subset_span (by simp)))
  apply (Submodule.finrank_mono hle).trans
  have hc := finrank_span_finset_le_card (R := F2) ({z,w} : Finset (Fin r → F2))
  simp only [Finset.coe_insert, Finset.coe_singleton] at hc
  have hcard : ({z,w} : Finset (Fin r → F2)).card ≤ 2 := Finset.card_le_two
  exact hc.trans hcard

/-- Saturation in rank-nullity forces the entire kernel into the original
row space, rather than only a lower bound on their intersection. -/
theorem submodule_rank_five_kernel_three_saturation {r r' : ℕ}
    (E : Submodule F2 (Fin r → F2))
    (L : (Fin r → F2) →ₗ[F2] (Fin r' → F2))
    (hE : 5 ≤ Module.finrank F2 E) (hker : Module.finrank F2 (LinearMap.ker L) = 3)
    (himage : Module.finrank F2 (E.map L) ≤ 2) :
    Module.finrank F2 E = 5 ∧ LinearMap.ker L ≤ E ∧
      Module.finrank F2 (E.map L) = 2 := by
  have hnull := (L.domRestrict E).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hnull
  have hcomap : (LinearMap.ker L).comap E.subtype =
      (E ⊓ LinearMap.ker L).comap E.subtype := by
    ext x
    change L x.val = 0 ↔ x.val ∈ E ∧ L x.val = 0
    simp [x.property]
  rw [hcomap, (Submodule.comapSubtypeEquivOfLe
    (show E ⊓ LinearMap.ker L ≤ E from inf_le_left)).finrank_eq] at hnull
  have hle := Submodule.finrank_mono
    (show E ⊓ LinearMap.ker L ≤ LinearMap.ker L from inf_le_right)
  rw [hker] at hle
  have hEi : Module.finrank F2 ↥(E ⊓ LinearMap.ker L) = 3 := by omega
  have heq : E ⊓ LinearMap.ker L = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (hEi.trans hker.symm)
  refine ⟨by omega, ?_, by omega⟩
  rw [← heq]
  exact inf_le_left

/-- An actual high input participating in a distinct-factor three-dimensional
R-window has rank exactly five, and that whole window lies in its R row space. -/
theorem tensor_distinctStrip_RWindow_saturation {p q r r' : ℕ}
    (a a' : NonzeroVector p) (b b' : NonzeroVector q)
    (haa' : a ≠ a') (hbb' : b ≠ b') (A A' : TensorSpace p q r)
    (hA : A ∈ tensorStrip a.val b.val) (hA' : A' ∈ tensorStrip a'.val b'.val)
    (L : (Fin r → F2) →ₗ[F2] (Fin r' → F2))
    (hker : Module.finrank F2 (LinearMap.ker L) = 3)
    (hwindow : ∀ i j, L (A i j + A' i j) = 0)
    (hhigh : 5 ≤ (tensorFlattenUV p q r A).rank) :
    (tensorFlattenUV p q r A).rank = 5 ∧
      LinearMap.ker L ≤ Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row) ∧
      (tensorFlattenUV p q r' (fun i j => L (A i j))).rank = 2 := by
  let F := tensorFactorMap (LinearMap.id : (Fin p → F2) →ₗ[F2] (Fin p → F2))
    (LinearMap.id : (Fin q → F2) →ₗ[F2] (Fin q → F2)) L
  have hF (T : TensorSpace p q r) : F T = fun i j => L (T i j) := by
    rfl
  have hmap (u : Fin p → F2) (v : Fin q → F2) (T : TensorSpace p q r)
      (hT : T ∈ tensorStrip u v) : F T ∈ tensorStrip u v := by
    obtain ⟨B, D, rfl⟩ := hT
    refine ⟨(fun j => L (B j)), (fun i => L (D i)), ?_⟩
    dsimp [F]
    rw [map_add, tensorFactorMap_tensorOfU, tensorFactorMap_tensorOfV]
    rfl
  have heq : F A = F A' := by
    rw [hF, hF]
    ext i j k
    have h := congrFun (hwindow i j) k
    rw [map_add] at h
    exact (f2_add_eq_zero_iff_eq _ _).mp h
  have htwo : (tensorFlattenUV p q r' (F A)).rank ≤ 2 :=
    tensorStrip_distinct_intersection_rankR_le_two a a' b b' haa' hbb' (F A)
      (hmap _ _ _ hA) (heq.symm ▸ hmap _ _ _ hA')
  let E := Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row)
  have himage : E.map L = Submodule.span F2 (Set.range (tensorFlattenUV p q r' (F A)).row) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
  rw [Matrix.rank_eq_finrank_span_row] at hhigh htwo
  have hs := submodule_rank_five_kernel_three_saturation E L hhigh hker (by rw [himage]; exact htwo)
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  refine ⟨hs.1, hs.2.1, ?_⟩
  rw [← hF, ← himage]
  exact hs.2.2

end Grassmann.BilinearForms
