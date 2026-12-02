import Grassmann.BilinearForms.Fiber.Strip.RWindowIncidence

/-! Theorem 3.1: transverse rank separation for distinct strip factors. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical

/-- Distinct factors force each input's R rank to exceed the output's
R rank by at most two. The output determines the quotient internally. -/
theorem tensor_distinctStrip_rankR_le_sum_add_two {p q r : ℕ}
    (a a' : NonzeroVector p) (b b' : NonzeroVector q)
    (haa' : a ≠ a') (hbb' : b ≠ b') (A A' : TensorSpace p q r)
    (hA : A ∈ tensorStrip a.val b.val) (hA' : A' ∈ tensorStrip a'.val b'.val) :
    (tensorFlattenUV p q r A).rank ≤ (tensorFlattenUV p q r (A + A')).rank + 2 := by
  let W := Submodule.span F2 (Set.range (tensorFlattenUV p q r (A + A')).row)
  obtain ⟨W', hWW'⟩ := W.exists_isCompl
  let L := W'.projection W hWW'.symm
  have hker : LinearMap.ker L = W := Submodule.ker_projection hWW'.symm
  have hkill (i : Fin p) (j : Fin q) : L (A i j + A' i j) = 0 := by
    apply Submodule.projection_apply_of_mem_right hWW'.symm
    apply Submodule.subset_span
    refine ⟨finProdFinEquiv (i,j), ?_⟩
    funext k
    simp [tensorFlattenUV_apply]
  let F := tensorFactorMap (LinearMap.id : (Fin p → F2) →ₗ[F2] (Fin p → F2))
    (LinearMap.id : (Fin q → F2) →ₗ[F2] (Fin q → F2)) L
  have hF (T : TensorSpace p q r) : F T = fun i j => L (T i j) := by rfl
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
    have h := congrFun (hkill i j) k
    rw [map_add] at h
    exact (f2_add_eq_zero_iff_eq _ _).mp h
  have htwo : (tensorFlattenUV p q r (F A)).rank ≤ 2 :=
    tensorStrip_distinct_intersection_rankR_le_two a a' b b' haa' hbb' (F A)
      (hmap _ _ _ hA) (heq.symm ▸ hmap _ _ _ hA')
  let E := Submodule.span F2 (Set.range (tensorFlattenUV p q r A).row)
  have himage : E.map L = Submodule.span F2 (Set.range (tensorFlattenUV p q r (F A)).row) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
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
  rw [hker] at hle hnull
  have himageRank : Module.finrank F2 (E.map L) ≤ 2 := by
    rw [himage, ← Matrix.rank_eq_finrank_span_row]
    exact htwo
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  change Module.finrank F2 E ≤ Module.finrank F2 W + 2
  omega

end Grassmann.BilinearForms
