import Grassmann.BilinearForms.Fiber.Cylinder.AnchorObstruction

/-! The cross strip is the frequency space of an actual complexity-two anchor. -/

noncomputable section

namespace Grassmann.BilinearForms.Cylinders

open Grassmann.BilinearForms Boolean Grassmann.BilinearForms.Anchors

/-- The two coordinate singleton spaces defining the cylinder's anchor. -/
def crossCylinderAnchor {n : ℕ} (i : Fin n) : ProperCutAnchor n where
  singletonP := Submodule.span F2 {Pi.single i 1}
  singletonQ := Submodule.span F2 {Pi.single i 1}
  singletonR := ⊥
  bilinearPQ := ⊥
  bilinearPR := ⊥
  bilinearQR := ⊥

/-- Each of the two nonzero singleton spaces has dimension one. -/
theorem complexity_crossCylinderAnchor {n : ℕ} (i : Fin n) :
    (crossCylinderAnchor i).complexity = 2 := by
  classical
  have he : (Pi.single i (1 : F2) : BinaryVector n) ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp at hi
  unfold ProperCutAnchor.complexity crossCylinderAnchor
  dsimp only
  rw [finrank_span_singleton (K := F2) he, finrank_bot, finrank_bot]

/-- The literal six-range anchor construction gives exactly the row-and-column
support subspace, with no additional frequencies. -/
theorem frequencySpace_crossCylinderAnchor {n : ℕ} (i : Fin n) :
    (crossCylinderAnchor i).frequencySpace = crossStrip i := by
  classical
  have hR : LinearMap.range (singletonExtensionR (⊥ : Submodule F2 (BinaryVector n))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro f
    funext r c k
    have hz : (f r c).val = 0 := (f r c).property
    exact congrFun hz k
  have hPQ : LinearMap.range (bilinearExtensionPQ (⊥ : Submodule F2 (MatrixSpace n n))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro f
    funext r c k
    have hz : (f k).val = 0 := (f k).property
    exact congrFun (congrFun hz r) c
  have hPR : LinearMap.range (bilinearExtensionPR (⊥ : Submodule F2 (MatrixSpace n n))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro f
    funext r c k
    have hz : (f c).val = 0 := (f c).property
    exact congrFun (congrFun hz r) k
  have hQR : LinearMap.range (bilinearExtensionQR (⊥ : Submodule F2 (MatrixSpace n n))) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro f
    funext r c k
    have hz : (f r).val = 0 := (f r).property
    exact congrFun (congrFun hz c) k
  change LinearMap.range (singletonExtensionP (Submodule.span F2 {Pi.single i 1})) ⊔
    LinearMap.range (singletonExtensionQ (Submodule.span F2 {Pi.single i 1})) ⊔
    LinearMap.range (singletonExtensionR ⊥) ⊔ LinearMap.range (bilinearExtensionPQ ⊥) ⊔
    LinearMap.range (bilinearExtensionPR ⊥) ⊔ LinearMap.range (bilinearExtensionQR ⊥) = _
  rw [hR, hPQ, hPR, hQR]
  simp only [sup_bot_eq]
  apply le_antisymm
  · apply sup_le
    · rintro A ⟨f, rfl⟩ r c hr hc
      funext k
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (f c k).property
      change (f c k).val r = 0
      rw [← hs]
      simp [hr]
    · rintro A ⟨f, rfl⟩ r c hr hc
      funext k
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (f r k).property
      change (f r k).val c = 0
      rw [← hs]
      simp [hc]
  · intro A hA
    let f : Fin n → Fin n → Submodule.span F2 {Pi.single i (1 : F2)} :=
      fun c k => ⟨A i c k • Pi.single i 1,
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
    let g : Fin n → Fin n → Submodule.span F2 {Pi.single i (1 : F2)} :=
      fun r k => ⟨(if r = i then 0 else A r i k) • Pi.single i 1,
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
    refine Submodule.mem_sup.mpr ⟨singletonExtensionP _ f, ⟨f, rfl⟩,
      singletonExtensionQ _ g, ⟨g, rfl⟩, ?_⟩
    ext r c k
    by_cases hr : r = i
    · subst r
      simp [singletonExtensionP, singletonExtensionQ, f, g]
    · by_cases hc : c = i
      · subst c
        simp [singletonExtensionP, singletonExtensionQ, f, g, hr]
      · have hz := congrFun (hA r c hr hc) k
        simp [singletonExtensionP, singletonExtensionQ, f, g, hr, hc, hz]

end Grassmann.BilinearForms.Cylinders
