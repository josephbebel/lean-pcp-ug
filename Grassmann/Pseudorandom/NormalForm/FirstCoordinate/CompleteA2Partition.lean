import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteFourthRowA2
import Grassmann.Pseudorandom.NormalForm.Blocks.Bridge

/-!
# Matched Appendix A.2 partition after complete H3 removal

The complete fourth-row coefficient submodule is projected directly onto its retained
form-(18) `a`, `y`, and `z` coordinates.  The three Section 5.3 surjectivity theorems then
identify each coordinate image with the full coordinate space, allowing one shared Appendix
A.2 seven-block normal form to partition all three indices.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The retained `a × y × z` coefficient space after complete H3 removal. -/
abbrev CompleteA2Space {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :=
  ThreeWayProduct
    (Module.Basis.ofVectorSpaceIndex F2 complement →₀ F2)
    (CompleteForm18YIndex A removedBlock →₀ F2)
    (CompleteForm18ZIndex A removedBlock →₀ F2)

/-- Restrict complete form-(18) coefficients to the retained `a`, `y`, and `z` blocks. -/
noncomputable def completeA2Projection {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :
    (CompleteForm18Index A removedBlock complement →₀ F2) →ₗ[F2]
      CompleteA2Space A removedBlock complement :=
  let row0 := completeThreeWiseQuotientRows A removedBlock 0
  let row1 := completeThreeWiseQuotientRows A removedBlock 1
  let core := completeForm18Core A removedBlock
  let α := Module.Basis.ofVectorSpaceIndex F2 complement
  let keepA := Finsupp.lcomapDomain (R := F2) (M := F2)
    (Sum.inl : α → FirstThree.CoreTailFullVariableIndex row0 row1 core α)
    Sum.inl_injective
  let keepY := Finsupp.lcomapDomain (R := F2) (M := F2)
    (FirstThree.yIndex row0 row1 core α)
    (fun _ _ h ↦ by simpa [FirstThree.yIndex] using h)
  let keepZ := Finsupp.lcomapDomain (R := F2) (M := F2)
    (FirstThree.zIndex row0 row1 core α)
    (fun _ _ h ↦ by simpa [FirstThree.zIndex] using h)
  (keepA.prod keepY).prod keepZ

@[simp] theorem completeA2Projection_apply_a {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (c : CompleteForm18Index A removedBlock complement →₀ F2)
    (index : Module.Basis.ofVectorSpaceIndex F2 complement) :
    (completeA2Projection A removedBlock complement c).1.1 index = c (Sum.inl index) := by
  simp [completeA2Projection, Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]

@[simp] theorem completeA2Projection_apply_y {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (c : CompleteForm18Index A removedBlock complement →₀ F2)
    (index : CompleteForm18YIndex A removedBlock) :
    (completeA2Projection A removedBlock complement c).1.2 index =
      c (Sum.inr (Sum.inr (Sum.inl index))) :=
  rfl

@[simp] theorem completeA2Projection_apply_z {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (c : CompleteForm18Index A removedBlock complement →₀ F2)
    (index : CompleteForm18ZIndex A removedBlock) :
    (completeA2Projection A removedBlock complement c).2 index =
      c (Sum.inr (Sum.inr (Sum.inr index))) :=
  rfl

/-- The complete fourth row after retaining only its Appendix A.2 coordinates. -/
noncomputable def completeFourthA2 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement) : Submodule F2 (CompleteA2Space A removedBlock complement) :=
  (completeForm18Coefficients A removedBlock htriple complement hdisjoint).map
    (completeA2Projection A removedBlock complement)

/-- The complete fourth-row A.2 submodule projects onto every `a` coordinate. -/
theorem completeFourthA2_aImage_eq_top {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    threeWayAImage (completeFourthA2 A removedBlock htriple complement hdisjoint) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨c, hc, hcoeff⟩ :=
    completeForm18_aBlock_surjective A hnormal removedBlock htriple complement
      hdisjoint hsup x
  rw [threeWayAImage, Submodule.mem_map]
  refine ⟨completeA2Projection A removedBlock complement c, ?_, ?_⟩
  · exact Submodule.mem_map_of_mem hc
  · ext index
    rw [threeWayA, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.fst_apply,
      completeA2Projection_apply_a]
    exact hcoeff index

/-- The complete fourth-row A.2 submodule projects onto every `y` coordinate. -/
theorem completeFourthA2_yImage_eq_top {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    (completeFourthA2 A removedBlock htriple complement hdisjoint).map
        (threeWayY (R := F2)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨c, hc, hcoeff⟩ :=
    completeForm18_yBlock_surjective A hnormal removedBlock htriple complement
      hdisjoint hsup x
  rw [Submodule.mem_map]
  refine ⟨completeA2Projection A removedBlock complement c, ?_, ?_⟩
  · exact Submodule.mem_map_of_mem hc
  · ext index
    rw [threeWayY, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
      completeA2Projection_apply_y]
    exact hcoeff index

/-- The complete fourth-row A.2 submodule projects onto every `z` coordinate. -/
theorem completeFourthA2_zImage_eq_top {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    (completeFourthA2 A removedBlock htriple complement hdisjoint).map
        (threeWayZ (R := F2)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨c, hc, hcoeff⟩ :=
    completeForm18_zBlock_surjective A hnormal removedBlock htriple complement
      hdisjoint hsup x
  rw [Submodule.mem_map]
  refine ⟨completeA2Projection A removedBlock complement c, ?_, ?_⟩
  · exact Submodule.mem_map_of_mem hc
  · ext index
    rw [threeWayZ, LinearMap.snd_apply, completeA2Projection_apply_z]
    exact hcoeff index

/--
The complete form-(18) `a`, `y`, and `z` indices admit one matched Appendix A.2 seven-block
partition.  The shared sizes are obtained from a single seven-block normal form of the
genuine retained fourth-row submodule, so the Σ/Φ/Ψ matchings are definitional rather than
cardinality transports.
-/
theorem exists_completeForm18MatchedPartition {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hdisjoint : Disjoint
      (completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1)
      complement)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    Nonempty (NormalForm.BlockBridge.MatchedPartition
      (Module.Basis.ofVectorSpaceIndex F2 complement)
      (CompleteForm18YIndex A removedBlock)
      (CompleteForm18ZIndex A removedBlock)) := by
  classical
  let W := completeFourthA2 A removedBlock htriple complement hdisjoint
  haveI : Module.Finite F2 ↥W := Module.Finite.of_finite
  have ha : threeWayAImage W = ⊤ :=
    completeFourthA2_aImage_eq_top A hnormal removedBlock htriple complement
      hdisjoint hsup
  have hy : W.map (threeWayY (R := F2)) = ⊤ :=
    completeFourthA2_yImage_eq_top A hnormal removedBlock htriple complement
      hdisjoint hsup
  have hz : W.map (threeWayZ (R := F2)) = ⊤ :=
    completeFourthA2_zImage_eq_top A hnormal removedBlock htriple complement
      hdisjoint hsup
  let aBasis : Module.Basis (Module.Basis.ofVectorSpaceIndex F2 complement) F2
      (threeWayAImage W) :=
    (Finsupp.basisSingleOne (R := F2)
      (ι := Module.Basis.ofVectorSpaceIndex F2 complement)).map
        (LinearEquiv.ofTop _ ha).symm
  let yBasis : Module.Basis (CompleteForm18YIndex A removedBlock) F2
      (W.map (threeWayY (R := F2))) :=
    (Finsupp.basisSingleOne (R := F2)
      (ι := CompleteForm18YIndex A removedBlock)).map
        (LinearEquiv.ofTop _ hy).symm
  let zBasis : Module.Basis (CompleteForm18ZIndex A removedBlock) F2
      (W.map (threeWayZ (R := F2))) :=
    (Finsupp.basisSingleOne (R := F2)
      (ι := CompleteForm18ZIndex A removedBlock)).map
        (LinearEquiv.ofTop _ hz).symm
  exact NormalForm.BlockBridge.exists_matchedPartition W aBasis yBasis zBasis

end Grassmann.Pseudorandom.NormalForm.Generated
