import UniqueGames.LinearAlgebraF2.CycleSpaceExact
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.TailRank
import UniqueGames.Walk.TensorCoordinates

/-!
# Incidence spans of weight-two tails
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedWeightTwoGraph (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedWeightTwoGraph (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

@[simp] theorem graphEdgeVec_mk_eq_basisTensor_add_basisTensor
    {dims : List ℕ}
    {u v : Idx dims} (huv : u ≠ v) :
    graphEdgeVec s(u, v) = basisTensor u + basisTensor v := by
  change graphEdgeVec s(u, v) = graphCoordVec u + graphCoordVec v
  exact graphEdgeVec_mk_eq_coord_add_coord (u := u) (v := v) huv

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

noncomputable def pairingRestWeightTwoGraph
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (u v : Fin C.K → Idx [n3, n4]) :
    SimpleGraph (Idx [n3, n4]) :=
  SimpleGraph.fromRel fun a b =>
    ∃ j : pairingRestIndex (C := C) head p, a = u j.1 ∧ b = v j.1

local instance instDecidableRelPairingRestWeightTwoGraph
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (u v : Fin C.K → Idx [n3, n4]) :
    DecidableRel
      (pairingRestWeightTwoGraph
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v).Adj := by
  classical
  infer_instance

theorem pairingRestTailSpan_eq_edgeVecSpan_of_weightTwo
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (u v : Fin C.K → Idx [n3, n4])
    (huv : ∀ i : Fin C.K, u i ≠ v i) :
    pairingRestTailSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        head (fun i => basisTensor (u i) + basisTensor (v i)) p
      =
    UniqueGames.SimpleGraph.edgeVecSpan
      (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v) := by
  classical
  let G :=
    pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v
  let tail : Fin C.K → Tensor [n3, n4] := fun i => basisTensor (u i) + basisTensor (v i)
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.2 ?_
    intro z hz
    rcases hz with ⟨j, rfl⟩
    have hadj : G.Adj (u j.1) (v j.1) := by
      change
        (SimpleGraph.fromRel
            (fun a b : Idx [n3, n4] =>
              ∃ j : pairingRestIndex (C := C) head p, a = u j.1 ∧ b = v j.1)).Adj
          (u j.1) (v j.1)
      rw [SimpleGraph.fromRel_adj]
      exact ⟨huv j.1, Or.inl ⟨j, rfl, rfl⟩⟩
    have hvec : tail j.1 = graphEdgeVec s(u j.1, v j.1) := by
      simpa [tail] using
        (graphEdgeVec_mk_eq_basisTensor_add_basisTensor (u := u j.1) (v := v j.1) (huv j.1)).symm
    change tail j.1 ∈ UniqueGames.SimpleGraph.edgeVecSpan G
    rw [hvec]
    exact Submodule.subset_span ⟨⟨s(u j.1, v j.1), by simpa [G] using G.mem_edgeSet.mpr hadj⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    intro z hz
    rcases hz with ⟨e, rfl⟩
    rcases e with ⟨e, he⟩
    rcases Quot.exists_rep e with ⟨ab, rfl⟩
    rcases ab with ⟨a, b⟩
    have hadj : G.Adj a b := G.mem_edgeSet.mp he
    change
      (SimpleGraph.fromRel
          (fun a b : Idx [n3, n4] =>
            ∃ j : pairingRestIndex (C := C) head p, a = u j.1 ∧ b = v j.1)).Adj
        a b at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨_, hrel | hrel⟩
    · rcases hrel with ⟨j, rfl, rfl⟩
      have hvec : graphEdgeVec s(u j.1, v j.1) = tail j.1 := by
        simpa [tail] using
          graphEdgeVec_mk_eq_basisTensor_add_basisTensor (u := u j.1) (v := v j.1) (huv j.1)
      change graphEdgeVec s(u j.1, v j.1) ∈
        pairingRestTailSpan
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      rw [hvec]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rcases hrel with ⟨j, hbu, hav⟩
      subst hbu
      subst hav
      have hvec : graphEdgeVec s(v j.1, u j.1) = tail j.1 := by
        simpa [tail, add_comm] using
          graphEdgeVec_mk_eq_basisTensor_add_basisTensor
            (u := v j.1) (v := u j.1) (huv j.1).symm
      change graphEdgeVec s(v j.1, u j.1) ∈
        pairingRestTailSpan
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      rw [hvec]
      exact Submodule.subset_span ⟨j, rfl⟩

theorem finrank_pairingRestTailSpan_eq_card_sub_card_components_of_weightTwo
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (u v : Fin C.K → Idx [n3, n4])
    (huv : ∀ i : Fin C.K, u i ≠ v i) :
    Module.finrank F2
      ↥(pairingRestTailSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        head (fun i => basisTensor (u i) + basisTensor (v i)) p)
      =
    Fintype.card (Idx [n3, n4])
      -
    Fintype.card
      (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v).ConnectedComponent := by
  classical
  rw [pairingRestTailSpan_eq_edgeVecSpan_of_weightTwo
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (u := u) (v := v) huv]
  exact
    UniqueGames.SimpleGraph.finrank_edgeVecSpan_eq_card_sub_card_components
      (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v)

theorem finrank_pairingRestTailSpan_eq_card_activeVertices_sub_card_activeComponents_of_weightTwo
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (u v : Fin C.K → Idx [n3, n4])
    (huv : ∀ i : Fin C.K, u i ≠ v i) :
    Module.finrank F2
      ↥(pairingRestTailSpan
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        head (fun i => basisTensor (u i) + basisTensor (v i)) p)
      =
    Fintype.card
      (UniqueGames.SimpleGraph.activeVertex
        (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v))
      -
    Fintype.card
      (UniqueGames.SimpleGraph.activeComponent
        (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v)) := by
  classical
  rw [pairingRestTailSpan_eq_edgeVecSpan_of_weightTwo
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (u := u) (v := v) huv]
  exact
    UniqueGames.SimpleGraph.finrank_edgeVecSpan_eq_card_activeVertices_sub_card_activeComponents
      (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v)

theorem finrank_pairingTailRelationSubmodule_eq_restCard_sub_card_sub_card_components_of_weightTwo
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (u v : Fin C.K → Idx [n3, n4])
    (huv : ∀ i : Fin C.K, u i ≠ v i) :
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        head (fun i => basisTensor (u i) + basisTensor (v i)) p)
      =
    Fintype.card (pairingRestIndex (C := C) head p)
      -
    (Fintype.card (Idx [n3, n4])
      -
    Fintype.card
      (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v).ConnectedComponent) := by
  rw [finrank_pairingTailRelationSubmodule_eq_restCard_sub_finrank_pairingRestTailSpan
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
    (p := p) (head := head) (tail := fun i => basisTensor (u i) + basisTensor (v i))]
  rw [finrank_pairingRestTailSpan_eq_card_sub_card_components_of_weightTwo
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (u := u) (v := v) huv]

theorem finrank_pairingTailRelationSubmodule_eq_restCard_sub_activeVertex_sub_activeComponent_of_weightTwo
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (p : Tensor [n2])
    (u v : Fin C.K → Idx [n3, n4])
    (huv : ∀ i : Fin C.K, u i ≠ v i) :
    Module.finrank F2
      ↥(pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        head (fun i => basisTensor (u i) + basisTensor (v i)) p)
      =
    Fintype.card (pairingRestIndex (C := C) head p)
      -
    (Fintype.card
      (UniqueGames.SimpleGraph.activeVertex
        (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v))
      -
    Fintype.card
      (UniqueGames.SimpleGraph.activeComponent
        (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v))) := by
  rw [finrank_pairingTailRelationSubmodule_eq_restCard_sub_finrank_pairingRestTailSpan
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
    (p := p) (head := head) (tail := fun i => basisTensor (u i) + basisTensor (v i))]
  rw [finrank_pairingRestTailSpan_eq_card_activeVertices_sub_card_activeComponents_of_weightTwo
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (u := u) (v := v) huv]

theorem finrank_inter_sliceKer_eq_card_pairingKilled_add_restCard_sub_card_sub_card_components_of_tensorConcat_weightTwo_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (u v : Fin C.K → Idx [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i =
          tensorConcat [n2] [n3, n4] (head i) (basisTensor (u i) + basisTensor (v i)))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (huv : ∀ i : Fin C.K, u i ≠ v i) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      =
    (pairingKilledFinset (C := C) head p).card
      +
    (Fintype.card (pairingRestIndex (C := C) head p)
      -
    (Fintype.card (Idx [n3, n4])
      -
    Fintype.card
      (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v).ConnectedComponent)) := by
  rw [finrank_inter_sliceKer_eq_card_pairingKilled_add_restCard_sub_finrank_pairingRestTailSpan_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
    (p := p) (head := head)
    (tail := fun i => basisTensor (u i) + basisTensor (v i))
    (hys := hys) (hCoreLI := hCoreLI)]
  rw [finrank_pairingRestTailSpan_eq_card_sub_card_components_of_weightTwo
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (u := u) (v := v) huv]

theorem finrank_inter_sliceKer_eq_card_pairingKilled_add_restCard_sub_activeVertex_sub_activeComponent_of_tensorConcat_weightTwo_of_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (u v : Fin C.K → Idx [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i =
          tensorConcat [n2] [n3, n4] (head i) (basisTensor (u i) + basisTensor (v i)))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (huv : ∀ i : Fin C.K, u i ≠ v i) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      =
    (pairingKilledFinset (C := C) head p).card
      +
    (Fintype.card (pairingRestIndex (C := C) head p)
      -
    (Fintype.card
      (UniqueGames.SimpleGraph.activeVertex
        (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v))
      -
    Fintype.card
      (UniqueGames.SimpleGraph.activeComponent
        (pairingRestWeightTwoGraph (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head p u v)))) := by
  rw [finrank_inter_sliceKer_eq_card_pairingKilled_add_restCard_sub_finrank_pairingRestTailSpan_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
    (p := p) (head := head)
    (tail := fun i => basisTensor (u i) + basisTensor (v i))
    (hys := hys) (hCoreLI := hCoreLI)]
  rw [finrank_pairingRestTailSpan_eq_card_activeVertices_sub_card_activeComponents_of_weightTwo
    (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (head := head) (p := p) (u := u) (v := v) huv]

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
