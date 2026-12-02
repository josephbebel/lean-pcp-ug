import PCP.BGHSV05.EccStar.Program.Rank.Indexed
import PCP.BGHSV05.EccStar.Program.FrontierStrongRoute

/-! The original explicit Spielman layer and recursive route use native indexed Tanner ranks. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman

noncomputable def frontierStrongTannerNeighbor : TannerNodeLookup ℕ :=
  fun p => strongIndexedTannerNeighbor (p.1.1, p.1.2, p.2)

theorem computableInPolyTime_frontierStrongTannerNeighbor :
    ComputableInPolyTime frontierStrongTannerNeighbor strongTannerNeighborEncoding encNat :=
  computableInPolyTime_strongIndexedTannerNeighbor.comp
    ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).fst'.prod
      ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).snd'.prod
        (ComputableInPolyTime.snd (encPair encNat encNat) encNat)))

theorem frontierStrongTannerNeighbor_eq {M K : ℕ}
    (hM : explicitStrongPaddedLayerSupply.threshold ≤ M) (hK : 2 * K = M)
    (v : Fin (explicitStrongPaddedLayer explicitStrongPaddedLayerSupply hM hK).n) (j : ℕ) :
    frontierStrongTannerNeighbor ((strongPaddedLayerIndex explicitStrongPaddedLayerSupply hM hK, v.val), j) =
      if h : j < strongFiberDegree then
        ((explicitStrongPaddedLayer explicitStrongPaddedLayerSupply hM hK).tannerGraph.neighborhood
          v ⟨j, h⟩).val
      else 0 := by
  let m := strongPaddedLayerIndex explicitStrongPaddedLayerSupply hM hK
  have hm : 2 ≤ m := (strongPaddedLayerIndex_spec explicitStrongPaddedLayerSupply hM hK).1
  exact strongIndexedTannerNeighbor_eq m hm rfl v j

theorem computableInPolyTime_explicitStrongLayerArgs :
    ComputableInPolyTime (strongLayerArgs explicitStrongPaddedLayerSupply frontierStrongTannerNeighbor)
      eccZeroAddressEncoding eccNodeArgumentsEncoding :=
  computableInPolyTime_strongLayerArgs _ computableInPolyTime_frontierStrongTannerNeighbor

theorem explicitStrongLayerArgs_eq {M K : ℕ} (hM : explicitStrongPaddedLayerSupply.threshold ≤ M)
    (hK : 2 * K = M) (i : ℕ) :
    strongLayerArgs explicitStrongPaddedLayerSupply frontierStrongTannerNeighbor (M, K, i) =
      circuitNodeArguments (explicitStrongPaddedLayer explicitStrongPaddedLayerSupply hM hK).encoderCircuit i :=
  strongLayerArgs_refines _ _ hM hK (frontierStrongTannerNeighbor_eq hM hK) i

theorem computableInPolyTime_explicitStrongRecursiveRoute :
    ComputableInPolyTime (strongRecursiveRoute explicitStrongPaddedLayerSupply frontierStrongTannerNeighbor)
      recursiveQueryEncoding recursiveQueryRouteEncoding :=
  computableInPolyTime_strongRecursiveRoute _ computableInPolyTime_frontierStrongTannerNeighbor

theorem explicitStrongRecursiveRoute_terminal (q : RecursiveQuery)
    (hr : (strongRecursiveRoute explicitStrongPaddedLayerSupply frontierStrongTannerNeighbor q).1 = none) :
    (strongRecursiveRoute explicitStrongPaddedLayerSupply frontierStrongTannerNeighbor q).2 =
      eccRecursiveNodeArgs explicitStrongRecursiveData q :=
  strongRecursiveRoute_terminal _ _ (fun _ _ hM hK => frontierStrongTannerNeighbor_eq hM hK) q hr

end PCP.BGHSV05
