import PCP.BGHSV05.EccStar.Program.FrontierPaddedArgs
import PCP.BGHSV05.EccStar.Program.FrontierStrongLocal
import PCP.BGHSV05.EccStar.Program.Descriptor.Padded

/-! The recursive route using exact descriptors of the strong padded layers. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman

noncomputable def strongRecursiveRoute (F : StrongPaddedLayerSupply)
    (neighbor : TannerNodeLookup ℕ) (q : RecursiveQuery) : RecursiveQueryRoute :=
  eccRecursiveRoute (strongRecursiveDataOfSupply F)
    (strongRecursiveLocalLookup F (strongLayerArgs F neighbor)) q

theorem computableInPolyTime_strongRecursiveRoute (F : StrongPaddedLayerSupply)
    {neighbor : TannerNodeLookup ℕ}
    (hn : ComputableInPolyTime neighbor strongTannerNeighborEncoding encNat) :
    ComputableInPolyTime (strongRecursiveRoute F neighbor) recursiveQueryEncoding
      recursiveQueryRouteEncoding :=
  computableInPolyTime_eccRecursiveRoute _
    (computableInPolyTime_eccRecursiveLevelMetadata _
      (computableInPolyTime_eccReductionANodeCount_supply F)
      (computableInPolyTime_eccReductionCNodeCount_supply F))
    (computableInPolyTime_strongRecursiveLocalLookup F
      (computableInPolyTime_strongLayerArgs F hn))

theorem strongRecursiveRoute_terminal (F : StrongPaddedLayerSupply)
    (neighbor : TannerNodeLookup ℕ)
    (hn : ∀ M K (hM : F.threshold ≤ M) (hK : 2 * K = M)
      (v : Fin (explicitStrongPaddedLayer F hM hK).n) j,
      neighbor ((strongPaddedLayerIndex F hM hK, v.val), j) =
        if h : j < strongFiberDegree then
          ((explicitStrongPaddedLayer F hM hK).tannerGraph.neighborhood v ⟨j, h⟩).val
        else 0)
    (q : RecursiveQuery) (hr : (strongRecursiveRoute F neighbor q).1 = none) :
    (strongRecursiveRoute F neighbor q).2 = eccRecursiveNodeArgs (strongRecursiveDataOfSupply F) q := by
  apply eccRecursiveRoute_terminal _ _ q hr
  exact strongRecursiveLocalLookup_eq F (strongLayerArgs F neighbor)
    fun M K hM hK => strongLayerArgs_refines F neighbor hM hK (hn M K hM hK)

noncomputable def strongRecursiveDescriptorRoute (F : StrongPaddedLayerSupply)
    (neighbor : TannerNodeLookup ℕ) (q : RecursiveQuery) : RecursiveQueryRouteFor EccNodeDescriptor :=
  eccRecursiveDescriptorRoute (strongRecursiveDataOfSupply F)
    (strongRecursiveLocalDescriptorLookup F (strongLayerDescriptor F neighbor)) q

theorem computableInPolyTime_strongRecursiveDescriptorRoute (F : StrongPaddedLayerSupply)
    {neighbor : TannerNodeLookup ℕ}
    (hn : ComputableInPolyTime neighbor strongTannerNeighborEncoding encNat) :
    ComputableInPolyTime (strongRecursiveDescriptorRoute F neighbor) recursiveQueryEncoding
      (recursiveQueryRouteEncodingFor eccNodeDescriptorEncoding) :=
  computableInPolyTime_eccRecursiveDescriptorRoute _
    (computableInPolyTime_eccRecursiveLevelMetadata _
      (computableInPolyTime_eccReductionANodeCount_supply F)
      (computableInPolyTime_eccReductionCNodeCount_supply F))
    (computableInPolyTime_strongRecursiveLocalDescriptorLookup F
      (computableInPolyTime_strongLayerDescriptor F hn))

theorem strongRecursiveDescriptorRoute_terminal (F : StrongPaddedLayerSupply)
    (neighbor : TannerNodeLookup ℕ)
    (hn : ∀ M K (hM : F.threshold ≤ M) (hK : 2 * K = M)
      (v : Fin (explicitStrongPaddedLayer F hM hK).n) j,
      neighbor ((strongPaddedLayerIndex F hM hK, v.val), j) =
        if h : j < strongFiberDegree then
          ((explicitStrongPaddedLayer F hM hK).tannerGraph.neighborhood v ⟨j, h⟩).val
        else 0)
    (q : RecursiveQuery) (hr : (strongRecursiveDescriptorRoute F neighbor q).1 = none) :
    (strongRecursiveDescriptorRoute F neighbor q).2 = eccRecursiveNodeDescriptor (strongRecursiveDataOfSupply F) q := by
  apply eccRecursiveDescriptorRoute_terminal _ _ q hr
  exact strongRecursiveLocalDescriptorLookup_eq F (strongLayerDescriptor F neighbor)
    fun M K hM hK => strongLayerDescriptor_refines F neighbor hM hK (hn M K hM hK)

end PCP.BGHSV05
