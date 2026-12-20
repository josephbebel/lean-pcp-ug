import PCP.HarshaSudan.Encoded.Graph.FrontierRouting
import PCP.HarshaSudan.Encoded.CNF.FrontierRoutingAddresses
import PCP.BenSassonSudan.Routing.FrontierWire
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# Initial rows of the routing tables

The source CNF's leaf layout determines the initial rows of the Beneš-style routing network.
`frontierSourceRoutingHistory` constructs the initial tables from the source inverse and runs
routing for `k - 1` stages.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

/-- Read the padded big-endian address directly from the unary index. -/
def frontierSourceRoutingAddress (z : List Bool) : List Bool :=
  (Cslib.BitString.lowBits (UniqueGames.DKKMS.wirePairPrefix z).length
    (UniqueGames.DKKMS.wirePairSuffix z).length).reverse

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRoutingAddress_computableInPolyTime :
    ComputableInPolyTime frontierSourceRoutingAddress encBits encBits :=
  bitsReverse.comp (bitsLow (length_bits.comp wirePairPrefix_computableInPolyTime)
    (unary_to_binary.comp (length_bits.comp wirePairSuffix_computableInPolyTime)))

theorem frontierSourceRoutingAddress_reflect (width : List Bool) (i : ℕ)
    (hi : i < 2 ^ width.length) :
    frontierSourceRoutingAddress (wirePair width (List.replicate i true)) =
      PCP.BenSassonSudan.routingAddressWord width.length ⟨i, hi⟩ := by
  simp only [frontierSourceRoutingAddress, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair, List.length_replicate,
    Cslib.BitString.lowBits, PCP.BenSassonSudan.routingAddressWord]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getElem_reverse, PCP.BenSassonSudan.wordOfNat]

/-- The fixed-width, big-endian routing address on input `wirePair width unaryAddress`. -/
def sourceRoutingAddress := frontierSourceRoutingAddress

theorem sourceRoutingAddress_reflect (width : List Bool) (i : ℕ)
    (hi : i < 2 ^ width.length) :
    sourceRoutingAddress (wirePair width (List.replicate i true)) =
      PCP.BenSassonSudan.routingAddressWord width.length ⟨i, hi⟩ :=
  frontierSourceRoutingAddress_reflect width i hi

theorem sourceRoutingAddress_length (width index : List Bool) :
    (sourceRoutingAddress (wirePair width index)).length = width.length := by
  simp only [sourceRoutingAddress, frontierSourceRoutingAddress, wirePairPrefix_wirePair,
    Cslib.BitString.lowBits, List.length_reverse, List.length_map, List.length_range]

open PCP.BenSassonSudan in
/-- Assemble the initial tables directly from the numbered inverse, then serialize the routed tables. -/
def frontierSourceRoutingHistoryFromInverse (C scale : ℕ)
    (inverse : List Bool → ℕ → ℕ) (source : List Bool) : List Bool :=
  let k := frontierSourceCubeDimension C scale source
  let seed := frontierRoutingSeed k (2 ^ k) (inverse source)
  routingWireHistory ((routingFrontierHistoryStep^[k - 1]) seed)

open PCP.BenSassonSudan Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceRoutingHistoryFromInverse_computableInPolyTime (C scale : ℕ)
    {inverse : List Bool → ℕ → ℕ}
    (hi : ComputableInPolyTime (fun p : List Bool × ℕ => inverse p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encUnary) :
    ComputableInPolyTime (frontierSourceRoutingHistoryFromInverse C scale inverse) encBits encBits := by
  have hw := frontierSourceCubeDimension_computableInPolyTime C scale
  have hn := frontierSourceCubeCount_computableInPolyTime C scale
  have hseed : ComputableInPolyTime (fun source =>
      frontierRoutingSeed (frontierSourceCubeDimension C scale source)
        (2 ^ frontierSourceCubeDimension C scale source) (inverse source))
      encBits routingHistoryEncoding :=
    frontierRoutingSeed_computableInPolyTime hw hn hi
  have hfuel : ComputableInPolyTime (fun source => frontierSourceCubeDimension C scale source - 1)
      encBits encUnary := unary_sub' hw (const 1)
  have hrun := routingFrontierIter_serialized_computableInPolyTime.comp (hseed.prod hfuel)
  exact hrun.of_enc_eq fun _ => rfl

open PCP.BenSassonSudan in
theorem frontierSourceRoutingHistoryFromInverse_reflect (C scale : ℕ) (source : List Bool)
    (hk : layoutBudget (frontierLayoutCNF source) ≤
      2 ^ frontierSourceCubeDimension C scale source)
    (inverse : List Bool → ℕ → ℕ) :
    let k := frontierSourceCubeDimension C scale source
    let φ := frontierLayoutCNF source
    let g := (routingAddressEquiv k).permCongr (CnfAlloc.routingPerm φ k hk).symm
    letI : NeZero k := ⟨Nat.ne_of_gt (CnfAlloc.k_pos _ hk)⟩
    (∀ i : Fin (2 ^ k), inverse source i = (g i).val) →
      frontierSourceRoutingHistoryFromInverse C scale inverse source =
        routingWireHistory (routingCanonicalHistory k
          ((routingCanonicalStep (k := k))^[k - 1] ((Equiv.refl _, g), []))) := by
  let k := frontierSourceCubeDimension C scale source
  let : NeZero k := ⟨Nat.ne_of_gt (CnfAlloc.k_pos _ hk)⟩
  dsimp only
  intro hi
  rw [frontierSourceRoutingHistoryFromInverse]
  dsimp only
  rw [frontierRoutingSeed_canonical _ _ hi, routingFrontierHistoryIter_canonical]

/-- Compute the source routing history directly from the serialized CNF. -/
def frontierSourceRoutingHistory (C scale : ℕ) (w : List Bool) : List Bool :=
  frontierSourceRoutingHistoryFromInverse C scale (frontierSourceInverse C scale) w

open Turing.MultiTapeTM in
theorem frontierSourceRoutingHistory_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (frontierSourceRoutingHistory C scale) encBits encBits :=
  frontierSourceRoutingHistoryFromInverse_computableInPolyTime C scale
    (frontierSourceInverse_computableInPolyTime C scale)

open PCP.BenSassonSudan in
theorem frontierSourceInverse_rank (C scale : ℕ) (w : List Bool)
    (hk : layoutBudget (frontierLayoutCNF w) ≤
      2 ^ frontierSourceCubeDimension C scale w) :
    let k := frontierSourceCubeDimension C scale w
    let φ := frontierLayoutCNF w
    let g := (routingAddressEquiv k).permCongr (CnfAlloc.routingPerm φ k hk).symm
    ∀ i : Fin (2 ^ k), frontierSourceInverse C scale w i = (g i).val := by
  dsimp only
  intro i
  let φ := frontierLayoutCNF w
  let k := frontierSourceCubeDimension C scale w
  have hspec := CnfAlloc.srcInv_spec φ k hk i.val i.isLt
  rw [frontierSourceInverse_eq_layout]
  change CnfAlloc.srcInv φ k i.val =
    wnum (wordOfNat k (CnfAlloc.srcInv φ k (wnum (wordOfNat k i.val))))
  rw [wnum_wordOfNat i.isLt, wnum_wordOfNat hspec.1]


open PCP.BenSassonSudan in
theorem frontierSourceRoutingHistory_reflect (C scale : ℕ) (w : List Bool)
    (hk : layoutBudget (frontierLayoutCNF w) ≤
      2 ^ frontierSourceCubeDimension C scale w) :
    let k := frontierSourceCubeDimension C scale w
    let φ := frontierLayoutCNF w
    let g := (routingAddressEquiv k).permCongr (CnfAlloc.routingPerm φ k hk).symm
    letI : NeZero k := ⟨Nat.ne_of_gt (CnfAlloc.k_pos _ hk)⟩
    frontierSourceRoutingHistory C scale w =
      routingWireHistory (routingCanonicalHistory k
        ((routingCanonicalStep (k := k))^[k - 1] ((Equiv.refl _, g), []))) := by
  exact frontierSourceRoutingHistoryFromInverse_reflect C scale w hk _
    (frontierSourceInverse_rank C scale w hk)

end
end PCP.HarshaSudan
