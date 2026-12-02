import PCP.BGHSV05.EccStar.Program.Descriptor.Padded
import PCP.BGHSV05.EccStar.Program.Descriptor.StateBound
import PCP.BGHSV05.EccStar.Program.Rank.Lookup

/-! Exact gate queries for the systematic encoder exposed to the program writer. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.VariableLength
  Codes.Spielman.SharedBinaryEncoderCircuit

def eccPaddedDescriptor (n₀ : ℕ) (lookup : ℕ × ℕ → EccNodeDescriptor) :
    ℕ × ℕ → EccNodeDescriptor :=
  composeDescriptorLookup
    (fun a => eccZeroNodeCount (a, eccPaddedMessageWidth n₀ a))
    (fun p => zeroExtensionDescriptor (p.1, eccPaddedMessageWidth n₀ p.1, p.2))
    (fun p => lookup (p.1.size, p.2))
    (fun p => eccZeroOutputAddress (p.1, eccPaddedMessageWidth n₀ p.1, p.2))

def eccSystematicDescriptor (n₀ : ℕ) (lookup : ℕ × ℕ → EccNodeDescriptor) :
    ℕ × ℕ → EccNodeDescriptor :=
  parallelDescriptorLookup id (wireDescriptor id)
    (fun p => if p.1 = 0 then (0, none, []) else eccPaddedDescriptor n₀ lookup p)

theorem computableInPolyTime_eccSystematicDescriptor {n₀ : ℕ}
    {lookup : ℕ × ℕ → EccNodeDescriptor}
    (hlookup : ComputableInPolyTime lookup (encPair encNat encNat) eccNodeDescriptorEncoding) :
    ComputableInPolyTime (eccSystematicDescriptor n₀ lookup) (encPair encNat encNat)
      eccNodeDescriptorEncoding := by
  have hid := (ComputableInDegree.id' (enc := encNat)).computableInPolyTime
  have ha := ComputableInPolyTime.fst encNat encNat
  have hv := ComputableInPolyTime.snd encNat encNat
  have hwidth := computableInPolyTime_eccPaddedMessageWidth n₀
  have hpad := ha.prod ((hwidth.comp ha).prod hv)
  have hcount := computableInPolyTime_eccZeroNodeCount.comp (hid.prod hwidth)
  have hcore := hlookup.comp ((computableInPolyTime_eccCoreAddressSize.comp ha).prod hv)
  have hp := computableInPolyTime_composeDescriptorLookup hcount
    (computableInPolyTime_zeroExtensionDescriptor.comp hpad) hcore
    (computableInPolyTime_eccZeroOutputAddress.comp hpad)
  have hzero := ComputableInPolyTime.binary_lt' ha (ComputableInPolyTime.const 1)
  have hr := hzero.ite (ComputableInPolyTime.const (0, none, [])) hp
  exact computableInPolyTime_parallelDescriptorLookup hid (computableInPolyTime_wireDescriptor hid)
    (hr.of_enc_eq fun p => by simp [eccPaddedDescriptor, Function.comp_def])

theorem eccPaddedDescriptor_eq (D : StrongRecursiveData) {a : ℕ} (ha : 0 < a) (v : ℕ) :
    eccPaddedDescriptor D.n₀ (eccRecursiveNodeDescriptor D) (a, v) =
      circuitNodeDescriptor (spielmanCircuit D a) v := by
  let b := messageLength D.n₀ (Nat.log2 a + 1)
  let C := recursiveCircuit D.encoderData (Nat.log2 a + 1)
  let hpad : a ≤ b := (spielman_message_bounds D ha).1
  have hb : eccPaddedMessageWidth D.n₀ a = b := eccPaddedArgsQuery_eq D ha
  rw [spielmanCircuit, dite_eq_right ha.ne', circuitNodeDescriptor_castOutputs]
  unfold eccPaddedDescriptor
  apply composeDescriptorLookup_refines (zeroExtendCircuit hpad) C a _ _ _ _ v
  · rw [hb, zeroExtendCircuit_nNodes_exact]
  · intro i
    change zeroExtensionDescriptor (a, eccPaddedMessageWidth D.n₀ a, i) = _
    rw [hb, zeroExtensionDescriptor_eq hpad]
  · intro i
    change circuitNodeDescriptor (recursiveCircuit D.encoderData a.size) i = _
    rw [eccSize_eq_succ_log2 ha.ne']
  · intro i
    change eccZeroOutputAddress (a, eccPaddedMessageWidth D.n₀ a, i) = _
    rw [hb]
    by_cases hi : i < b
    · exact (eccZeroOutputAddress_eq hpad ⟨i, hi⟩).trans
        (circuitOutputTable_getD (zeroExtendCircuit hpad) ⟨i, hi⟩).symm
    · rw [circuitOutputTable_getD_default _ (Nat.le_of_not_gt hi)]
      have hia : ¬ i < a := fun h => hi (h.trans_le hpad)
      simp [eccZeroOutputAddress, hi, hia]

theorem eccSystematicDescriptor_eq (D : StrongRecursiveData) (a v : ℕ) :
    eccSystematicDescriptor D.n₀ (eccRecursiveNodeDescriptor D) (a, v) =
      circuitNodeDescriptor (spielmanSystematicCircuit D a) v := by
  unfold eccSystematicDescriptor spielmanSystematicCircuit
  apply parallelDescriptorLookup_refines (wireCircuit id) (spielmanCircuit D a) a rfl
    (wireDescriptor_eq id id a rfl) _ v
  intro i
  by_cases ha : a = 0
  · subst a
    simp [spielmanCircuit, spielmanBlockLength, circuitNodeDescriptor, castOutputs, wireCircuit]
  · simpa only [ha, ite_false] using eccPaddedDescriptor_eq D (Nat.pos_of_ne_zero ha) i

theorem eccSystematicDescriptor_eq_of_strongRoute (F : StrongPaddedLayerSupply)
    (neighbor : TannerNodeLookup ℕ)
    (hn : ∀ M K (hM : F.threshold ≤ M) (hK : 2 * K = M)
      (v : Fin (explicitStrongPaddedLayer F hM hK).n) j,
      neighbor ((strongPaddedLayerIndex F hM hK, v.val), j) =
        if h : j < strongFiberDegree then
          ((explicitStrongPaddedLayer F hM hK).tannerGraph.neighborhood v ⟨j, h⟩).val
        else 0)
    (a v : ℕ) :
    eccSystematicDescriptor (strongRecursiveDataOfSupply F).n₀
      (recursiveDescriptorQueryAnswer (strongRecursiveDescriptorRoute F neighbor)) (a, v) =
      circuitNodeDescriptor (spielmanSystematicCircuit (strongRecursiveDataOfSupply F) a) v := by
  have he : recursiveDescriptorQueryAnswer (strongRecursiveDescriptorRoute F neighbor) =
      eccRecursiveNodeDescriptor (strongRecursiveDataOfSupply F) := by
    funext q
    apply eccRecursiveDescriptorQueryAnswer_exact
    exact strongRecursiveLocalDescriptorLookup_eq F (strongLayerDescriptor F neighbor)
      fun M K hM hK => strongLayerDescriptor_refines F neighbor hM hK (hn M K hM hK)
  rw [he, eccSystematicDescriptor_eq]

theorem recursiveChildRoute_charge (p : RecursiveQuery × RecursiveLevelMetadata)
    (f : RecursiveChildLayout) (a : ℕ) (hr : recursiveChildRoute p = some (f, a)) :
    a + recursiveChildOffset f ≤ p.1.2 := by
  unfold recursiveChildRoute at hr
  dsimp only at hr
  by_cases hfit : 0 < p.1.1 ∧ recursiveChildOffset p.2.1 ≤ p.1.2 ∧
      p.1.2 < recursiveChildOffset p.2.1 + p.2.2
  · rw [ite_eq_left hfit] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact (Nat.sub_add_cancel hfit.2.1).le
  · rw [ite_eq_right hfit] at hr
    cases hr

theorem eccRecursiveDescriptorRoute_charge (D : StrongRecursiveData)
    (localLookup : RecursiveQuery → EccNodeDescriptor) (q : RecursiveQuery)
    (f : RecursiveChildLayout) (a : ℕ)
    (hr : (eccRecursiveDescriptorRoute D localLookup q).1 = some (f, a)) :
    a + recursiveChildOffset f ≤ q.2 := by
  have hchild : eccRecursiveChildRoute D q = some (f, a) := by
    by_cases hf : eccRecursiveQueryFastPath q
    · simp [eccRecursiveDescriptorRoute, hf] at hr
    · by_cases hk : q.1 = 0
      · simp [eccRecursiveDescriptorRoute, hf, hk] at hr
      · cases hc : eccRecursiveChildRoute D q <;>
          simp_all [eccRecursiveDescriptorRoute]
  unfold eccRecursiveChildRoute at hchild
  by_cases hf : eccRecursiveQueryFastPath q
  · simp [hf] at hchild
  · rw [ite_eq_right hf] at hchild
    exact recursiveChildRoute_charge _ f a hchild

theorem computableInPolyTime_explicitRecursiveNodeDescriptor :
    ComputableInPolyTime (eccRecursiveNodeDescriptor explicitStrongRecursiveData)
      recursiveQueryEncoding eccNodeDescriptorEncoding := by
  let F := explicitStrongPaddedLayerSupply
  let neighbor := frontierStrongTannerNeighbor
  let localLookup := strongRecursiveLocalDescriptorLookup F (strongLayerDescriptor F neighbor)
  have hroute := computableInPolyTime_strongRecursiveDescriptorRoute F
    computableInPolyTime_frontierStrongTannerNeighbor
  have h := computableInPolyTime_recursiveDescriptorQueryAnswer_of_charge hroute
    (eccRecursiveDescriptorRoute_charge (strongRecursiveDataOfSupply F) localLookup)
  refine h.of_enc_eq (g := eccRecursiveNodeDescriptor explicitStrongRecursiveData) fun q => ?_
  apply congrArg eccNodeDescriptorEncoding
  symm
  apply eccRecursiveDescriptorQueryAnswer_exact
  exact strongRecursiveLocalDescriptorLookup_eq F (strongLayerDescriptor F neighbor)
    fun _ _ hM hK => strongLayerDescriptor_refines F neighbor hM hK
      (frontierStrongTannerNeighbor_eq hM hK)

theorem computableInPolyTime_explicitSystematicDescriptor :
    ComputableInPolyTime (eccSystematicDescriptor explicitStrongRecursiveData.n₀
      (eccRecursiveNodeDescriptor explicitStrongRecursiveData))
      (encPair encNat encNat) eccNodeDescriptorEncoding :=
  computableInPolyTime_eccSystematicDescriptor computableInPolyTime_explicitRecursiveNodeDescriptor

end PCP.BGHSV05
