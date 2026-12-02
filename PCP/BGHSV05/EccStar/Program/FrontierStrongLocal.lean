import PCP.BGHSV05.EccStar.Program.FrontierRecursiveLocal
import PCP.BGHSV05.EccStar.Program.FrontierStrongSeed

/-! The nonchild recursion route reduces to local padded-layer node descriptors. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman

theorem strongLayerOutputAddress_eq_all (F : StrongPaddedLayerSupply)
    {M K : ℕ} (hM : F.threshold ≤ M) (hK : 2 * K = M) (i : ℕ) :
    strongLayerOutputAddress F (M, K, i) =
      (circuitOutputTable (explicitStrongPaddedLayer F hM hK).encoderCircuit).getD i 0 := by
  by_cases hi : i < K
  · let j : Fin K := ⟨i, hi⟩
    rw [show i = j.val from rfl, circuitOutputTable_getD]
    exact explicitStrongPaddedLayer_outputAddress F hM hK j
  · rw [circuitOutputTable_getD_default _ (Nat.le_of_not_gt hi)]
    have hfit := (strongPaddedLayerIndex_spec F hM hK).2.2
    rw [← firstStrongLayerLevel_eq F hM hK] at hfit
    have hn : ¬ i < F.q * strongExpanderVertexCount (firstStrongLayerLevel M) :=
      fun h => hi (h.trans_le hfit)
    simp [strongLayerOutputAddress, paddedLayerOutputAddress, hi, hn]

noncomputable def strongLevelFromChildWidth (F : StrongPaddedLayerSupply) (m : ℕ) : ℕ :=
  m.size - (strongRecursiveDataOfSupply F).n₀.size

theorem strongLevelFromChildWidth_message (F : StrongPaddedLayerSupply) (k : ℕ) :
    strongLevelFromChildWidth F (messageLength (strongRecursiveDataOfSupply F).n₀ k) = k := by
  let D := strongRecursiveDataOfSupply F
  change (messageLength D.n₀ k).size - D.n₀.size = k
  rw [messageLength, ← Nat.shiftLeft_eq, Nat.size_shiftLeft D.n₀_pos.ne']
  omega

theorem computableInPolyTime_strongLevelFromChildWidth (F : StrongPaddedLayerSupply) :
    ComputableInPolyTime (strongLevelFromChildWidth F) encNat encUnary := by
  exact (computableInO_eccUnarySub.computableInPolyTime .self .self).comp
    (computableInPolyTime_eccCoreAddressSize_unary.prod
      (ComputableInPolyTime.const (strongRecursiveDataOfSupply F).n₀.size))

noncomputable def strongRecursiveLocalLookup (F : StrongPaddedLayerSupply)
    (layerLookup : EccZeroAddress → EccNodeArguments) (q : RecursiveQuery) : EccNodeArguments :=
  recursiveLevelLocalLookup
    (fun p => layerLookup (p.1.2.1, p.1.1, p.2))
    (fun p => layerLookup (p.1.2.2.1, p.1.2.1, p.2))
    (fun p => strongLayerOutputAddress F (p.1.2.1, p.1.1, p.2))
    (fun p => strongRecursiveOutputAddress F (strongLevelFromChildWidth F p.1.1, p.2))
    (strongRecursiveOutputInput F (min q.2.size q.1, q.2))

theorem computableInPolyTime_strongRecursiveLocalLookup (F : StrongPaddedLayerSupply)
    {layerLookup : EccZeroAddress → EccNodeArguments}
    (hlookup : ComputableInPolyTime layerLookup eccZeroAddressEncoding eccNodeArgumentsEncoding) :
    ComputableInPolyTime (strongRecursiveLocalLookup F layerLookup) recursiveQueryEncoding
      eccNodeArgumentsEncoding := by
  have hh := ComputableInPolyTime.fst recursiveOutputLayoutEncoding encNat
  have hi := ComputableInPolyTime.snd recursiveOutputLayoutEncoding encNat
  have ha := hh.snd'.fst'.prod (hh.fst'.prod hi)
  have hc := hh.snd'.snd'.fst'.prod (hh.snd'.fst'.prod hi)
  have hout := (computableInPolyTime_strongLayerOutputAddress F).comp ha
  have hlev := (computableInPolyTime_strongLevelFromChildWidth F).comp hh.fst'
  have hL := (computableInPolyTime_strongRecursiveOutputAddress F).comp (hlev.prod hi)
  have h := computableInPolyTime_recursiveLevelLocalLookup
    (hlookup.comp ha) (hlookup.comp hc) hout hL
  have hprep := (computableInPolyTime_strongRecursiveOutputInput F).comp
    (computableInPolyTime_recursiveBoundedLevel.prod (ComputableInPolyTime.snd encNat encNat))
  exact h.comp hprep

theorem strongRecursiveLocalLookup_eq (F : StrongPaddedLayerSupply)
    (layerLookup : EccZeroAddress → EccNodeArguments)
    (hlayer : ∀ M K (hM : F.threshold ≤ M) (hK : 2 * K = M) i,
      layerLookup (M, K, i) =
        circuitNodeArguments (explicitStrongPaddedLayer F hM hK).encoderCircuit i)
    (q : RecursiveQuery) (hpos : 0 < q.1) (hslow : ¬ eccRecursiveQueryFastPath q)
    (hchild : eccRecursiveChildRoute (strongRecursiveDataOfSupply F) q = none) :
    strongRecursiveLocalLookup F layerLookup q = eccRecursiveNodeArgs (strongRecursiveDataOfSupply F) q := by
  let D := strongRecursiveDataOfSupply F
  have hk := eccRecursiveQueryBounded_clock hslow
  rw [length_encNat_eq_size] at hk
  rcases q with ⟨k, v⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  let m := messageLength D.n₀ k
  let m' := messageLength D.n₀ (k + 1)
  let block := blockLength D.n₀ k
  let A := (D.encoderData.reductionA k).circuit
  let L := recursiveCircuit D.encoderData k
  let C := (D.encoderData.reductionC k).circuit
  have hM₁ : F.threshold ≤ m' := strongSupply_threshold_le_message F (k + 1)
  have hK₁ : 2 * m = m' := (messageLength_succ D.n₀ k).symm
  have hM₂ : F.threshold ≤ block := by
    unfold block
    rw [blockLength_eq_messageLength_succ_succ]
    exact strongSupply_threshold_le_message F (k + 2)
  have hK₂ : 2 * m' = block := by
    unfold m' block
    rw [blockLength_eq_messageLength_succ_succ]
    exact (messageLength_succ D.n₀ (k + 1)).symm
  have hno : ¬ (recursiveChildOffset (m, m', A.nNodes) ≤ v ∧
      v < recursiveChildOffset (m, m', A.nNodes) + L.nNodes) := by
    intro hinterval
    unfold eccRecursiveChildRoute at hchild
    rw [ite_eq_right hslow] at hchild
    change (if 0 < k + 1 ∧ recursiveChildOffset (m, m', A.nNodes) ≤ v ∧
      v < recursiveChildOffset (m, m', A.nNodes) + L.nNodes then
        some ((m, m', A.nNodes), v - recursiveChildOffset (m, m', A.nNodes)) else none) =
      none at hchild
    simp [hinterval] at hchild
  unfold strongRecursiveLocalLookup
  rw [Nat.min_eq_right hk, eccRecursiveNodeArgs_eq_circuitNodeArguments, recursiveCircuit,
    circuitNodeArguments_castOutputs]
  let g : RecursiveOutputLayout := (m, m', block, A.nNodes, L.nNodes)
  change recursiveLevelLocalLookup _ _ _ _ (g, v) = circuitNodeArguments (recursiveStep A L C) v
  apply recursiveLevelLocalLookup_refines A L C _ _ _ _ v _ _ _ _ hno
  · exact hlayer m' m hM₁ hK₁
  · exact hlayer block m' hM₂ hK₂
  · exact strongLayerOutputAddress_eq_all F hM₁ hK₁
  · intro i
    change strongRecursiveOutputAddress F (strongLevelFromChildWidth F m, i) =
      (circuitOutputTable L).getD i 0
    rw [strongLevelFromChildWidth_message F]
    exact strongRecursiveOutputAddress_eq F k i

noncomputable def strongRecursiveLocalDescriptorLookup (F : StrongPaddedLayerSupply)
    (layerLookup : EccZeroAddress → EccNodeDescriptor) (q : RecursiveQuery) : EccNodeDescriptor :=
  recursiveLevelLocalDescriptorLookup
    (fun p => layerLookup (p.1.2.1, p.1.1, p.2))
    (fun p => layerLookup (p.1.2.2.1, p.1.2.1, p.2))
    (fun p => strongLayerOutputAddress F (p.1.2.1, p.1.1, p.2))
    (fun p => strongRecursiveOutputAddress F (strongLevelFromChildWidth F p.1.1, p.2))
    (strongRecursiveOutputInput F (min q.2.size q.1, q.2))

theorem computableInPolyTime_strongRecursiveLocalDescriptorLookup (F : StrongPaddedLayerSupply)
    {layerLookup : EccZeroAddress → EccNodeDescriptor}
    (hlookup : ComputableInPolyTime layerLookup eccZeroAddressEncoding eccNodeDescriptorEncoding) :
    ComputableInPolyTime (strongRecursiveLocalDescriptorLookup F layerLookup) recursiveQueryEncoding
      eccNodeDescriptorEncoding := by
  have hh := ComputableInPolyTime.fst recursiveOutputLayoutEncoding encNat
  have hi := ComputableInPolyTime.snd recursiveOutputLayoutEncoding encNat
  have ha := hh.snd'.fst'.prod (hh.fst'.prod hi)
  have hc := hh.snd'.snd'.fst'.prod (hh.snd'.fst'.prod hi)
  have hout := (computableInPolyTime_strongLayerOutputAddress F).comp ha
  have hlev := (computableInPolyTime_strongLevelFromChildWidth F).comp hh.fst'
  have hL := (computableInPolyTime_strongRecursiveOutputAddress F).comp (hlev.prod hi)
  have h := computableInPolyTime_recursiveLevelLocalDescriptorLookup
    (hlookup.comp ha) (hlookup.comp hc) hout hL
  have hprep := (computableInPolyTime_strongRecursiveOutputInput F).comp
    (computableInPolyTime_recursiveBoundedLevel.prod (ComputableInPolyTime.snd encNat encNat))
  exact h.comp hprep

theorem strongRecursiveLocalDescriptorLookup_eq (F : StrongPaddedLayerSupply)
    (layerLookup : EccZeroAddress → EccNodeDescriptor)
    (hlayer : ∀ M K (hM : F.threshold ≤ M) (hK : 2 * K = M) i,
      layerLookup (M, K, i) =
        circuitNodeDescriptor (explicitStrongPaddedLayer F hM hK).encoderCircuit i)
    (q : RecursiveQuery) (hpos : 0 < q.1) (hslow : ¬ eccRecursiveQueryFastPath q)
    (hchild : eccRecursiveChildRoute (strongRecursiveDataOfSupply F) q = none) :
    strongRecursiveLocalDescriptorLookup F layerLookup q = eccRecursiveNodeDescriptor (strongRecursiveDataOfSupply F) q := by
  let D := strongRecursiveDataOfSupply F
  have hk := eccRecursiveQueryBounded_clock hslow
  rw [length_encNat_eq_size] at hk
  rcases q with ⟨k, v⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  let m := messageLength D.n₀ k
  let m' := messageLength D.n₀ (k + 1)
  let block := blockLength D.n₀ k
  let A := (D.encoderData.reductionA k).circuit
  let L := recursiveCircuit D.encoderData k
  let C := (D.encoderData.reductionC k).circuit
  have hM₁ : F.threshold ≤ m' := strongSupply_threshold_le_message F (k + 1)
  have hK₁ : 2 * m = m' := (messageLength_succ D.n₀ k).symm
  have hM₂ : F.threshold ≤ block := by
    unfold block
    rw [blockLength_eq_messageLength_succ_succ]
    exact strongSupply_threshold_le_message F (k + 2)
  have hK₂ : 2 * m' = block := by
    unfold m' block
    rw [blockLength_eq_messageLength_succ_succ]
    exact (messageLength_succ D.n₀ (k + 1)).symm
  have hno : ¬ (recursiveChildOffset (m, m', A.nNodes) ≤ v ∧
      v < recursiveChildOffset (m, m', A.nNodes) + L.nNodes) := by
    intro hinterval
    unfold eccRecursiveChildRoute at hchild
    rw [ite_eq_right hslow] at hchild
    change (if 0 < k + 1 ∧ recursiveChildOffset (m, m', A.nNodes) ≤ v ∧
      v < recursiveChildOffset (m, m', A.nNodes) + L.nNodes then
        some ((m, m', A.nNodes), v - recursiveChildOffset (m, m', A.nNodes)) else none) =
      none at hchild
    simp [hinterval] at hchild
  unfold strongRecursiveLocalDescriptorLookup eccRecursiveNodeDescriptor
  rw [Nat.min_eq_right hk, recursiveCircuit,
    circuitNodeDescriptor_castOutputs]
  let g : RecursiveOutputLayout := (m, m', block, A.nNodes, L.nNodes)
  change recursiveLevelLocalDescriptorLookup _ _ _ _ (g, v) = circuitNodeDescriptor (recursiveStep A L C) v
  apply recursiveLevelLocalDescriptorLookup_refines A L C _ _ _ _ v _ _ _ _ hno
  · exact hlayer m' m hM₁ hK₁
  · exact hlayer block m' hM₂ hK₂
  · exact strongLayerOutputAddress_eq_all F hM₁ hK₁
  · intro i
    change strongRecursiveOutputAddress F (strongLevelFromChildWidth F m, i) =
      (circuitOutputTable L).getD i 0
    rw [strongLevelFromChildWidth_message F]
    exact strongRecursiveOutputAddress_eq F k i

end PCP.BGHSV05
