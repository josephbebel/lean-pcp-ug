import PCP.BGHSV05.EccStar.Program.FrontierRecursiveMetadata
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

/-! Exact native node counts for the padded strong-expander reductions. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

noncomputable abbrev strongLayerEdgeCoefficient := strongFiberDegree * (5 * strongFiberQ)

noncomputable def ceilStrongLayerQuotient (M : ℕ) : ℕ :=
  (2 * M + strongLayerEdgeCoefficient - 1) / strongLayerEdgeCoefficient

noncomputable def ceilStrongLayerRoot (M : ℕ) : ℕ :=
  let n := ceilStrongLayerQuotient M
  if n = 0 then 0 else (n - 1).sqrt + 1

/-- The first level with enough edges is a rounded-up square root.
If any level fits the layer's check budget, this first level also fits it. -/
noncomputable def firstStrongLayerLevel (M : ℕ) : ℕ := max 2 (ceilStrongLayerRoot M)

theorem ceilStrongLayerQuotient_le_iff (M n : ℕ) :
    ceilStrongLayerQuotient M ≤ n ↔ 2 * M ≤ n * strongLayerEdgeCoefficient := by
  have hp : 0 < strongLayerEdgeCoefficient :=
    Nat.mul_pos strongFiberDegree_pos (Nat.mul_pos (by decide) strongFiberQ_pos)
  unfold ceilStrongLayerQuotient
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul n strongLayerEdgeCoefficient]
  omega

theorem ceilStrongLayerRoot_le_iff (M m : ℕ) :
    ceilStrongLayerRoot M ≤ m ↔ ceilStrongLayerQuotient M ≤ m ^ 2 := by
  unfold ceilStrongLayerRoot
  by_cases h : ceilStrongLayerQuotient M = 0
  · simp [h]
  · rw [ite_eq_right h, ← Nat.lt_iff_add_one_le, Nat.sqrt_lt]
    simp only [pow_two]
    omega

theorem firstStrongLayerLevel_le_iff (M m : ℕ) :
    firstStrongLayerLevel M ≤ m ↔ 2 ≤ m ∧ M ≤ strongExpanderEdgeCount m := by
  rw [firstStrongLayerLevel, max_le_iff, ceilStrongLayerRoot_le_iff, ceilStrongLayerQuotient_le_iff]
  unfold strongExpanderEdgeCount strongExpanderVertexCount
  rw [Nat.le_div_iff_mul_le (by decide)]
  simp [Nat.mul_left_comm, Nat.mul_comm]

theorem firstStrongLayerLevel_eq (F : StrongPaddedLayerSupply)
    {M K : ℕ} (hM : F.threshold ≤ M) (hK : 2 * K = M) :
    firstStrongLayerLevel M = strongPaddedLayerIndex F hM hK := by
  classical
  have hs := strongPaddedLayerIndex_spec F hM hK
  have hl := (firstStrongLayerLevel_le_iff M _).mpr ⟨hs.1, hs.2.1⟩
  have hidx := (firstStrongLayerLevel_le_iff M _).mp le_rfl
  have hp : strongExpanderLayerIndexPredicate F.q M K (firstStrongLayerLevel M) := by
    refine ⟨hidx.1, hidx.2, ?_⟩
    have hm := Nat.pow_le_pow_left hl 2
    exact (Nat.mul_le_mul_left F.q (Nat.mul_le_mul_left (5 * strongFiberQ) hm)).trans hs.2.2
  apply Nat.le_antisymm hl
  unfold strongPaddedLayerIndex
  exact Nat.find_min' _ hp

theorem computableInPolyTime_firstStrongLayerLevel :
    ComputableInPolyTime firstStrongLayerLevel encNat encNat := by
  open ComputableInPolyTime in
  have h := binary_div' (binary_sub' (binary_add'
    (binary_mul.comp ((const 2).prod id')) (const strongLayerEdgeCoefficient)) (const 1))
    (const strongLayerEdgeCoefficient)
  exact ComputableInPolyTime.binary_max' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.binary_ceilSqrt' h)

theorem parallelFixedOutput_nNodes_uniform {a b n : ℕ}
    (C : Fin n → SharedBinaryEncoderCircuit a b) (N : ℕ) (h : ∀ i, (C i).nNodes = N) :
    (parallelFixedOutput C).nNodes = a + n * N := by
  have hcast {a b c : ℕ} (he : b = c) (D : SharedBinaryEncoderCircuit a b) :
      (castOutputs he D).nNodes = D.nNodes := by cases he; rfl
  induction n with
  | zero => simp [parallelFixedOutput]
  | succ n ih =>
    rw [parallelFixedOutput, hcast, parallel_nNodes, ih _ (fun i => h i.castSucc),
      h (Fin.last n), Nat.succ_mul]
    omega

theorem tannerCheckCircuit_nNodes_uniform
    {a n degree k : ℕ} (G : OrderedTannerGraph (Fin a) (Fin n) degree)
    (C : SharedBinaryEncoderCircuit degree k) :
    (tannerCheckCircuit G C).nNodes = a + n * (a + C.nNodes) := by
  apply parallelFixedOutput_nNodes_uniform
  intro i
  rw [tannerNeighborhoodCircuit, compose_nNodes, wireCircuit_nNodes]

noncomputable def strongPaddedNodeCount (q localNodes : ℕ) (p : ℕ × ℕ) : ℕ :=
  let m := firstStrongLayerLevel p.1
  let edges := strongExpanderEdgeCount m
  let vertices := strongExpanderVertexCount m
  eccZeroNodeCount (p.1, edges) + (edges + vertices * (edges + localNodes)) +
    (p.1 + (p.2 - q * vertices) * (p.1 + 1))

theorem explicitStrongPaddedLayer_nNodes (F : StrongPaddedLayerSupply)
    {M K : ℕ} (hM : F.threshold ≤ M) (hK : 2 * K = M) :
    ((explicitStrongPaddedLayer F hM hK).encoderCircuit).nNodes =
      strongPaddedNodeCount F.q F.circuit.nNodes (M, K) := by
  have hcast {a b c : ℕ} (he : b = c) (D : SharedBinaryEncoderCircuit a b) :
      (castOutputs he D).nNodes = D.nNodes := by cases he; rfl
  rw [StrongPaddedLayer.encoderCircuit, paddedGraphTannerCheckCircuit, hcast, parallel_nNodes,
    compose_nNodes, zeroExtendCircuit_nNodes_exact, tannerCheckCircuit_nNodes_uniform,
    constFalseVector_nNodes_exact]
  let m := strongPaddedLayerIndex F hM hK
  have hn : (explicitStrongPaddedLayer F hM hK).n = strongExpanderVertexCount m := rfl
  have he : Fintype.card (explicitStrongPaddedLayer F hM hK).graph.E = strongExpanderEdgeCount m :=
    strongPaddedLayerGraph_edgeCard F m (strongPaddedLayerIndex_spec F hM hK).1
  have hm : firstStrongLayerLevel M = m := firstStrongLayerLevel_eq F hM hK
  rw [he, hn, ← hm]
  rfl

theorem computableInPolyTime_strongExpanderVertexCount :
    ComputableInPolyTime strongExpanderVertexCount encNat encNat := by
  let hid := (ComputableInDegree.id' (enc := encNat)).computableInPolyTime
  have hs := ComputableInPolyTime.binary_mul.comp (hid.prod hid)
  have h := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const (5 * strongFiberQ)).prod hs)
  exact h.of_enc_eq (g := strongExpanderVertexCount) fun n => by
    simp [strongExpanderVertexCount, pow_two, Function.comp_apply]

theorem computableInPolyTime_strongExpanderEdgeCount :
    ComputableInPolyTime strongExpanderEdgeCount encNat encNat := by
  have h := ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.const strongFiberDegree).prod computableInPolyTime_strongExpanderVertexCount)
  exact ComputableInPolyTime.binary_div' h (ComputableInPolyTime.const 2)

theorem computableInPolyTime_strongPaddedNodeCount (q localNodes : ℕ) :
    ComputableInPolyTime (strongPaddedNodeCount q localNodes) (encPair encNat encNat) encNat := by
  open ComputableInPolyTime in
  have hM := fst encNat encNat
  have hK := ComputableInPolyTime.snd encNat encNat
  have hm := computableInPolyTime_firstStrongLayerLevel.comp hM
  have hE := computableInPolyTime_strongExpanderEdgeCount.comp hm
  have hV := computableInPolyTime_strongExpanderVertexCount.comp hm
  have hzero := computableInPolyTime_eccZeroNodeCount.comp (hM.prod hE)
  open ComputableInPolyTime in
  have htanner := binary_add' hE (binary_mul.comp (hV.prod (binary_add' hE (const localNodes))))
  open ComputableInPolyTime in
  have hpad := binary_sub' hK (binary_mul.comp ((const q).prod hV))
  open ComputableInPolyTime in
  have hconst := binary_add' hM (binary_mul.comp (hpad.prod (binary_add' hM (const 1))))
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' hzero htanner) hconst

theorem strongSupply_threshold_le_message (F : StrongPaddedLayerSupply) (k : ℕ) :
    F.threshold ≤ messageLength (strongRecursiveDataOfSupply F).n₀ k := by
  let D := strongRecursiveDataOfSupply F
  have ht : F.threshold ≤ D.n₀ := D.threshold_le_n₀
  exact ht.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k))

theorem computableInPolyTime_eccReductionANodeCount_supply (F : StrongPaddedLayerSupply) :
    ComputableInPolyTime (eccReductionANodeCount (strongRecursiveDataOfSupply F)) encUnary encNat := by
  let D := strongRecursiveDataOfSupply F
  have hm := computableInPolyTime_messageLength_unary D.n₀
  have ha := computableInPolyTime_strongPaddedNodeCount F.q F.circuit.nNodes
  have h := ha.comp ((hm.comp computableInPolyTime_unarySucc).prod hm)
  refine h.of_enc_eq (g := eccReductionANodeCount D) fun k => ?_
  congr 1
  have hM := strongSupply_threshold_le_message F (k + 1)
  have hK := (messageLength_succ D.n₀ k).symm
  change ((explicitStrongPaddedLayer F hM hK).encoderCircuit).nNodes =
    strongPaddedNodeCount F.q F.circuit.nNodes (messageLength D.n₀ (k + 1), messageLength D.n₀ k)
  exact explicitStrongPaddedLayer_nNodes F hM hK

theorem computableInPolyTime_eccReductionCNodeCount_supply (F : StrongPaddedLayerSupply) :
    ComputableInPolyTime (eccReductionCNodeCount (strongRecursiveDataOfSupply F)) encUnary encNat := by
  let D := strongRecursiveDataOfSupply F
  have hm := computableInPolyTime_messageLength_unary D.n₀
  have hsucc := computableInPolyTime_unarySucc
  have hc := computableInPolyTime_strongPaddedNodeCount F.q F.circuit.nNodes
  have h := hc.comp ((hm.comp (hsucc.comp hsucc)).prod (hm.comp hsucc))
  refine h.of_enc_eq (g := eccReductionCNodeCount D) fun k => ?_
  congr 1
  have hM : F.threshold ≤ blockLength D.n₀ k := by
    rw [blockLength_eq_messageLength_succ_succ]
    exact strongSupply_threshold_le_message F (k + 2)
  have hK : 2 * messageLength D.n₀ (k + 1) = blockLength D.n₀ k := by
    rw [blockLength_eq_messageLength_succ_succ]
    exact (messageLength_succ D.n₀ (k + 1)).symm
  change ((explicitStrongPaddedLayer F hM hK).encoderCircuit).nNodes =
      strongPaddedNodeCount F.q F.circuit.nNodes
        (messageLength D.n₀ (k + 1 + 1), messageLength D.n₀ (k + 1))
  rw [← blockLength_eq_messageLength_succ_succ]
  exact explicitStrongPaddedLayer_nNodes F hM hK

/-- The actual recursive encoder's level widths and node counts are arithmetic and
the metadata compiler is uniform in the unary level. -/
theorem computableInPolyTime_eccRecursiveLevelMetadata_explicit :
    ComputableInPolyTime (eccRecursiveLevelMetadata explicitStrongRecursiveData)
      encUnary recursiveLevelMetadataEncoding :=
  computableInPolyTime_eccRecursiveLevelMetadata _
    (computableInPolyTime_eccReductionANodeCount_supply explicitStrongPaddedLayerSupply)
    (computableInPolyTime_eccReductionCNodeCount_supply explicitStrongPaddedLayerSupply)

theorem computableInPolyTime_eccRecursiveChildRoute_bghsv :
    ComputableInPolyTime (eccRecursiveChildRoute bghsv2EccData) recursiveQueryEncoding
      (encOption recursiveQueryChildEncoding) :=
  computableInPolyTime_eccRecursiveChildRoute bghsv2EccData
    computableInPolyTime_eccRecursiveLevelMetadata_explicit

end PCP.BGHSV05
