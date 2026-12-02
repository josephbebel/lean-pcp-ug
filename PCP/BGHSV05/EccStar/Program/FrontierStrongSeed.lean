import PCP.BGHSV05.EccStar.Program.FrontierStrongOutput
import PCP.BGHSV05.EccStar.Program.LiveSweep
import PCP.BGHSV05.Machine.Transducer.NodeCount
import PCP.BGHSV05.EccStar.Program.FrontierClockLoop

/-! Output addresses of the full systematic encoder seed the liveness pass. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.VariableLength
  Codes.Spielman.SharedBinaryEncoderCircuit EccStarProgramMachine

noncomputable def strongSystematicOutputAddress (F : StrongPaddedLayerSupply) (p : ℕ × ℕ) : ℕ :=
  let D := strongRecursiveDataOfSupply F
  let (a, i) := p
  let b := eccPaddedMessageWidth D.n₀ a
  if i < a then i
  else if a ≠ 0 ∧ i < a + 4 * b then
    a + eccZeroNodeCount (a, b) + strongRecursiveOutputAddress F (a.size, i - a)
  else 0

theorem computableInPolyTime_eccCoreAddressSize_unary :
    ComputableInPolyTime Nat.size encNat encUnary := by
  have hb : ComputableInDegree (fun n : ℕ => encNat n) encNat encBits 1 1 :=
    (ComputableInDegree.id' (enc := encNat)).of_enc_eq fun _ => rfl
  have h := hb.inO_one.bitsLengthUnary'.computableInPolyTime .self .self
  exact h.of_enc_eq (g := Nat.size) fun n => by rw [← length_encNat_eq_size]

theorem computableInPolyTime_strongSystematicOutputAddress (F : StrongPaddedLayerSupply) :
    ComputableInPolyTime (strongSystematicOutputAddress F) (encPair encNat encNat) encNat := by
  let D := strongRecursiveDataOfSupply F
  have ha := ComputableInPolyTime.fst encNat encNat
  have hi := ComputableInPolyTime.snd encNat encNat
  have hb := (computableInPolyTime_eccPaddedMessageWidth D.n₀).comp ha
  have hs := computableInPolyTime_eccCoreAddressSize_unary.comp ha
  have hzero := computableInPolyTime_eccZeroNodeCount.comp (ha.prod hb)
  have hr := (computableInPolyTime_strongRecursiveOutputAddress F).comp
    (hs.prod (ComputableInPolyTime.binary_sub' hi ha))
  open ComputableInPolyTime in
  have hright := binary_add' (binary_add' ha hzero) hr
  open ComputableInPolyTime in
  have hlen := binary_add' ha (binary_mul.comp ((const 4).prod hb))
  open ComputableInPolyTime in
  have h := (binary_lt' hi ha).ite hi ((binary_lt' (const 0) ha).ite
    ((binary_lt' hi hlen).ite hright (const 0)) (const 0))
  refine h.of_enc_eq (g := strongSystematicOutputAddress F) fun p => ?_
  rcases p with ⟨a, i⟩
  by_cases ha : a = 0 <;>
    simp [strongSystematicOutputAddress, ha, Nat.pos_of_ne_zero, Function.comp_apply, D]

theorem strongSystematicOutputAddress_eq (F : StrongPaddedLayerSupply) (a : ℕ)
    (i : Fin (spielmanSystematicBlockLength (strongRecursiveDataOfSupply F) a)) :
    strongSystematicOutputAddress F (a, i.val) =
      ((spielmanSystematicCircuit (strongRecursiveDataOfSupply F) a).outputs i).val := by
  let D := strongRecursiveDataOfSupply F
  let S := spielmanCircuit D a
  change strongSystematicOutputAddress F (a, i.val) =
    ((Fin.append (fun j : Fin a => leftNode (right := S.nNodes) j)
      (fun j : Fin (spielmanBlockLength D a) => rightNode (left := a) (S.outputs j))) i).val
  change Fin (a + spielmanBlockLength D a) at i
  induction i using Fin.addCases with
  | left j =>
    rw [Fin.append_left, leftNode_val]
    simp [strongSystematicOutputAddress, j.isLt]
  | right j =>
    rw [Fin.append_right, rightNode_val]
    have ha : a ≠ 0 := by
      intro h
      have hj := j.isLt
      simp [spielmanBlockLength, h] at hj
    let k := a.log2 + 1
    let b := messageLength D.n₀ k
    let hpad : a ≤ b := (spielman_message_bounds D (Nat.pos_of_ne_zero ha)).1
    let R := recursiveCircuit D.encoderData k
    have he : spielmanBlockLength D a = blockLength D.n₀ k := by simp [spielmanBlockLength, ha, k]
    have htot : spielmanBlockLength D a = 4 * b := he.trans (spielman_blockLength_eq_four_message _ _)
    have hw : eccPaddedMessageWidth D.n₀ a = b := eccPaddedArgsQuery_eq D (Nat.pos_of_ne_zero ha)
    have hj : a + j.val < a + 4 * b := by have := j.isLt; omega
    have hS : (S.outputs j).val =
        (zeroExtendCircuit hpad).nNodes + (R.outputs (Fin.cast he j)).val := by
      unfold S spielmanCircuit
      rw [dite_eq_right ha, castOutputs_outputAddress]
      rfl
    have hR := strongRecursiveOutputAddress_eq F k j.val
    change strongRecursiveOutputAddress F (k, j.val) = (circuitOutputTable R).getD j.val 0 at hR
    have hidx : j.val = (Fin.cast he j).val := rfl
    rw [hidx, circuitOutputTable_getD] at hR
    rw [hS, zeroExtendCircuit_nNodes_exact, ← hR]
    simp only [strongSystematicOutputAddress, Fin.val_natAdd, show ¬ a + j.val < a by omega,
      ite_false, Nat.add_sub_cancel_left]
    rw [hw, ite_eq_left (show a ≠ 0 ∧ a + j.val < a + 4 * b from ⟨ha, hj⟩),
      eccSize_eq_succ_log2 ha]
    simp [k, Nat.add_assoc]

/-- Enumerate the output addresses in circuit output order, retaining repetitions. -/
noncomputable def strongSystematicOutputList (F : StrongPaddedLayerSupply) (p : ℕ × ℕ) : List ℕ :=
  (List.range p.2).map fun i => strongSystematicOutputAddress F (p.1, i)

theorem computableInPolyTime_strongSystematicOutputList (F : StrongPaddedLayerSupply) :
    ComputableInPolyTime (strongSystematicOutputList F) (encPair encNat encUnary)
      (encList encNat) := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encNat) := by
    simpa [Function.comp_def] using
      (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        ComputableInPolyTime.range
  exact ComputableInPolyTime.mapWith
    (computableInPolyTime_strongSystematicOutputAddress F)
    (ComputableInPolyTime.fst encNat encUnary)
    (hrange.comp (ComputableInPolyTime.snd encNat encUnary))

theorem strongSystematicOutputList_eq (F : StrongPaddedLayerSupply) (a : ℕ) :
    let D := strongRecursiveDataOfSupply F
    strongSystematicOutputList F (a, spielmanSystematicBlockLength D a) =
      natOutputList (spielmanSystematicCircuit D a) := by
  dsimp only [strongSystematicOutputList, natOutputList]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact strongSystematicOutputAddress_eq F a ⟨i, by simpa using hi⟩

def systematicOutputNext (p : (ℕ × ℕ) × Unit) : ℕ × ℕ := (p.1.1, p.1.2 + 1)

theorem systematicOutputState (a i n j : ℕ) (hj : j ≤ n) :
    streamState (a, i) systematicOutputNext (List.replicate n ()) j = (a, i + j) := by
  induction j with
  | zero => simp [streamState]
  | succ j ih =>
    have h : j < (List.replicate n ()).length := by simpa using hj
    rw [streamState_succ _ _ _ h, ih (Nat.le_of_lt hj)]
    rfl

theorem systematicOutputStream (F : StrongPaddedLayerSupply) (a i n : ℕ) :
    streamEmit systematicOutputNext
      (fun p => encList encNat [strongSystematicOutputAddress F p.1])
      (a, i) (List.replicate n ()) =
      encList encNat ((List.range n).map fun j => strongSystematicOutputAddress F (a, i + j)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, streamEmit, systematicOutputNext, ih, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    simp only [Nat.add_zero, encList_cons, encList_nil, List.append_nil,
      Nat.add_assoc, Nat.add_comm 1, Function.comp_def, Nat.succ_eq_add_one]

theorem computableInTimeAndSpace_systematicOutputStream (F : StrongPaddedLayerSupply) :
    let state := encPair encNat encNat
    let E := encPair state liveSweepClockEncoding
    let width := fun p : (ℕ × ℕ) × ℕ => (state (p.1.1, p.1.2 + p.2)).length
    ∃ c d : ℕ, ComputableInTimeAndSpace
      (fun p : (ℕ × ℕ) × ℕ => (List.range p.2).map fun j =>
        strongSystematicOutputAddress F (p.1.1, p.1.2 + j))
      E (encList encNat)
      (fun p => c * ((E p).length + (p.2 + 1) * (width p + 1) ^ d + 1))
      (fun p => c * ((width p + 1) ^ d + 1)) := by
  intro state E width
  let read := ComputableInPolyTime.fst state encUnit
  have hn : ComputableInPolyTime systematicOutputNext (encPair state encUnit) state :=
    read.fst'.prod (ComputableInPolyTime.binary_add' read.snd' (ComputableInPolyTime.const 1))
  have hsingle : ComputableInDegree (fun a : ℕ => [a]) encNat (encList encNat) 1 1 :=
    .of_frame fun _ => by rw [encList_cons, encList_nil, List.append_nil]
  have he := hsingle.computableInPolyTime.comp
    ((computableInPolyTime_strongSystematicOutputAddress F).comp read)
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list (encIn := E)
    Prod.fst (fun p => List.replicate p.2 ()) (fun _ => rfl) hn he
    (g := fun p => (List.range p.2).map fun j => strongSystematicOutputAddress F (p.1.1, p.1.2 + j))
    (fun p => (systematicOutputStream F p.1.1 p.1.2 p.2).symm) (lMax := width)
    (fun p j hj => by
      rw [List.length_replicate] at hj
      rw [systematicOutputState p.1.1 p.1.2 p.2 j hj]
      simp only [width, state, length_encPair]
      have hwidth := length_encNat_mono (Nat.add_le_add_left hj p.1.2)
      omega)
    (fun _ _ _ => by change 0 ≤ _; exact Nat.zero_le _)
  exact ⟨c, d, by simpa only [List.length_replicate] using h⟩

theorem computableInPolyTime_strongSystematicOutputList_dyadic (F : StrongPaddedLayerSupply) :
    let k := 8 * (strongRecursiveDataOfSupply F).n₀ + 1
    ComputableInPolyTime (fun a => strongSystematicOutputList F (a, k * a))
      encUnary (encList encNat) := by
  intro k
  exact (computableInPolyTime_strongSystematicOutputList F).comp
    (ComputableInPolyTime.unary_to_binary.prod
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) ComputableInPolyTime.id'))

theorem strongSystematicOutputList_dyadic_eq (F : StrongPaddedLayerSupply) (j : ℕ) :
    let D := strongRecursiveDataOfSupply F
    strongSystematicOutputList F (2 ^ j, (8 * D.n₀ + 1) * 2 ^ j) =
      natOutputList (spielmanSystematicCircuit D (2 ^ j)) := by
  intro D
  rw [← spielmanSystematicBlockLength_dyadic D j]
  exact strongSystematicOutputList_eq F (2 ^ j)

noncomputable def strongSystematicNodeCount (F : StrongPaddedLayerSupply) (a : ℕ) : ℕ :=
  let D := strongRecursiveDataOfSupply F
  a + (eccZeroNodeCount (a, eccPaddedMessageWidth D.n₀ a) + eccRecursiveNodeCount D a.size)

theorem computableInPolyTime_strongSystematicNodeCount (F : StrongPaddedLayerSupply) :
    ComputableInPolyTime (strongSystematicNodeCount F) encNat encNat := by
  let D := strongRecursiveDataOfSupply F
  have ha := ComputableInPolyTime.id' (encIn := encNat)
  have hb := computableInPolyTime_eccPaddedMessageWidth D.n₀
  have hz := computableInPolyTime_eccZeroNodeCount.comp (ha.prod hb)
  have hr := (computableInPolyTime_eccRecursiveNodeCount D
    (computableInPolyTime_eccReductionANodeCount_supply F)
    (computableInPolyTime_eccReductionCNodeCount_supply F)).comp
    computableInPolyTime_eccCoreAddressSize_unary
  exact ComputableInPolyTime.binary_add' ha (ComputableInPolyTime.binary_add' hz hr)

theorem strongSystematicNodeCount_eq (F : StrongPaddedLayerSupply) {a : ℕ} (ha : 0 < a) :
    strongSystematicNodeCount F a = (spielmanSystematicCircuit (strongRecursiveDataOfSupply F) a).nNodes := by
  let D := strongRecursiveDataOfSupply F
  change strongSystematicNodeCount F a = a + (spielmanCircuit D a).nNodes
  rw [strongSystematicNodeCount, spielmanCircuit, dite_eq_right ha.ne', castOutputs_nNodes]
  change a + (eccZeroNodeCount (a, eccPaddedMessageWidth D.n₀ a) + eccRecursiveNodeCount D a.size) =
    a + ((zeroExtendCircuit (spielman_message_bounds D ha).1).nNodes +
      (recursiveCircuit D.encoderData (a.log2 + 1)).nNodes)
  rw [zeroExtendCircuit_nNodes_exact, eccPaddedArgsQuery_eq D ha, eccSize_eq_succ_log2 ha.ne']
  rfl

end PCP.BGHSV05
