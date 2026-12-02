import PCP.BGHSV05.EccStar.Program.FrontierPaddedArgs
import PCP.BGHSV05.EccStar.Program.FrontierRecursiveLocal

/-! Native opcode and reference lookup in a Tanner check circuit. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

def neighborhoodDescriptor {σ : Type} {degree checks : ℕ}
    (C : SharedBinaryEncoderCircuit degree checks) (edges : σ → ℕ)
    (neighbor : TannerNodeLookup σ) : (σ × ℕ) × ℕ → EccNodeDescriptor :=
  composeDescriptorLookup (fun s : σ × ℕ => edges s.1)
    (wireDescriptor fun s => edges s.1)
    (fun p => (eccFixedDescriptorTable C).getD p.2 (0, none, [])) neighbor

theorem computableInPolyTime_neighborhoodDescriptor {σ : Type} {E : σ ↪ List Bool} {degree checks : ℕ}
    (C : SharedBinaryEncoderCircuit degree checks) {edges : σ → ℕ}
    {neighbor : TannerNodeLookup σ}
    (he : ComputableInPolyTime edges E encNat)
    (hn : ComputableInPolyTime neighbor (encPair (encPair E encNat) encNat) encNat) :
    ComputableInPolyTime (neighborhoodDescriptor C edges neighbor)
      (encPair (encPair E encNat) encNat) eccNodeDescriptorEncoding := by
  let H := encPair E encNat
  have hcount := he.comp (ComputableInPolyTime.fst E encNat)
  have hfixed := (computableInPolyTime_fixedListGetD eccNodeDescriptorEncoding
    (eccFixedDescriptorTable C) (0, none, [])).comp (ComputableInPolyTime.snd H encNat)
  exact computableInPolyTime_composeDescriptorLookup hcount
    (computableInPolyTime_wireDescriptor hcount) hfixed hn

theorem neighborhoodDescriptor_eq {σ : Type} {edges vertices degree checks : ℕ}
    (G : OrderedTannerGraph (Fin edges) (Fin vertices) degree)
    (C : SharedBinaryEncoderCircuit degree checks) (eo : σ → ℕ)
    (neighbor : TannerNodeLookup σ) (s : σ) (he : eo s = edges) (v : Fin vertices)
    (hn : ∀ j, neighbor ((s, v.val), j) =
      if h : j < degree then (G.neighborhood v ⟨j, h⟩).val else 0) (address : ℕ) :
    neighborhoodDescriptor C eo neighbor ((s, v.val), address) =
      circuitNodeDescriptor (tannerNeighborhoodCircuit G C v) address := by
  unfold neighborhoodDescriptor tannerNeighborhoodCircuit
  apply composeDescriptorLookup_refines (wireCircuit (G.neighborhood v)) C (s, v.val) he
    (wireDescriptor_eq (G.neighborhood v) _ _ he) (fun i => (circuitNodeDescriptor_eq_getD C i).symm) _ address
  intro j
  rw [hn, circuitOutputTable_getD_wire]

def tannerDescriptor {σ : Type} {degree checks : ℕ} (C : SharedBinaryEncoderCircuit degree checks)
    (edges vertices : σ → ℕ) (neighbor : TannerNodeLookup σ) (p : σ × ℕ) :
    EccNodeDescriptor :=
  let e := edges p.1
  let block := e + C.nNodes
  if p.2 < e then (5, some p.2, [])
  else if p.2 < e + vertices p.1 * block then
    let v := (p.2 - e) / block
    let j := (p.2 - e) % block
    shiftNodeDescriptor (e + v * block, neighborhoodDescriptor C edges neighbor ((p.1, v), j))
  else (0, none, [])

theorem computableInPolyTime_tannerDescriptor {σ : Type} {E : σ ↪ List Bool} {degree checks : ℕ}
    (C : SharedBinaryEncoderCircuit degree checks) {edges vertices : σ → ℕ}
    {neighbor : TannerNodeLookup σ}
    (he : ComputableInPolyTime edges E encNat)
    (hV : ComputableInPolyTime vertices E encNat)
    (hn : ComputableInPolyTime neighbor (encPair (encPair E encNat) encNat) encNat) :
    ComputableInPolyTime (tannerDescriptor C edges vertices neighbor)
      (encPair E encNat) eccNodeDescriptorEncoding := by
  let Q := encPair E encNat
  have hs := ComputableInPolyTime.fst E encNat
  have ha := ComputableInPolyTime.snd E encNat
  have hf := he.comp hs
  have hV' := hV.comp hs
  open ComputableInPolyTime in
  have hb := binary_add' hf (const C.nNodes)
  open ComputableInPolyTime in
  have htotal := binary_add' hf (binary_mul.comp (hV'.prod hb))
  open ComputableInPolyTime in
  have hv := binary_div' (binary_sub' ha hf) hb
  open ComputableInPolyTime in
  have hj := binary_mod' (binary_sub' ha hf) hb
  open ComputableInPolyTime in
  have hoff := binary_add' hf (binary_mul.comp (hv.prod hb))
  have hmapped := (computableInPolyTime_neighborhoodDescriptor C he hn).comp ((hs.prod hv).prod hj)
  have hdata := computableInPolyTime_shiftNodeDescriptor.comp (hoff.prod hmapped)
  have hsome : ComputableInDegree (fun n : ℕ => some n) encNat (encOption encNat) 1 1 :=
    ComputableInDegree.optionSome
  have hvar := (ComputableInPolyTime.const (encOut := encNat) 5).prod
    ((hsome.computableInPolyTime.comp ha).prod
      (ComputableInPolyTime.const (encIn := Q) (encOut := encList encNat) []))
  have hn := ComputableInPolyTime.const (encIn := Q) (encOut := eccNodeDescriptorEncoding) (0, none, [])
  have h := (ComputableInPolyTime.binary_lt' ha hf).ite hvar
    ((ComputableInPolyTime.binary_lt' ha htotal).ite hdata hn)
  exact h.of_enc_eq (g := tannerDescriptor C edges vertices neighbor) fun p => by
    simp [tannerDescriptor, Function.comp_apply]

theorem parallelFixedOutput_nodeDescriptor_uniform
    {inputs checks right : ℕ} (C : Fin right → SharedBinaryEncoderCircuit inputs checks)
    (N : ℕ) (hN : ∀ v, (C v).nNodes = N) (v : Fin right) {j : ℕ} (hj : j < N) :
    circuitNodeDescriptor (parallelFixedOutput C) (inputs + v.val * N + j) =
      shiftNodeDescriptor (inputs + v.val * N, circuitNodeDescriptor (C v) j) := by
  induction right with
  | zero => exact v.elim0
  | succ right ih =>
    rw [parallelFixedOutput, circuitNodeDescriptor_castOutputs, ← parallelDescriptorLookup_eq]
    let D := parallelFixedOutput (fun u => C u.castSucc)
    have hd : D.nNodes = inputs + right * N :=
      parallelFixedOutput_nNodes_uniform _ _ (fun u => hN u.castSucc)
    refine Fin.lastCases ?_ (fun u => ?_) v
    · change parallelDescriptorLookup (fun _ : Unit => D.nNodes) _ _ ((), inputs + right * N + j) = _
      rw [parallelDescriptorLookup, circuitBlockLookup, hd, ite_eq_right (by omega : ¬ inputs + right * N + j < inputs + right * N),
        Nat.add_sub_cancel_left]
      rfl
    · change parallelDescriptorLookup (fun _ : Unit => D.nNodes) _ _
        ((), inputs + u.val * N + j) = _
      have hu : inputs + u.val * N + j < D.nNodes := by
        have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt u.isLt)
        rw [Nat.succ_mul] at h
        omega
      rw [parallelDescriptorLookup, circuitBlockLookup, ite_eq_left hu]
      exact ih (fun w => C w.castSucc) (fun w => hN w.castSucc) u

theorem parallelFixedOutput_initialDescriptor {inputs checks right : ℕ}
    (C : Fin right → SharedBinaryEncoderCircuit inputs checks) (N : ℕ)
    (hN : ∀ v, (C v).nNodes = N) {i : ℕ} (hi : i < inputs) :
    circuitNodeDescriptor (parallelFixedOutput C) i = (5, some i, []) := by
  induction right with
  | zero =>
    rw [parallelFixedOutput, ← wireDescriptor_eq (Fin.elim0 : Fin 0 → Fin inputs)
      (fun _ : Unit => inputs) () rfl]
    simp [wireDescriptor, wireArgs, hi]
  | succ right ih =>
    rw [parallelFixedOutput, circuitNodeDescriptor_castOutputs, ← parallelDescriptorLookup_eq]
    let L := parallelFixedOutput (fun v => C v.castSucc)
    have hL : L.nNodes = inputs + right * N :=
      parallelFixedOutput_nNodes_uniform _ _ (fun v => hN v.castSucc)
    have h : i < L.nNodes := by rw [hL]; omega
    rw [parallelDescriptorLookup, circuitBlockLookup, ite_eq_left h]
    exact ih (fun v => C v.castSucc) (fun v => hN v.castSucc)

theorem tannerDescriptor_eq {σ : Type} {edges vertices degree checks : ℕ}
    (G : OrderedTannerGraph (Fin edges) (Fin vertices) degree)
    (C : SharedBinaryEncoderCircuit degree checks) (eo vo : σ → ℕ)
    (neighbor : TannerNodeLookup σ) (s : σ) (he : eo s = edges) (hv : vo s = vertices)
    (hn : ∀ (v : Fin vertices) j, neighbor ((s, v.val), j) =
      if h : j < degree then (G.neighborhood v ⟨j, h⟩).val else 0)
    (address : ℕ) :
    tannerDescriptor C eo vo neighbor (s, address) = circuitNodeDescriptor (tannerCheckCircuit G C) address := by
  let B := edges + C.nNodes
  let T := tannerNeighborhoodCircuit G C
  have hN (v : Fin vertices) : (T v).nNodes = B := rfl
  by_cases hi : address < edges
  · simp only [tannerDescriptor, he, ite_eq_left hi]
    exact (parallelFixedOutput_initialDescriptor T B hN hi).symm
  · by_cases ht : address < edges + vertices * B
    · have hb : 0 < B := by
        by_contra h
        have hzero : B = 0 := by omega
        simp only [hzero, Nat.mul_zero, Nat.add_zero] at ht
        exact hi ht
      let v : Fin vertices := ⟨(address - edges) / B,
        (Nat.div_lt_iff_lt_mul hb).mpr (by omega)⟩
      let j := (address - edges) % B
      have hj : j < B := Nat.mod_lt _ hb
      have haddr : edges + v.val * B + j = address := by
        have h := Nat.div_add_mod (address - edges) B
        rw [Nat.mul_comm B] at h
        dsimp [v, j]
        omega
      have h := parallelFixedOutput_nodeDescriptor_uniform T B hN v hj
      rw [haddr] at h
      change tannerDescriptor C eo vo neighbor (s, address) =
        circuitNodeDescriptor (parallelFixedOutput T) address
      rw [h]
      have ht' : address < edges + vertices * (edges + C.nNodes) := ht
      simp only [tannerDescriptor, he, hv, ite_eq_right hi, ite_eq_left ht']
      change shiftNodeDescriptor (edges + v.val * B, neighborhoodDescriptor C eo neighbor ((s, v.val), j)) = _
      rw [neighborhoodDescriptor_eq G C eo neighbor s he v (hn v)]
    · have hbad : (tannerCheckCircuit G C).nNodes ≤ address := by
        rw [tannerCheckCircuit_nNodes_uniform]
        exact Nat.le_of_not_gt ht
      rw [circuitNodeDescriptor_eq_default _ hbad]
      simp [tannerDescriptor, he, hv, hi, B, ht]

end PCP.BGHSV05
