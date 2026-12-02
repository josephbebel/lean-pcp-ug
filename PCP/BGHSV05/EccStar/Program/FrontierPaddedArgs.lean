import PCP.BGHSV05.EccStar.Program.FrontierCircuitLookup

/-! Exact binary descriptors for the repeated padding and local-check blocks. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit
  EccStarProgramMachine

def falseVectorArgs (p : EccZeroAddress) : EccNodeArguments :=
  let (m, copies, v) := p
  if v < m then (some v, [])
  else if v < m + copies * (m + 1) then
    let i := (v - m) % (m + 1)
    if i < m then (some i, []) else (none, [])
  else (none, [])

theorem computableInPolyTime_falseVectorArgs :
    ComputableInPolyTime falseVectorArgs eccZeroAddressEncoding eccNodeArgumentsEncoding := by
  let E := eccZeroAddressEncoding
  let H := encPair encNat encNat
  open ComputableInPolyTime in
  have hm := fst encNat H
  have hc := (ComputableInPolyTime.snd encNat H).fst'
  have hv := (ComputableInPolyTime.snd encNat H).snd'
  open ComputableInPolyTime in
  have hstride := binary_add' hm (const 1)
  open ComputableInPolyTime in
  have hn := binary_add' hm (binary_mul.comp (hc.prod hstride))
  have hr := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_sub' hv hm) hstride
  have hsome : ComputableInDegree (fun n : ℕ => some n) encNat (encOption encNat) 1 1 :=
    ComputableInDegree.optionSome
  have hnil := ComputableInPolyTime.const (encIn := E) (encOut := encList encNat) ([] : List ℕ)
  have hnone := ComputableInPolyTime.const (encIn := E) (encOut := eccNodeArgumentsEncoding)
    ((none, []) : EccNodeArguments)
  open ComputableInPolyTime in
  have h := (binary_lt' hv hm).ite ((hsome.computableInPolyTime.comp hv).prod hnil)
    ((binary_lt' hv hn).ite
      ((binary_lt' hr hm).ite ((hsome.computableInPolyTime.comp hr).prod hnil) hnone) hnone)
  exact h.of_enc_eq (g := falseVectorArgs) fun p => by
    rcases p with ⟨m, c, v⟩
    simp [falseVectorArgs, Function.comp_apply]

theorem constFalseSharedCircuit_arguments (m v : ℕ) :
    circuitNodeArguments (constFalseSharedCircuit m) v =
      if v < m then (some v, []) else (none, []) := by
  by_cases hv : v < m
  · let j : Fin m := ⟨v, hv⟩
    let q : Fin (constFalseSharedCircuit m).nNodes := j.castSucc
    have hh := circuitNodeArguments_eq_at (constFalseSharedCircuit m) q
    change circuitNodeArguments (constFalseSharedCircuit m) v = _ at hh
    rw [hh]
    have hnode : (constFalseSharedCircuit m).node q = SharedNode.var j := by
      change Fin.lastCases (motive := fun _ => SharedNode m (m + 1)) (SharedNode.const false)
        (fun i : Fin m => SharedNode.var i) j.castSucc = _
      simp only [Fin.lastCases_castSucc]
      rfl
    unfold circuitNodeArgumentsAt
    rw [natNodeArgs_val _ q]
    simp [nodeArgList, hnode, j, hv]
  · by_cases he : v = m
    · subst v
      let q : Fin (constFalseSharedCircuit m).nNodes := Fin.last m
      have hh := circuitNodeArguments_eq_at (constFalseSharedCircuit m) q
      change circuitNodeArguments (constFalseSharedCircuit m) m = _ at hh
      rw [hh]
      have hnode : (constFalseSharedCircuit m).node q = SharedNode.const false := by
        change Fin.lastCases (motive := fun _ => SharedNode m (m + 1)) (SharedNode.const false)
          (fun i : Fin m => SharedNode.var i) (Fin.last m) = _
        simp only [Fin.lastCases_last]
        rfl
      unfold circuitNodeArgumentsAt
      rw [natNodeArgs_val _ q]
      simp [nodeArgList, hnode]
    · have hb : (constFalseSharedCircuit m).nNodes ≤ v := by
        change m + 1 ≤ v
        omega
      rw [circuitNodeArguments_eq_default _ hb, ite_eq_right hv]

theorem falseVectorArgs_eq (m copies v : ℕ) :
    falseVectorArgs (m, copies, v) = circuitNodeArguments (constFalseVector m copies) v := by
  induction copies generalizing v with
  | zero =>
    rw [constFalseVector, ← wireArgs_eq (Fin.elim0 : Fin 0 → Fin m) (fun _ : Unit => m) () rfl]
    by_cases hv : v < m <;> simp [wireArgs, falseVectorArgs, hv]
  | succ copies ih =>
    rw [constFalseVector, ← parallelCircuitLookup_eq, constFalseVector_nNodes_exact]
    by_cases hv : v < m + copies * (m + 1)
    · simp only [parallelCircuitLookup, ite_eq_left hv, ← ih]
      by_cases hm : v < m
      · simp [falseVectorArgs, hm]
      · have hs : v < m + (copies + 1) * (m + 1) := by
          rw [Nat.add_mul]
          omega
        simp [falseVectorArgs, hm, hv, hs]
    · have hm : ¬ v < m := by omega
      simp only [parallelCircuitLookup, ite_eq_right hv, constFalseSharedCircuit_arguments]
      let j := v - (m + copies * (m + 1))
      have hj : v = m + copies * (m + 1) + j := by dsimp [j]; omega
      have hmod : (v - m) % (m + 1) = j % (m + 1) := by
        have h : v - m = copies * (m + 1) + j := by omega
        rw [h, Nat.add_comm, Nat.add_mul_mod_self_right]
      by_cases hsmall : j < m
      · have hlim : v < m + (copies + 1) * (m + 1) := by rw [Nat.add_mul]; omega
        have hre : (v - m) % (m + 1) = j := hmod.trans (Nat.mod_eq_of_lt (by omega))
        simp [falseVectorArgs, hm, hlim, hre, j, hsmall, shiftNodeArguments]
      · by_cases hlast : j = m
        · have he : (v - m) % (m + 1) = m := by rw [hmod, hlast, Nat.mod_eq_of_lt (by omega)]
          have hj' : ¬ v - (m + copies * (m + 1)) < m := hsmall
          simp [falseVectorArgs, hm, he, hj', shiftNodeArguments]
        · have hb : ¬ v < m + (copies + 1) * (m + 1) := by rw [Nat.add_mul]; omega
          have hj' : ¬ v - (m + copies * (m + 1)) < m := hsmall
          simp [falseVectorArgs, hm, hb, hj', shiftNodeArguments]

def zeroExtensionArgs (p : EccZeroAddress) : EccNodeArguments :=
  let (m, edges, v) := p
  if v < m then (some v, [])
  else falseVectorArgs (m, edges - m, v - m)

theorem computableInPolyTime_zeroExtensionArgs :
    ComputableInPolyTime zeroExtensionArgs eccZeroAddressEncoding eccNodeArgumentsEncoding := by
  let E := eccZeroAddressEncoding
  have hm := ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have hrest := ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have he := hrest.fst'
  have hv := hrest.snd'
  have hvar : ComputableInDegree (fun n : ℕ => some n) encNat (encOption encNat) 1 1 :=
    ComputableInDegree.optionSome
  have hy := (hvar.computableInPolyTime.comp hv).prod
    (ComputableInPolyTime.const (encIn := E) (encOut := encList encNat) [])
  open ComputableInPolyTime in
  have hp := computableInPolyTime_falseVectorArgs.comp
    (hm.prod ((binary_sub' he hm).prod (binary_sub' hv hm)))
  refine ((ComputableInPolyTime.binary_lt' hv hm).ite hy hp).of_enc_eq
    (g := zeroExtensionArgs) fun p => ?_
  rcases p with ⟨m, edges, v⟩
  simp [zeroExtensionArgs, Function.comp_apply]

theorem zeroExtensionArgs_eq {m edges : ℕ} (h : m ≤ edges) (v : ℕ) :
    zeroExtensionArgs (m, edges, v) = circuitNodeArguments (zeroExtendCircuit h) v := by
  rw [zeroExtendCircuit, circuitNodeArguments_castOutputs, ← parallelCircuitLookup_eq]
  by_cases hv : v < m
  · simp only [parallelCircuitLookup, wireCircuit_nNodes, hv, ite_true, zeroExtensionArgs]
    simpa [wireArgs, hv] using wireArgs_eq (fun i : Fin m => i) (fun _ : Unit => m) () rfl v
  · simp only [parallelCircuitLookup, wireCircuit_nNodes, hv, ite_false, zeroExtensionArgs,
      ← falseVectorArgs_eq]
    simp only [falseVectorArgs]
    split_ifs <;> rfl

theorem parallelFixedOutput_nodeArgs_uniform
    {inputs checks right : ℕ} (C : Fin right → SharedBinaryEncoderCircuit inputs checks)
    (N : ℕ) (hN : ∀ v, (C v).nNodes = N) (v : Fin right) {j : ℕ} (hj : j < N) :
    circuitNodeArguments (parallelFixedOutput C) (inputs + v.val * N + j) =
      shiftNodeArguments (inputs + v.val * N, circuitNodeArguments (C v) j) := by
  induction right with
  | zero => exact v.elim0
  | succ right ih =>
    rw [parallelFixedOutput, circuitNodeArguments_castOutputs, ← parallelCircuitLookup_eq]
    let D := parallelFixedOutput (fun u => C u.castSucc)
    have hd : D.nNodes = inputs + right * N :=
      parallelFixedOutput_nNodes_uniform _ _ (fun u => hN u.castSucc)
    refine Fin.lastCases ?_ (fun u => ?_) v
    · change parallelCircuitLookup (fun _ : Unit => D.nNodes) _ _ ((), inputs + right * N + j) = _
      rw [parallelCircuitLookup, hd, ite_eq_right (by omega : ¬ inputs + right * N + j < inputs + right * N),
        Nat.add_sub_cancel_left]
      rfl
    · change parallelCircuitLookup (fun _ : Unit => D.nNodes) _ _
        ((), inputs + u.val * N + j) = _
      have hu : inputs + u.val * N + j < D.nNodes := by
        have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt u.isLt)
        rw [Nat.succ_mul] at h
        omega
      rw [parallelCircuitLookup, ite_eq_left hu]
      exact ih (fun w => C w.castSucc) (fun w => hN w.castSucc) u

abbrev TannerNodeLookup (σ : Type) := (σ × ℕ) × ℕ → ℕ

def neighborhoodArgs {σ : Type} {degree checks : ℕ}
    (C : SharedBinaryEncoderCircuit degree checks) (edges : σ → ℕ)
    (neighbor : TannerNodeLookup σ) : (σ × ℕ) × ℕ → EccNodeArguments :=
  composeCircuitLookup (fun s : σ × ℕ => edges s.1)
    (wireArgs fun s => edges s.1)
    (fun p => (eccFixedNodeTable C).getD p.2 (none, [])) neighbor

theorem computableInPolyTime_neighborhoodArgs {σ : Type} {E : σ ↪ List Bool} {degree checks : ℕ}
    (C : SharedBinaryEncoderCircuit degree checks) {edges : σ → ℕ}
    {neighbor : TannerNodeLookup σ}
    (he : ComputableInPolyTime edges E encNat)
    (hn : ComputableInPolyTime neighbor (encPair (encPair E encNat) encNat) encNat) :
    ComputableInPolyTime (neighborhoodArgs C edges neighbor)
      (encPair (encPair E encNat) encNat) eccNodeArgumentsEncoding := by
  let H := encPair E encNat
  have hcount := he.comp (ComputableInPolyTime.fst E encNat)
  have hfixed := (computableInPolyTime_fixedListGetD eccNodeArgumentsEncoding
    (eccFixedNodeTable C) (none, [])).comp (ComputableInPolyTime.snd H encNat)
  exact computableInPolyTime_composeCircuitLookup hcount
    (computableInPolyTime_wireArgs hcount) hfixed hn

theorem eccFixedNodeTable_getD {a b : ℕ} (C : SharedBinaryEncoderCircuit a b) (i : ℕ) :
    (eccFixedNodeTable C).getD i (none, []) = circuitNodeArguments C i := by
  by_cases hi : i < C.nNodes
  · let j : Fin C.nNodes := ⟨i, hi⟩
    rw [show i = j.val from rfl, circuitNodeArguments_eq_at]
    rw [List.getD_eq_getElem _ _ (by simp [eccFixedNodeTable])]
    simp [eccFixedNodeTable, circuitNodeArgumentsAt]
  · rw [circuitNodeArguments_eq_default _ (Nat.le_of_not_gt hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none]
    · rfl
    · simpa [eccFixedNodeTable] using Nat.le_of_not_gt hi

theorem neighborhoodArgs_eq {σ : Type} {edges vertices degree checks : ℕ}
    (G : OrderedTannerGraph (Fin edges) (Fin vertices) degree)
    (C : SharedBinaryEncoderCircuit degree checks) (eo : σ → ℕ)
    (neighbor : TannerNodeLookup σ) (s : σ) (he : eo s = edges) (v : Fin vertices)
    (hn : ∀ j, neighbor ((s, v.val), j) =
      if h : j < degree then (G.neighborhood v ⟨j, h⟩).val else 0) (address : ℕ) :
    neighborhoodArgs C eo neighbor ((s, v.val), address) =
      circuitNodeArguments (tannerNeighborhoodCircuit G C v) address := by
  unfold neighborhoodArgs tannerNeighborhoodCircuit
  apply composeCircuitLookup_refines (wireCircuit (G.neighborhood v)) C (s, v.val) he
    (wireArgs_eq (G.neighborhood v) _ _ he) (eccFixedNodeTable_getD C) _ address
  intro j
  rw [hn, circuitOutputTable_getD_wire]

def tannerArgs {σ : Type} {degree checks : ℕ} (C : SharedBinaryEncoderCircuit degree checks)
    (edges vertices : σ → ℕ) (neighbor : TannerNodeLookup σ) (p : σ × ℕ) :
    EccNodeArguments :=
  let e := edges p.1
  let block := e + C.nNodes
  if p.2 < e then (some p.2, [])
  else if p.2 < e + vertices p.1 * block then
    let v := (p.2 - e) / block
    let j := (p.2 - e) % block
    shiftNodeArguments (e + v * block, neighborhoodArgs C edges neighbor ((p.1, v), j))
  else (none, [])

theorem computableInPolyTime_tannerArgs {σ : Type} {E : σ ↪ List Bool} {degree checks : ℕ}
    (C : SharedBinaryEncoderCircuit degree checks) {edges vertices : σ → ℕ}
    {neighbor : TannerNodeLookup σ}
    (he : ComputableInPolyTime edges E encNat)
    (hV : ComputableInPolyTime vertices E encNat)
    (hn : ComputableInPolyTime neighbor (encPair (encPair E encNat) encNat) encNat) :
    ComputableInPolyTime (tannerArgs C edges vertices neighbor)
      (encPair E encNat) eccNodeArgumentsEncoding := by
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
  have hmapped := (computableInPolyTime_neighborhoodArgs C he hn).comp ((hs.prod hv).prod hj)
  have hdata := computableInPolyTime_shiftNodeArguments.comp (hoff.prod hmapped)
  have hsome : ComputableInDegree (fun n : ℕ => some n) encNat (encOption encNat) 1 1 :=
    ComputableInDegree.optionSome
  have hvar := (hsome.computableInPolyTime.comp ha).prod
    (ComputableInPolyTime.const (encIn := Q) (encOut := encList encNat) [])
  have hn := ComputableInPolyTime.const (encIn := Q) (encOut := eccNodeArgumentsEncoding) (none, [])
  have h := (ComputableInPolyTime.binary_lt' ha hf).ite hvar
    ((ComputableInPolyTime.binary_lt' ha htotal).ite hdata hn)
  exact h.of_enc_eq (g := tannerArgs C edges vertices neighbor) fun p => by
    simp [tannerArgs, Function.comp_apply]

theorem parallelFixedOutput_initialArgs {inputs checks right : ℕ}
    (C : Fin right → SharedBinaryEncoderCircuit inputs checks) (N : ℕ)
    (hN : ∀ v, (C v).nNodes = N) {i : ℕ} (hi : i < inputs) :
    circuitNodeArguments (parallelFixedOutput C) i = (some i, []) := by
  induction right with
  | zero =>
    rw [parallelFixedOutput, ← wireArgs_eq (Fin.elim0 : Fin 0 → Fin inputs)
      (fun _ : Unit => inputs) () rfl]
    simp [wireArgs, hi]
  | succ right ih =>
    rw [parallelFixedOutput, circuitNodeArguments_castOutputs, ← parallelCircuitLookup_eq]
    let L := parallelFixedOutput (fun v => C v.castSucc)
    have hL : L.nNodes = inputs + right * N :=
      parallelFixedOutput_nNodes_uniform _ _ (fun v => hN v.castSucc)
    have h : i < L.nNodes := by rw [hL]; omega
    rw [parallelCircuitLookup, ite_eq_left h]
    exact ih (fun v => C v.castSucc) (fun v => hN v.castSucc)

theorem tannerArgs_eq {σ : Type} {edges vertices degree checks : ℕ}
    (G : OrderedTannerGraph (Fin edges) (Fin vertices) degree)
    (C : SharedBinaryEncoderCircuit degree checks) (eo vo : σ → ℕ)
    (neighbor : TannerNodeLookup σ) (s : σ) (he : eo s = edges) (hv : vo s = vertices)
    (hn : ∀ (v : Fin vertices) j, neighbor ((s, v.val), j) =
      if h : j < degree then (G.neighborhood v ⟨j, h⟩).val else 0)
    (address : ℕ) :
    tannerArgs C eo vo neighbor (s, address) = circuitNodeArguments (tannerCheckCircuit G C) address := by
  let B := edges + C.nNodes
  let T := tannerNeighborhoodCircuit G C
  have hN (v : Fin vertices) : (T v).nNodes = B := rfl
  by_cases hi : address < edges
  · simp only [tannerArgs, he, ite_eq_left hi]
    exact (parallelFixedOutput_initialArgs T B hN hi).symm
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
      have h := parallelFixedOutput_nodeArgs_uniform T B hN v hj
      rw [haddr] at h
      change tannerArgs C eo vo neighbor (s, address) =
        circuitNodeArguments (parallelFixedOutput T) address
      rw [h]
      have ht' : address < edges + vertices * (edges + C.nNodes) := ht
      simp only [tannerArgs, he, hv, ite_eq_right hi, ite_eq_left ht']
      change shiftNodeArguments (edges + v.val * B, neighborhoodArgs C eo neighbor ((s, v.val), j)) = _
      rw [neighborhoodArgs_eq G C eo neighbor s he v (hn v)]
    · have hbad : (tannerCheckCircuit G C).nNodes ≤ address := by
        rw [tannerCheckCircuit_nNodes_uniform]
        exact Nat.le_of_not_gt ht
      rw [circuitNodeArguments_eq_default _ hbad]
      simp [tannerArgs, he, hv, hi, B, ht]

abbrev PaddedLayerLayout := ℕ × ℕ × ℕ × ℕ
abbrev paddedLayerLayoutEncoding : PaddedLayerLayout ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encNat))
abbrev paddedLayerArgsEncoding := encPair paddedLayerLayoutEncoding encNat
abbrev paddedLayerNeighborEncoding := encPair (encPair paddedLayerLayoutEncoding encNat) encNat

def paddedLayerArgs {degree checks : ℕ} (C : SharedBinaryEncoderCircuit degree checks)
    (neighbor : TannerNodeLookup PaddedLayerLayout) (p : PaddedLayerLayout × ℕ) :
    EccNodeArguments :=
  let zeroCount := fun g : PaddedLayerLayout => eccZeroNodeCount (g.1, g.2.2.1)
  let tannerCount := fun g : PaddedLayerLayout =>
    g.2.2.1 + g.2.2.2 * (g.2.2.1 + C.nNodes)
  let core := composeCircuitLookup zeroCount
    (fun r => zeroExtensionArgs (r.1.1, r.1.2.2.1, r.2))
    (tannerArgs C (fun g => g.2.2.1) (fun g => g.2.2.2) neighbor)
    (fun r => eccZeroOutputAddress (r.1.1, r.1.2.2.1, r.2))
  parallelCircuitLookup (fun g => zeroCount g + tannerCount g) core
    (fun r => falseVectorArgs (r.1.1, r.1.2.1 - checks * r.1.2.2.2, r.2)) p

theorem computableInPolyTime_paddedLayerArgs {degree checks : ℕ}
    (C : SharedBinaryEncoderCircuit degree checks) {neighbor : TannerNodeLookup PaddedLayerLayout}
    (hn : ComputableInPolyTime neighbor paddedLayerNeighborEncoding encNat) :
    ComputableInPolyTime (paddedLayerArgs C neighbor) paddedLayerArgsEncoding
      eccNodeArgumentsEncoding := by
  let H := encPair encNat (encPair encNat encNat)
  let E := paddedLayerLayoutEncoding
  have hm := ComputableInPolyTime.fst encNat H
  have hr := ComputableInPolyTime.snd encNat H
  have hk := hr.fst'
  have he := hr.snd'.fst'
  have hV := hr.snd'.snd'
  have hG := ComputableInPolyTime.fst E encNat
  have hi := ComputableInPolyTime.snd E encNat
  have hzero := computableInPolyTime_eccZeroNodeCount.comp (hm.prod he)
  open ComputableInPolyTime in
  have hcore := binary_add' hzero
    (binary_add' he (binary_mul.comp (hV.prod (binary_add' he (const C.nNodes)))))
  have hinput := (hm.comp hG).prod ((he.comp hG).prod hi)
  have hZ := computableInPolyTime_zeroExtensionArgs.comp hinput
  have hZout := computableInPolyTime_eccZeroOutputAddress.comp hinput
  have hT := computableInPolyTime_tannerArgs C he hV hn
  have hC := computableInPolyTime_composeCircuitLookup hzero hZ hT hZout
  open ComputableInPolyTime in
  have hpad := binary_sub' hk (binary_mul.comp ((const checks).prod hV))
  have hF := computableInPolyTime_falseVectorArgs.comp ((hm.comp hG).prod ((hpad.comp hG).prod hi))
  exact computableInPolyTime_parallelCircuitLookup hcore hC hF

theorem paddedLayerArgs_eq {edges vertices degree checks m k : ℕ}
    (G : OrderedTannerGraph (Fin edges) (Fin vertices) degree)
    (C : SharedBinaryEncoderCircuit degree checks)
    (hIn : m ≤ edges) (hOut : checks * vertices ≤ k)
    (neighbor : TannerNodeLookup PaddedLayerLayout)
    (hn : ∀ (v : Fin vertices) j, neighbor (((m, k, edges, vertices), v.val), j) =
      if h : j < degree then (G.neighborhood v ⟨j, h⟩).val else 0) (i : ℕ) :
    paddedLayerArgs C neighbor ((m, k, edges, vertices), i) =
      circuitNodeArguments (paddedGraphTannerCheckCircuit G hIn hOut C) i := by
  let Z := zeroExtendCircuit hIn
  let T := tannerCheckCircuit G C
  let F := constFalseVector m (k - checks * vertices)
  let s : PaddedLayerLayout := (m, k, edges, vertices)
  rw [paddedGraphTannerCheckCircuit, circuitNodeArguments_castOutputs]
  unfold paddedLayerArgs
  apply parallelCircuitLookup_refines (Z.compose T) F s _ _ _ i
  · change eccZeroNodeCount (m, edges) + (edges + vertices * (edges + C.nNodes)) = (Z.compose T).nNodes
    rw [compose_nNodes]
    unfold Z T
    rw [zeroExtendCircuit_nNodes_exact, tannerCheckCircuit_nNodes_uniform]
  · intro j
    apply composeCircuitLookup_refines Z T s
      (zeroExtendCircuit_nNodes_exact hIn).symm (zeroExtensionArgs_eq hIn) _ _ j
    · exact tannerArgs_eq G C _ _ neighbor s rfl rfl hn
    · intro v
      by_cases hv : v < edges
      · let u : Fin edges := ⟨v, hv⟩
        change eccZeroOutputAddress (m, edges, u.val) = (circuitOutputTable Z).getD u.val 0
        rw [circuitOutputTable_getD, eccZeroOutputAddress_eq hIn]
      · have hm : ¬ v < m := by omega
        rw [circuitOutputTable_getD_default _ (Nat.le_of_not_gt hv)]
        simp [eccZeroOutputAddress, s, hv, hm]
  · exact falseVectorArgs_eq m (k - checks * vertices)

abbrev strongTannerNeighborEncoding := encPair (encPair encNat encNat) encNat

noncomputable def strongLayerArgs (F : StrongPaddedLayerSupply)
    (neighbor : TannerNodeLookup ℕ) (p : EccZeroAddress) : EccNodeArguments :=
  let m := firstStrongLayerLevel p.1
  paddedLayerArgs F.circuit (fun r => neighbor ((firstStrongLayerLevel r.1.1.1, r.1.2), r.2))
    ((p.1, p.2.1, strongExpanderEdgeCount m, strongExpanderVertexCount m), p.2.2)

theorem computableInPolyTime_strongLayerArgs (F : StrongPaddedLayerSupply)
    {neighbor : TannerNodeLookup ℕ}
    (hn : ComputableInPolyTime neighbor strongTannerNeighborEncoding encNat) :
    ComputableInPolyTime (strongLayerArgs F neighbor) eccZeroAddressEncoding
      eccNodeArgumentsEncoding := by
  let H := encPair paddedLayerLayoutEncoding encNat
  have hg := ComputableInPolyTime.fst H encNat
  have hm := computableInPolyTime_firstStrongLayerLevel.comp hg.fst'.fst'
  have hn' := hn.comp ((hm.prod hg.snd').prod (ComputableInPolyTime.snd H encNat))
  have hargs := computableInPolyTime_paddedLayerArgs F.circuit hn'
  have hA := ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have hki := ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have hidx := computableInPolyTime_firstStrongLayerLevel.comp hA
  have he := computableInPolyTime_strongExpanderEdgeCount.comp hidx
  have hV := computableInPolyTime_strongExpanderVertexCount.comp hidx
  exact hargs.comp ((hA.prod (hki.fst'.prod (he.prod hV))).prod hki.snd')

theorem strongLayerArgs_refines (F : StrongPaddedLayerSupply)
    (neighbor : TannerNodeLookup ℕ) {M K : ℕ} (hM : F.threshold ≤ M) (hK : 2 * K = M)
    (hn : ∀ (v : Fin (explicitStrongPaddedLayer F hM hK).n) j,
      neighbor ((strongPaddedLayerIndex F hM hK, v.val), j) =
        if h : j < strongFiberDegree then
          ((explicitStrongPaddedLayer F hM hK).tannerGraph.neighborhood v ⟨j, h⟩).val
        else 0) (i : ℕ) :
    strongLayerArgs F neighbor (M, K, i) =
      circuitNodeArguments (explicitStrongPaddedLayer F hM hK).encoderCircuit i := by
  let m := strongPaddedLayerIndex F hM hK
  let L := explicitStrongPaddedLayer F hM hK
  have hidx : firstStrongLayerLevel M = m := firstStrongLayerLevel_eq F hM hK
  have he : Fintype.card L.graph.E = strongExpanderEdgeCount m :=
    strongPaddedLayerGraph_edgeCard F m (strongPaddedLayerIndex_spec F hM hK).1
  have hV : L.n = strongExpanderVertexCount m := rfl
  unfold strongLayerArgs
  change paddedLayerArgs F.circuit _ ((M, K,
    strongExpanderEdgeCount (firstStrongLayerLevel M),
    strongExpanderVertexCount (firstStrongLayerLevel M)), i) = circuitNodeArguments L.encoderCircuit i
  rw [hidx, ← he, ← hV, StrongPaddedLayer.encoderCircuit]
  apply paddedLayerArgs_eq L.tannerGraph F.circuit L.message_le L.check_le _ _ i
  intro v j
  change neighbor ((firstStrongLayerLevel M, v.val), j) = _
  rw [hidx]
  exact hn v j

end PCP.BGHSV05
