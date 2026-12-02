import Codes.Spielman.Reduction
import Codes.Spielman.Recursive
import Codes.Spielman.ExplicitEnumeration

/-!
# The recursive distance induction for Spielman's Theorem 19

This file fixes the concrete error-reduction layers of Section V of Spielman, *Linear-time
encodable and decodable error-correcting codes* (Tanner layers on the
fiber-power expanders of `Codes.Spielman.StrongExpander`, with zero-padded messages and explicitly
enumerated wiring), the base block (four copies of the message), and the resulting recursive data
`explicitStrongRecursiveData`. It then proves the distance part of Theorem 19 for the recursive
code: distinct messages at every level have codewords at relative distance at least
`recursiveDistanceConstant D` (`recursiveCodeword_relativeDistance`), and the encoder circuit at
level `k` has size `O(messageLength n₀ k)` (`recursiveCircuit_size_le`).
-/

namespace Codes.Spielman

open PCP
open PCP.RobustLTC
open PCP.DinurReingold
open PCP.DinurReingold.CodeAssembly
open PCP.DinurReingold.TannerCode
open SharedBinaryEncoderCircuit
open scoped BigOperators

noncomputable section

open scoped Classical

/-! ## Finite-word bookkeeping for the recursive blocks -/

theorem hammingDistance_fin_cast {p q : ℕ} (h : p = q)
    (a b : Fin p → Bool) :
    PCP.DinurReingold.hammingDistance
        (fun j : Fin q => a (Fin.cast h.symm j))
        (fun j : Fin q => b (Fin.cast h.symm j)) =
      PCP.DinurReingold.hammingDistance a b := by
  cases h
  rfl

theorem hammingDistance_fin_append_left
    {p q : ℕ} (a c : Fin p → Bool) (b d : Fin q → Bool) :
    PCP.DinurReingold.hammingDistance a c ≤
      PCP.DinurReingold.hammingDistance (Fin.append a b) (Fin.append c d) := by
  classical
  let source : Finset (Fin p) :=
    Finset.univ.filter (fun i => a i ≠ c i)
  let target : Finset (Fin (p + q)) :=
    Finset.univ.filter (fun j => Fin.append a b j ≠ Fin.append c d j)
  have hsub : source.image (Fin.castAdd q) ⊆ target := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi' := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [Fin.append_left] using hi'
  have hcard : source.card ≤ target.card := by
    calc
      source.card = (source.image (Fin.castAdd q)).card := by
        symm
        apply Finset.card_image_of_injective
        intro i j h
        apply Fin.ext
        simpa using congrArg Fin.val h
      _ ≤ target.card := Finset.card_le_card hsub
  simpa [source, target, PCP.DinurReingold.hammingDistance] using hcard

theorem hammingDistance_fin_append_right
    {p q : ℕ} (a c : Fin p → Bool) (b d : Fin q → Bool) :
    PCP.DinurReingold.hammingDistance b d ≤
      PCP.DinurReingold.hammingDistance (Fin.append a b) (Fin.append c d) := by
  classical
  let source : Finset (Fin q) :=
    Finset.univ.filter (fun i => b i ≠ d i)
  let target : Finset (Fin (p + q)) :=
    Finset.univ.filter (fun j => Fin.append a b j ≠ Fin.append c d j)
  have hsub : source.image (Fin.natAdd p) ⊆ target := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi' := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [Fin.append_right] using hi'
  have hcard : source.card ≤ target.card := by
    calc
      source.card = (source.image (Fin.natAdd p)).card := by
        symm
        apply Finset.card_image_of_injective
        intro i j h
        apply Fin.ext
        simpa using congrArg Fin.val h
      _ ≤ target.card := Finset.card_le_card hsub
  simpa [source, target, PCP.DinurReingold.hammingDistance] using hcard

/-! ## The concrete layer family selected from Section V -/

/-- The number of vertices `5 q m²` of the level-`m` expander, where `q = strongFiberQ`. -/
def strongExpanderVertexCount (m : ℕ) : ℕ :=
  (5 * strongFiberQ) * m ^ 2

/-- The number of edges of the level-`m` expander: degree times vertex count, halved. -/
def strongExpanderEdgeCount (m : ℕ) : ℕ :=
  strongFiberDegree * strongExpanderVertexCount m / 2

theorem strongExpanderGraphAtMul_card_E (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (strongExpanderGraphAtMul m hm).E = strongExpanderEdgeCount m := by
  simpa [strongExpanderEdgeCount, strongExpanderVertexCount] using
    expanderEdgeCard (strongExpanderGraphAtMul m hm)

/-- Level `m` fits a padded layer with `M` message bits and `K` check bits and local check length
`q`: `2 ≤ m`, the expander has at least `M` edges, and `q` times its vertex count is at most `K`. -/
def strongExpanderLayerIndexPredicate (q M K m : ℕ) : Prop :=
  2 ≤ m ∧ M ≤ strongExpanderEdgeCount m ∧ q * strongExpanderVertexCount m ≤ K

/-- For all large enough `M` and `K = M / 2` some expander level fits a padded layer. -/
theorem exists_strongExpanderLayerIndexSupply
    (q : ℕ) (hq : 0 < q) (h4q : 4 * q < strongFiberDegree) :
    ∃ M₀ : ℕ, ∀ M K : ℕ, M₀ ≤ M → 2 * K = M →
      ∃ m : ℕ, strongExpanderLayerIndexPredicate q M K m := by
  obtain ⟨M₁, hM₁⟩ := exists_explicit_dense_index_for_half_layer
    (strongFiberDegree_pos) hq h4q (Nat.mul_pos (by norm_num) strongFiberQ_pos)
      (fun m hm => strongExpanderGraphAtMul m hm)
  refine ⟨M₁, ?_⟩
  intro M K hM hK
  obtain ⟨m, hm, hMcard, hqK⟩ := hM₁ M K hM hK
  refine ⟨m, hm, ?_, ?_⟩
  · simpa [strongExpanderEdgeCount, strongExpanderVertexCount] using hMcard
  · simpa [strongExpanderVertexCount] using hqK

/-- The data from which the padded error-reduction layers are built: a local code on
`Fin strongFiberDegree` with `q` check bits, relative distance `1/1024` and a circuit of size at
most `q * strongFiberDegree`; a family of expanders `graph_at m` with spectral bound
`strongFiberTheta`, together with explicit enumerations of their vertices and edges; and a
threshold above which every `(M, M/2)` has a fitting level. -/
structure StrongPaddedLayerSupply where
  q : ℕ
  localCode : LocalBinaryCode strongFiberDegree q
  circuit : SharedBinaryEncoderCircuit strongFiberDegree q
  circuit_eval : ∀ z, circuit.evalOutputs z = localCode.check z
  circuit_size : circuit.size ≤ q * strongFiberDegree
  q_pos : 0 < q
  local_distance : ∀ u z : Fin strongFiberDegree → Bool, u ≠ z →
    (1 / 1024 : ℝ) * strongFiberDegree ≤
      (PCP.DinurReingold.hammingDistance
        (localCodeword localCode u) (localCodeword localCode z) : ℝ)
  threshold : ℕ
  graph_at : ∀ m : ℕ, 2 ≤ m →
    ExpanderGraphAt strongFiberDegree strongFiberTheta (strongExpanderVertexCount m)
  /-- The explicit vertex and edge keys of the supplied graph at each level.  Carrying them is
  what lets the encoder's Tanner wiring be named by arithmetic instead of by the unspecified
  `Fintype.equivFin`; see `Codes.Spielman.ExplicitEnumeration`. -/
  keys_at : ∀ (m : ℕ) (hm : 2 ≤ m), KeyEnumeration (graph_at m hm)
  index_supply : ∀ M K : ℕ, threshold ≤ M → 2 * K = M →
    ∃ m : ℕ, strongExpanderLayerIndexPredicate q M K m

/-- A `StrongPaddedLayerSupply` exists, with `graph_at := strongExpanderGraphAtMul`. -/
theorem exists_strongPaddedLayerSupply : Nonempty StrongPaddedLayerSupply := by
  obtain ⟨q, S, C, _M₀, hC, hsize, hq, hdist, _hsupply, h4q⟩ :=
    exists_strong_padded_layer_supply
  obtain ⟨M₁, hM₁⟩ := exists_strongExpanderLayerIndexSupply q hq h4q
  exact ⟨{
    q := q
    localCode := S
    circuit := C
    circuit_eval := hC
    circuit_size := hsize
    q_pos := hq
    local_distance := hdist
    threshold := M₁
    graph_at := strongExpanderGraphAtMul
    keys_at := strongKeyEnumerationMul
    index_supply := hM₁
  }⟩

/-- A padded error-reduction layer with `M` message bits and `K` check bits: an expander with `n`
vertices and at least `M` edges, with explicit keys, such that `q * n ≤ K`. -/
structure StrongPaddedLayer (F : StrongPaddedLayerSupply) (M K : ℕ) where
  n : ℕ
  graph : ExpanderGraphAt strongFiberDegree strongFiberTheta n
  /-- The explicit vertex and edge keys of `graph`, taken from the supply. -/
  keys : KeyEnumeration graph
  message_le : M ≤ Fintype.card graph.E
  check_le : F.q * n ≤ K

/-- The least strong-expander level selected for a padded reduction. -/
noncomputable def strongPaddedLayerIndex (F : StrongPaddedLayerSupply)
    {M K : ℕ} (hM : F.threshold ≤ M) (hK : 2 * K = M) : ℕ := by
  classical
  let p : ℕ → Prop := fun m => strongExpanderLayerIndexPredicate F.q M K m
  have hp : ∃ m, p m := by
    simpa [p] using F.index_supply M K hM hK
  exact Nat.find hp

theorem strongPaddedLayerIndex_spec (F : StrongPaddedLayerSupply)
    {M K : ℕ} (hM : F.threshold ≤ M) (hK : 2 * K = M) :
    strongExpanderLayerIndexPredicate F.q M K
      (strongPaddedLayerIndex F hM hK) := by
  classical
  let p : ℕ → Prop := fun m => strongExpanderLayerIndexPredicate F.q M K m
  have hp : ∃ m, p m := by
    simpa [p] using F.index_supply M K hM hK
  simpa [strongPaddedLayerIndex, p] using Nat.find_spec hp

theorem strongPaddedLayerGraph_edgeCard (F : StrongPaddedLayerSupply)
    (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (F.graph_at m hm).E = strongExpanderEdgeCount m := by
  simpa [strongExpanderEdgeCount] using expanderEdgeCard (F.graph_at m hm)

/-- The padded layer at level `strongPaddedLayerIndex F hM hK` of the supply's expander family. -/
noncomputable def explicitStrongPaddedLayer (F : StrongPaddedLayerSupply)
    {M K : ℕ} (hM : F.threshold ≤ M) (hK : 2 * K = M) :
    StrongPaddedLayer F M K := by
  let m := strongPaddedLayerIndex F hM hK
  let hm := strongPaddedLayerIndex_spec F hM hK
  let hcard := strongPaddedLayerGraph_edgeCard F m hm.1
  refine {
    n := strongExpanderVertexCount m
    graph := F.graph_at m hm.1
    keys := F.keys_at m hm.1
    message_le := ?_
    check_le := ?_
  }
  · rw [hcard]
    exact hm.2.1
  · exact hm.2.2

theorem strongPaddedLayer_nonempty (F : StrongPaddedLayerSupply)
    {M K : ℕ} (hM : F.threshold ≤ M) (hK : 2 * K = M) :
    Nonempty (StrongPaddedLayer F M K) := by
  exact ⟨explicitStrongPaddedLayer F hM hK⟩

/-! ### The layer's wiring, read through the explicit enumeration

The encoder layer is `paddedGraphTannerCheckCircuit` at the explicitly enumerated Tanner graph
`KeyEnumeration.orderedTannerGraph`, characterized by `orderedTannerGraph_neighborhood_eq_iff`;
no `Fintype.equivFin` occurs in it. The graph carrying that wiring is `keys.keyExpander`, which
differs from `graph` only in the `incident` field, so the endpoints, and therefore the spectral
witness and every distance estimate, are unchanged. -/

/-- The layer's graph, with the incidence enumeration replaced by the key order. -/
noncomputable def StrongPaddedLayer.keyGraph
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) :
    ExpanderGraphAt strongFiberDegree strongFiberTheta L.n :=
  L.keys.keyExpander

/-- The layer's explicit labelling. -/
noncomputable def StrongPaddedLayer.labelling
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) :
    ExpanderLabelling L.keyGraph (Fintype.card L.graph.E) :=
  L.keys.labelling rfl

/-- The layer's Tanner wiring.
`Codes.Spielman.KeyEnumeration.orderedTannerGraph_neighborhood_eq_iff` characterizes
`tannerGraph.neighborhood v i = j` by decidable arithmetic on the two keys. -/
noncomputable def StrongPaddedLayer.tannerGraph
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) :
    OrderedTannerGraph (Fin (Fintype.card L.graph.E)) (Fin L.n) strongFiberDegree :=
  L.keys.orderedTannerGraph rfl

theorem StrongPaddedLayer.tannerGraph_eq_labelled
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) :
    L.tannerGraph = labelledOrderedTannerGraph L.keyGraph L.labelling := rfl

/-- The layer's wiring is determined by counting: `neighborhood v i = j` holds exactly when
there are a vertex `x` and an edge `e` at `x` whose key ranks are `v`, `i` and `j`. Every clause
on the right is a decidable arithmetic condition on the two supplied keys, and no
`Fintype.equivFin` occurs, so a fixed machine can be proved to output this wiring. -/
theorem StrongPaddedLayer.tannerGraph_neighborhood_eq_iff
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) (v : Fin L.n) (i : Fin strongFiberDegree)
    (j : Fin (Fintype.card L.graph.E)) :
    L.tannerGraph.neighborhood v i = j ↔
      ∃ (x : L.graph.V) (e : incidentEdges L.graph x),
        natRank L.keys.vertexKey x = (v : ℕ) ∧
        natRank (fun e' : incidentEdges L.graph x => L.keys.edgeKey e'.1) e = (i : ℕ) ∧
        natRank L.keys.edgeKey e.1 = (j : ℕ) :=
  L.keys.orderedTannerGraph_neighborhood_eq_iff rfl v i j

/-- The encoder layer of a padded layer, over its explicitly enumerated Tanner graph. -/
def StrongPaddedLayer.encoderCircuit
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) : SharedBinaryEncoderCircuit M K :=
  paddedGraphTannerCheckCircuit L.tannerGraph L.message_le L.check_le F.circuit

/-- The encoder layer, read as the labelled layer over `keyGraph`.  This is the form the
reduction estimates are stated in. -/
theorem StrongPaddedLayer.encoderCircuit_eq_labelled
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) :
    L.encoderCircuit =
      labelledTannerCheckCircuit L.keyGraph L.labelling L.message_le L.check_le F.circuit := rfl

/-- The decoder of the layer: 18 iterations of Spielman's parallel reduction round, starting
from the message estimate `x` with received check word `c`. -/
def StrongPaddedLayer.reduce
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) (x : Fin M → Bool) (c : Fin K → Bool) :
    Fin M → Bool :=
  labelledReductionIter L.keyGraph L.labelling L.message_le L.check_le F.localCode
    (1 / 1024 : ℝ) x c 18

/-- Lemma 18 for the padded layer: if `x` and the check word `c` are within `2⁻³² M` of `y` and
of its encoding, the decoder output is within the larger of the two halved distances of `y`. -/
theorem StrongPaddedLayer.reduce_bound
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) (x y : Fin M → Bool) (c : Fin K → Bool)
    (hmsg : (PCP.DinurReingold.hammingDistance x y : ℝ) ≤
      (1 / (2 ^ 32) : ℝ) * M)
    (hcheck : (PCP.DinurReingold.hammingDistance c
      ((L.encoderCircuit).evalOutputs y) : ℝ) ≤
      (1 / (2 ^ 32) : ℝ) * M) :
    (PCP.DinurReingold.hammingDistance (L.reduce x c) y : ℝ) ≤
      max ((PCP.DinurReingold.hammingDistance x y : ℝ) / 2)
        (PCP.DinurReingold.hammingDistance c (L.encoderCircuit.evalOutputs y) / 2) := by
  dsimp [StrongPaddedLayer.reduce, StrongPaddedLayer.encoderCircuit]
  apply labelledReductionIter_lemma18_bound L.keyGraph L.labelling L.message_le L.check_le
    F.localCode F.circuit F.circuit_eval
    rfl (strongFiberDegree_pos) (le_of_lt strongFiberTheta_pos)
    (by norm_num : (0 : ℝ) < 1 / 1024)
    (by norm_num : (0 : ℝ) < 1 / (2 ^ 32))
    (by norm_num [strongFiberTheta])
    (fun u z huz => F.local_distance u z huz)
    F.q_pos x y c hmsg hcheck

/-- The decoder fixes a message given its own check word. -/
theorem StrongPaddedLayer.reduce_fixed
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) (x : Fin M → Bool) :
    L.reduce x (L.encoderCircuit.evalOutputs x) = x := by
  dsimp [StrongPaddedLayer.reduce, StrongPaddedLayer.encoderCircuit]
  apply labelledReductionIter_fixed L.keyGraph L.labelling L.message_le L.check_le
    F.localCode F.circuit F.circuit_eval
    (by norm_num : (0 : ℝ) < 1 / 1024)
    strongFiberDegree_pos (fun u z huz => F.local_distance u z huz) x 18

/-- Close messages with equal check words are equal. -/
theorem StrongPaddedLayer.exact_check
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) (x y : Fin M → Bool)
    (hmsg : (PCP.DinurReingold.hammingDistance x y : ℝ) ≤
      (1 / (2 ^ 32) : ℝ) * (Fintype.card L.graph.E) / 2)
    (hcheck : L.encoderCircuit.evalOutputs x = L.encoderCircuit.evalOutputs y) :
    x = y := by
  dsimp [StrongPaddedLayer.encoderCircuit] at hcheck ⊢
  apply labelledTanner_exactCheck_separation L.keyGraph L.labelling L.message_le L.check_le
    F.localCode F.circuit F.circuit_eval
    rfl strongFiberDegree_pos (le_of_lt strongFiberTheta_pos)
    (by norm_num : (0 : ℝ) < 1 / 1024)
    (by norm_num : (0 : ℝ) < 1 / (2 ^ 32))
    (by norm_num [strongFiberTheta])
    (fun u z huz => F.local_distance u z huz) x y hmsg hcheck

/-- The encoder layer has size at most `K` times the size of the local circuit. -/
theorem StrongPaddedLayer.encoder_size_le
    {F : StrongPaddedLayerSupply} {M K : ℕ}
    (L : StrongPaddedLayer F M K) :
    L.encoderCircuit.size ≤ K * F.circuit.size := by
  have hsize := labelledTannerCheckCircuit_size_le L.keyGraph L.labelling
    L.message_le L.check_le F.circuit
  have hq : L.n ≤ K := by
    have hq' : 1 ≤ F.q := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt F.q_pos)
    have hnq : L.n ≤ F.q * L.n := by
      calc
        L.n = 1 * L.n := by simp
        _ ≤ F.q * L.n := Nat.mul_le_mul_right L.n hq'
    exact hnq.trans L.check_le
  have hsize' : L.encoderCircuit.size ≤ L.n * F.circuit.size := by
    rw [L.encoderCircuit_eq_labelled]
    exact hsize
  exact hsize'.trans (Nat.mul_le_mul_right F.circuit.size hq)

/-! ## The fixed base block and recursive data -/

theorem four_mul_nat (n : ℕ) : n + n + (n + n) = 4 * n := by
  simp [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm]

/-- The wiring-only circuit that outputs four copies `x ++ x ++ x ++ x` of its input. -/
def repeatFourCircuit (n : ℕ) :
    SharedBinaryEncoderCircuit n (4 * n) := by
  let W : SharedBinaryEncoderCircuit n n :=
    wireCircuit (fun i : Fin n => i)
  let W2 : SharedBinaryEncoderCircuit n (n + n) := parallel W W
  let W4 : SharedBinaryEncoderCircuit n ((n + n) + (n + n)) := parallel W2 W2
  exact castOutputs (by omega) W4

theorem repeatFourCircuit_evalOutputs (n : ℕ) (x : Fin n → Bool) :
    (repeatFourCircuit n).evalOutputs x =
      fun j =>
          (Fin.append (Fin.append x x) (Fin.append x x))
          (Fin.cast (four_mul_nat n).symm j) := by
  let W : SharedBinaryEncoderCircuit n n :=
    wireCircuit (fun i : Fin n => i)
  let W2 : SharedBinaryEncoderCircuit n (n + n) := parallel W W
  let W4 : SharedBinaryEncoderCircuit n ((n + n) + (n + n)) := parallel W2 W2
  have h : (n + n) + (n + n) = 4 * n := four_mul_nat n
  change (castOutputs h W4).evalOutputs x = _
  rw [castOutputs_evalOutputs]
  rw [parallel_evalOutputs, parallel_evalOutputs]
  simp [W,   wireCircuit_evalOutputs]

theorem repeatFourCircuit_message_distance
    (n : ℕ) (x y : Fin n → Bool) :
    PCP.DinurReingold.hammingDistance x y ≤
      PCP.DinurReingold.hammingDistance
        ((repeatFourCircuit n).evalOutputs x)
        ((repeatFourCircuit n).evalOutputs y) := by
  have hcast := hammingDistance_fin_cast (four_mul_nat n)
    (Fin.append (Fin.append x x) (Fin.append x x))
    (Fin.append (Fin.append y y) (Fin.append y y))
  rw [repeatFourCircuit_evalOutputs, repeatFourCircuit_evalOutputs]
  rw [hcast]
  have hleft := hammingDistance_fin_append_left
    (a := x) (c := y) (b := x) (d := y)
  have hright := hammingDistance_fin_append_left
    (a := Fin.append x x) (c := Fin.append y y)
    (b := Fin.append x x) (d := Fin.append y y)
  exact hleft.trans hright

/-- The base block of the recursive code: `repeatFourCircuit` at level `0`. -/
def baseCircuit (n₀ : ℕ) :
    SharedBinaryEncoderCircuit (messageLength n₀ 0) (blockLength n₀ 0) :=
  let hbase : 4 * messageLength n₀ 0 = blockLength n₀ 0 := by
    simp [messageLength, blockLength]
  castOutputs hbase (repeatFourCircuit (messageLength n₀ 0))

theorem repeatFourCircuit_size (n : ℕ) :
    (repeatFourCircuit n).size = 0 := by
  simp [repeatFourCircuit, castOutputs_size, parallel_size, wireCircuit_size]

theorem baseCircuit_size (n₀ : ℕ) : (baseCircuit n₀).size = 0 := by
  have hbase : 4 * messageLength n₀ 0 = blockLength n₀ 0 := by
    simp [messageLength, blockLength]
  have hsize := castOutputs_size hbase (repeatFourCircuit (messageLength n₀ 0))
  simpa [baseCircuit, hbase] using hsize.trans (repeatFourCircuit_size _)

/-- The data of the recursive code of Theorem 19: a padded-layer supply, a base width
`n₀ ≥ threshold`, a gate-free base circuit of relative distance at least `1 / (4 n₀)`, and at each
level `k` the two padded layers `layerA k` (computing `Aₖ` from the message) and `layerC k`
(computing the final checks from the lower codeword). -/
structure StrongRecursiveData where
  supply : StrongPaddedLayerSupply
  n₀ : ℕ
  threshold_le_n₀ : supply.threshold ≤ n₀
  n₀_pos : 0 < n₀
  base : SharedBinaryEncoderCircuit (messageLength n₀ 0) (blockLength n₀ 0)
  base_size : base.size = 0
  base_distance : ∀ x y : Fin (messageLength n₀ 0) → Bool, x ≠ y →
    (1 / (4 * n₀ : ℝ)) ≤
      relativeDistance (base.evalOutputs x) (base.evalOutputs y)
  layerA : ∀ k, StrongPaddedLayer supply
    (messageLength n₀ (k + 1)) (messageLength n₀ k)
  layerC : ∀ k, StrongPaddedLayer supply
    (blockLength n₀ k) (messageLength n₀ (k + 1))

/-- The `RecursiveEncoderData` given by the encoder circuits of the layers. -/
def StrongRecursiveData.encoderData (D : StrongRecursiveData) :
    RecursiveEncoderData D.n₀ where
  base := D.base
  reductionA := fun k => { circuit := (D.layerA k).encoderCircuit }
  reductionC := fun k => { circuit := (D.layerC k).encoderCircuit }

/-- The base block has relative distance at least `1 / (4 n₀)` between distinct messages. -/
theorem baseCircuit_distance
    (n₀ : ℕ) (hn₀ : 0 < n₀)
    (x y : Fin (messageLength n₀ 0) → Bool) (hxy : x ≠ y) :
    (1 / (4 * n₀ : ℝ)) ≤
      relativeDistance ((baseCircuit n₀).evalOutputs x) ((baseCircuit n₀).evalOutputs y) := by
  have hmsg : 0 < PCP.DinurReingold.hammingDistance x y := by
    have hne : PCP.DinurReingold.hammingDistance x y ≠ 0 := by
      intro hz
      apply hxy
      apply funext
      intro i
      by_contra hne'
      have hi : i ∈ (Finset.univ.filter (fun j => x j ≠ y j)) := by
        simp [hne']
      have : 0 < (Finset.univ.filter (fun j => x j ≠ y j)).card :=
        Finset.card_pos.mpr ⟨i, hi⟩
      exact this.ne' hz
    exact Nat.pos_of_ne_zero hne
  have hdist_nat := repeatFourCircuit_message_distance (messageLength n₀ 0) x y
  have hdist_real :
      (PCP.DinurReingold.hammingDistance x y : ℝ) ≤
      (PCP.DinurReingold.hammingDistance
        ((baseCircuit n₀).evalOutputs x)
        ((baseCircuit n₀).evalOutputs y) : ℝ) := by
    have hbase : 4 * messageLength n₀ 0 = blockLength n₀ 0 := by
      simp [messageLength, blockLength]
    have hcast :
        PCP.DinurReingold.hammingDistance
            ((baseCircuit n₀).evalOutputs x) ((baseCircuit n₀).evalOutputs y) =
          PCP.DinurReingold.hammingDistance
            ((repeatFourCircuit (messageLength n₀ 0)).evalOutputs x)
            ((repeatFourCircuit (messageLength n₀ 0)).evalOutputs y) := by
      have hx := castOutputs_evalOutputs hbase
        (repeatFourCircuit (messageLength n₀ 0)) x
      have hy := castOutputs_evalOutputs hbase
        (repeatFourCircuit (messageLength n₀ 0)) y
      rw [show (baseCircuit n₀).evalOutputs x = _ by simpa [baseCircuit] using hx,
        show (baseCircuit n₀).evalOutputs y = _ by simpa [baseCircuit] using hy]
      exact hammingDistance_fin_cast hbase
        ((repeatFourCircuit (messageLength n₀ 0)).evalOutputs x)
        ((repeatFourCircuit (messageLength n₀ 0)).evalOutputs y)
    have hdist_nat' :
        PCP.DinurReingold.hammingDistance x y ≤
          PCP.DinurReingold.hammingDistance
            ((baseCircuit n₀).evalOutputs x) ((baseCircuit n₀).evalOutputs y) := by
      calc
        PCP.DinurReingold.hammingDistance x y ≤
            PCP.DinurReingold.hammingDistance
              ((repeatFourCircuit (messageLength n₀ 0)).evalOutputs x)
              ((repeatFourCircuit (messageLength n₀ 0)).evalOutputs y) := hdist_nat
        _ = _ := hcast.symm
    exact_mod_cast hdist_nat'
  have hden : (0 : ℝ) < 4 * n₀ := by
    exact_mod_cast (Nat.mul_pos (by norm_num) hn₀)
  unfold relativeDistance
  have hham :
      RobustLTC.hammingDistance ((baseCircuit n₀).evalOutputs x)
          ((baseCircuit n₀).evalOutputs y) =
        PCP.DinurReingold.hammingDistance ((baseCircuit n₀).evalOutputs x)
          ((baseCircuit n₀).evalOutputs y) := by
    rfl
  rw [hham]
  rw [show Fintype.card (Fin (blockLength n₀ 0)) = 4 * n₀ by
    rw [Fintype.card_fin]
    simp [blockLength]]
  norm_num [Nat.cast_mul]
  have hone : (1 : ℝ) ≤ PCP.DinurReingold.hammingDistance x y := by
    exact_mod_cast hmsg
  have hone' : (1 : ℝ) ≤
      PCP.DinurReingold.hammingDistance
        ((baseCircuit n₀).evalOutputs x) ((baseCircuit n₀).evalOutputs y) :=
    hone.trans hdist_real
  have hbase : (1 : ℝ) / (4 * n₀) ≤
      (PCP.DinurReingold.hammingDistance
        ((baseCircuit n₀).evalOutputs x) ((baseCircuit n₀).evalOutputs y) : ℝ) /
        (4 * n₀) := by
    apply (div_le_div_iff₀ hden hden).2
    nlinarith
  convert hbase using 1; ring

/-! ## The explicit supply

`exists_strongPaddedLayerSupply` only produces a `Nonempty`, and `Classical.choice` on it reveals
nothing about the element returned. Since `StrongPaddedLayerSupply` carries two infinite families
(`graph_at` and `index_supply`) that no other field constrains, a chosen supply would give an
encoder about which no equation is provable, and in particular no fixed Turing machine could be
proved to compute it. The definitions below therefore build the supply as a `def`, with
`graph_at := strongExpanderGraphAtMul` definitionally.

Everything in `StrongPaddedLayerSupply` except `graph_at` is a single finite object of size
independent of the recursion level: the check length `q`, the local code on
`Fin strongFiberDegree`, its circuit, and the threshold. Bundling them in `StrongLocalSupply` lets
the explicit supply be written as a `def` (a `Classical.choice` on a `Nonempty` cannot be
destructured inside a data-valued definition, only inside a proof). -/

/-- The level-independent part of a `StrongPaddedLayerSupply`: the constant-size local code, its
circuit, and the quantitative facts about them. -/
structure StrongLocalSupply where
  /-- The check length of the local code. -/
  q : ℕ
  /-- The constant-size local code. -/
  localCode : LocalBinaryCode strongFiberDegree q
  /-- A circuit computing the local code's check map. -/
  circuit : SharedBinaryEncoderCircuit strongFiberDegree q
  /-- The circuit computes the check map. -/
  circuit_eval : ∀ z, circuit.evalOutputs z = localCode.check z
  /-- The circuit has the expected size. -/
  circuit_size : circuit.size ≤ q * strongFiberDegree
  /-- The check length is positive. -/
  q_pos : 0 < q
  /-- The local code's distance. -/
  local_distance : ∀ u z : Fin strongFiberDegree → Bool, u ≠ z →
    (1 / 1024 : ℝ) * strongFiberDegree ≤
      (PCP.DinurReingold.hammingDistance
        (localCodeword localCode u) (localCodeword localCode z) : ℝ)
  /-- The check length is small compared with the fiber degree. -/
  q_lt_degree : 4 * q < strongFiberDegree

/-- The constant-size local supply exists: this is the content of
`exists_strong_padded_layer_supply`, with the (level-dependent) expander clause dropped. -/
theorem nonempty_strongLocalSupply : Nonempty StrongLocalSupply := by
  obtain ⟨q, S, C, _M₀, hC, hsize, hq, hdist, _hsupply, h4q⟩ :=
    exists_strong_padded_layer_supply
  exact ⟨{ q := q
           localCode := S
           circuit := C
           circuit_eval := hC
           circuit_size := hsize
           q_pos := hq
           local_distance := hdist
           q_lt_degree := h4q }⟩

/-- The chosen constant-size local supply.  Unlike a chosen *family*, one chosen finite object is
harmless for machine constructions: it can be hard-coded in a transition table. -/
noncomputable def strongLocalSupply : StrongLocalSupply :=
  Classical.choice nonempty_strongLocalSupply

/-- The threshold above which the explicit arithmetic expander family supplies an index. -/
noncomputable def strongLocalThreshold : ℕ :=
  Classical.choose (exists_strongExpanderLayerIndexSupply strongLocalSupply.q
    strongLocalSupply.q_pos strongLocalSupply.q_lt_degree)

/-- Every `(M, M/2)` with `strongLocalThreshold ≤ M` has a fitting expander level. -/
theorem strongLocalThreshold_spec :
    ∀ M K : ℕ, strongLocalThreshold ≤ M → 2 * K = M →
      ∃ m : ℕ, strongExpanderLayerIndexPredicate strongLocalSupply.q M K m :=
  Classical.choose_spec (exists_strongExpanderLayerIndexSupply strongLocalSupply.q
    strongLocalSupply.q_pos strongLocalSupply.q_lt_degree)

/-! ### The explicit supply -/

/-- **The explicit supply.**  Identical to the witness constructed inside the proof of
`exists_strongPaddedLayerSupply`, but as a `def`, so that its `graph_at` field is definitionally
the explicit arithmetic family `strongExpanderGraphAtMul`. -/
noncomputable def explicitStrongPaddedLayerSupply : StrongPaddedLayerSupply where
  q := strongLocalSupply.q
  localCode := strongLocalSupply.localCode
  circuit := strongLocalSupply.circuit
  circuit_eval := strongLocalSupply.circuit_eval
  circuit_size := strongLocalSupply.circuit_size
  q_pos := strongLocalSupply.q_pos
  local_distance := strongLocalSupply.local_distance
  threshold := strongLocalThreshold
  graph_at := strongExpanderGraphAtMul
  keys_at := strongKeyEnumerationMul
  index_supply := strongLocalThreshold_spec

/-- The graph family of `explicitStrongPaddedLayerSupply` is the explicit arithmetic family, by
`rfl`. -/
theorem explicitStrongPaddedLayerSupply_graph_at :
    explicitStrongPaddedLayerSupply.graph_at = strongExpanderGraphAtMul := rfl

/-! ### The recursive data as a function of the supply -/

/-- The recursive data built from a given padded-layer supply.  `explicitStrongRecursiveData`
below is this construction applied to `explicitStrongPaddedLayerSupply`. -/
noncomputable def strongRecursiveDataOfSupply (F : StrongPaddedLayerSupply) :
    StrongRecursiveData := by
  let n₀ := max F.threshold 1
  have hA : ∀ k, F.threshold ≤ messageLength n₀ (k + 1) := by
    intro k
    have hn : F.threshold ≤ n₀ := by simp [n₀]
    have hpowpos : 0 < 2 ^ (k + 1) := by positivity
    have hpow : 1 ≤ 2 ^ (k + 1) := by omega
    have hmul : n₀ ≤ messageLength n₀ (k + 1) := by
      simp only [messageLength]
      calc
        n₀ = n₀ * 1 := by simp
        _ ≤ n₀ * 2 ^ (k + 1) := Nat.mul_le_mul_left n₀ hpow
    exact hn.trans hmul
  have hC : ∀ k, F.threshold ≤ blockLength n₀ k := by
    have hn : F.threshold ≤ n₀ := by simp [n₀]
    intro k
    cases k with
    | zero => simp [blockLength]; omega
    | succ k =>
        have hm : n₀ ≤ messageLength n₀ (k + 1) := by
          have hpowpos : 0 < 2 ^ (k + 1) := by positivity
          have hpow : 1 ≤ 2 ^ (k + 1) := by omega
          simp only [messageLength]
          calc
            n₀ = n₀ * 1 := by simp
            _ ≤ n₀ * 2 ^ (k + 1) := Nat.mul_le_mul_left n₀ hpow
        simp [blockLength]
        omega
  let A : ∀ k, StrongPaddedLayer F
      (messageLength n₀ (k + 1)) (messageLength n₀ k) := fun k =>
    explicitStrongPaddedLayer F (hA k) (messageLength_succ n₀ k).symm
  let C : ∀ k, StrongPaddedLayer F
      (blockLength n₀ k) (messageLength n₀ (k + 1)) := fun k =>
    explicitStrongPaddedLayer F (hC k) (by
      calc
        2 * messageLength n₀ (k + 1) = messageLength n₀ (k + 2) :=
          (messageLength_succ n₀ (k + 1)).symm
        _ = blockLength n₀ k :=
          (blockLength_eq_messageLength_succ_succ n₀ k).symm)
  have hn₀ : 0 < n₀ := by simp [n₀]
  exact {
    supply := F
    n₀ := n₀
    threshold_le_n₀ := by simp [n₀]
    n₀_pos := hn₀
    base := baseCircuit n₀
    base_size := baseCircuit_size n₀
    base_distance := by
      intro x y hxy
      exact baseCircuit_distance n₀ hn₀ x y hxy
    layerA := A
    layerC := C
  }

/-- **The explicit recursive data.**  Definitionally
`strongRecursiveDataOfSupply explicitStrongPaddedLayerSupply`, so its expander family is the
explicit arithmetic one (`explicitStrongRecursiveData_graph_at`). -/
noncomputable def explicitStrongRecursiveData : StrongRecursiveData :=
  strongRecursiveDataOfSupply explicitStrongPaddedLayerSupply

/-- The explicit graph family survives definitionally into the recursive data. -/
theorem explicitStrongRecursiveData_graph_at :
    explicitStrongRecursiveData.supply.graph_at = strongExpanderGraphAtMul := rfl

/-- `StrongRecursiveData` is inhabited, by `explicitStrongRecursiveData`. -/
theorem exists_strongRecursiveData : Nonempty StrongRecursiveData :=
  ⟨explicitStrongRecursiveData⟩

/-! ## The recursive distance induction (Spielman, Theorem 19) -/

/-- The level-`k` codeword of the recursive code: the output of `recursiveCircuit` on `x`. -/
def recursiveCodeword (D : StrongRecursiveData) (k : ℕ)
    (x : Fin (messageLength D.n₀ k) → Bool) :
    Fin (blockLength D.n₀ k) → Bool :=
  (recursiveCircuit D.encoderData k).evalOutputs x

/-- The relative distance guaranteed at every level: `min (1 / (4 n₀)) (2⁻³² / 8)`. -/
def recursiveDistanceConstant (D : StrongRecursiveData) : ℝ :=
  min (1 / (4 * D.n₀ : ℝ)) ((1 / (2 ^ 32 : ℝ)) / 8)

theorem blockLength_succ_eq_two (n₀ k : ℕ) :
    blockLength n₀ (k + 1) = 2 * blockLength n₀ k := by
  calc
    blockLength n₀ (k + 1) = messageLength n₀ (k + 3) :=
      blockLength_eq_messageLength_succ_succ n₀ (k + 1)
    _ = 2 * messageLength n₀ (k + 2) := by
      simpa [Nat.add_assoc] using messageLength_succ n₀ (k + 2)
    _ = 2 * blockLength n₀ k := by
      rw [blockLength_eq_messageLength_succ_succ]

theorem blockLength_pos {n₀ : ℕ} (hn₀ : 0 < n₀) (k : ℕ) :
    0 < blockLength n₀ k := by
  rw [blockLength_eq_messageLength_succ_succ]
  simp only [messageLength]
  positivity

theorem recursiveLayerSize_sum_le (n₀ k : ℕ) :
    (∑ j ∈ Finset.range k,
      (messageLength n₀ j + messageLength n₀ (j + 1))) ≤
      3 * messageLength n₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      calc
        (∑ x ∈ Finset.range k,
            (messageLength n₀ x + messageLength n₀ (x + 1))) +
            (messageLength n₀ k + messageLength n₀ (k + 1)) ≤
          3 * messageLength n₀ k +
            (messageLength n₀ k + messageLength n₀ (k + 1)) :=
          Nat.add_le_add_right ih _
        _ = 3 * messageLength n₀ (k + 1) := by
          rw [messageLength_succ n₀ k]
          omega

/-- The level-`k` encoder has size at most `3 * |local circuit| * messageLength n₀ k`, linear in
the message length. -/
theorem recursiveCircuit_size_le (D : StrongRecursiveData) (k : ℕ) :
    (recursiveCircuit D.encoderData k).size ≤
      3 * D.supply.circuit.size * messageLength D.n₀ k := by
  rw [recursiveCircuit_size]
  change D.base.size +
      ∑ j ∈ Finset.range k,
        ((D.layerA j).encoderCircuit.size + (D.layerC j).encoderCircuit.size) ≤ _
  rw [D.base_size, Nat.zero_add]
  have hsumSize :
      (∑ j ∈ Finset.range k,
        ((D.layerA j).encoderCircuit.size + (D.layerC j).encoderCircuit.size)) ≤
        ∑ j ∈ Finset.range k,
          (messageLength D.n₀ j * D.supply.circuit.size +
            messageLength D.n₀ (j + 1) * D.supply.circuit.size) := by
    apply Finset.sum_le_sum
    intro j hj
    exact Nat.add_le_add
      (D.layerA j).encoder_size_le (D.layerC j).encoder_size_le
  have hsumMass :
      (∑ j ∈ Finset.range k,
        (messageLength D.n₀ j * D.supply.circuit.size +
          messageLength D.n₀ (j + 1) * D.supply.circuit.size)) ≤
        (3 * messageLength D.n₀ k) * D.supply.circuit.size := by
    calc
      (∑ j ∈ Finset.range k,
          (messageLength D.n₀ j * D.supply.circuit.size +
            messageLength D.n₀ (j + 1) * D.supply.circuit.size)) =
          (∑ j ∈ Finset.range k,
            (messageLength D.n₀ j + messageLength D.n₀ (j + 1))) *
              D.supply.circuit.size := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Nat.add_mul]
      _ ≤ (3 * messageLength D.n₀ k) * D.supply.circuit.size := by
        exact Nat.mul_le_mul_right D.supply.circuit.size
          (recursiveLayerSize_sum_le D.n₀ k)
  calc
    (∑ j ∈ Finset.range k,
      ((D.layerA j).encoderCircuit.size + (D.layerC j).encoderCircuit.size)) ≤
        (3 * messageLength D.n₀ k) * D.supply.circuit.size :=
      hsumSize.trans hsumMass
    _ = 3 * D.supply.circuit.size * messageLength D.n₀ k := by ring

theorem recursiveCodeword_eval_succ (D : StrongRecursiveData) (k : ℕ)
    (x : Fin (messageLength D.n₀ (k + 1)) → Bool) :
    recursiveCodeword D (k + 1) x =
      fun j =>
        (Fin.append
          (Fin.append x
            (recursiveCodeword D k
              ((D.layerA k).encoderCircuit.evalOutputs x)))
          ((D.layerC k).encoderCircuit.evalOutputs
            (recursiveCodeword D k
              ((D.layerA k).encoderCircuit.evalOutputs x))))
          (Fin.cast (blockLength_succ D.n₀ k) j) := by
  unfold recursiveCodeword
  simpa [StrongRecursiveData.encoderData, StrongPaddedLayer.encoderCircuit,
    ErrorReductionLayer.check] using
    (recursiveCircuit_evalOutputs D.encoderData (k + 1) x)

/-- The distance part of Spielman's Theorem 19: at every level `k`, distinct messages have
recursive codewords at relative distance at least `recursiveDistanceConstant D`. -/
theorem recursiveCodeword_relativeDistance
    (D : StrongRecursiveData) (k : ℕ)
    (x y : Fin (messageLength D.n₀ k) → Bool) (hxy : x ≠ y) :
    recursiveDistanceConstant D ≤
      relativeDistance (recursiveCodeword D k x) (recursiveCodeword D k y) := by
  induction k with
  | zero =>
      exact le_trans (min_le_left _ _) (D.base_distance x y hxy)
  | succ k ih =>
      let topX : Fin (messageLength D.n₀ k) → Bool :=
        (D.layerA k).encoderCircuit.evalOutputs x
      let topY : Fin (messageLength D.n₀ k) → Bool :=
        (D.layerA k).encoderCircuit.evalOutputs y
      let lowerX : Fin (blockLength D.n₀ k) → Bool :=
        recursiveCodeword D k topX
      let lowerY : Fin (blockLength D.n₀ k) → Bool :=
        recursiveCodeword D k topY
      let checkX : Fin (messageLength D.n₀ (k + 1)) → Bool :=
        (D.layerC k).encoderCircuit.evalOutputs lowerX
      let checkY : Fin (messageLength D.n₀ (k + 1)) → Bool :=
        (D.layerC k).encoderCircuit.evalOutputs lowerY
      let rawX :=
        Fin.append (Fin.append x lowerX) checkX
      let rawY :=
        Fin.append (Fin.append y lowerY) checkY
      have hblock : 0 < blockLength D.n₀ (k + 1) :=
        blockLength_pos D.n₀_pos (k + 1)
      have hlowerBlock : 0 < blockLength D.n₀ k :=
        blockLength_pos D.n₀_pos k
      have hrawX : recursiveCodeword D (k + 1) x =
          fun j => rawX (Fin.cast (blockLength_succ D.n₀ k) j) := by
        rw [recursiveCodeword_eval_succ]
      have hrawY : recursiveCodeword D (k + 1) y =
          fun j => rawY (Fin.cast (blockLength_succ D.n₀ k) j) := by
        rw [recursiveCodeword_eval_succ]
      have htotal :
            PCP.DinurReingold.hammingDistance
              (recursiveCodeword D (k + 1) x)
              (recursiveCodeword D (k + 1) y) =
            PCP.DinurReingold.hammingDistance rawX rawY := by
        rw [hrawX, hrawY]
        exact hammingDistance_fin_cast
          (blockLength_succ D.n₀ k).symm rawX rawY
      have htop_le : PCP.DinurReingold.hammingDistance x y ≤
          PCP.DinurReingold.hammingDistance rawX rawY := by
        exact (hammingDistance_fin_append_left x y lowerX lowerY).trans
          (hammingDistance_fin_append_left
            (Fin.append x lowerX) (Fin.append y lowerY) checkX checkY)
      have hlower_le : PCP.DinurReingold.hammingDistance lowerX lowerY ≤
          PCP.DinurReingold.hammingDistance rawX rawY := by
        exact (hammingDistance_fin_append_right x y lowerX lowerY).trans
          (hammingDistance_fin_append_left
            (Fin.append x lowerX) (Fin.append y lowerY) checkX checkY)
      have hcheck_le : PCP.DinurReingold.hammingDistance checkX checkY ≤
          PCP.DinurReingold.hammingDistance rawX rawY := by
        exact hammingDistance_fin_append_right
          (Fin.append x lowerX) (Fin.append y lowerY) checkX checkY
      by_contra hbad
      have hrel : relativeDistance
          (recursiveCodeword D (k + 1) x)
          (recursiveCodeword D (k + 1) y) < recursiveDistanceConstant D :=
        lt_of_not_ge hbad
      have hrel' :
          (PCP.DinurReingold.hammingDistance
            (recursiveCodeword D (k + 1) x)
            (recursiveCodeword D (k + 1) y) : ℝ) /
            (blockLength D.n₀ (k + 1) : ℝ) < recursiveDistanceConstant D := by
        unfold relativeDistance at hrel
        rw [Fintype.card_fin] at hrel
        have hham :
            RobustLTC.hammingDistance
                (recursiveCodeword D (k + 1) x)
                (recursiveCodeword D (k + 1) y) =
              PCP.DinurReingold.hammingDistance
                (recursiveCodeword D (k + 1) x)
                (recursiveCodeword D (k + 1) y) := by
          rfl
        rw [hham] at hrel
        exact hrel
      have htotal_lt :
          (PCP.DinurReingold.hammingDistance rawX rawY : ℝ) <
            recursiveDistanceConstant D * blockLength D.n₀ (k + 1) := by
        have hdiv := (div_lt_iff₀ (by exact_mod_cast hblock)).mp hrel'
        rw [htotal] at hdiv
        exact hdiv
      have hraw_lt :
          (PCP.DinurReingold.hammingDistance rawX rawY : ℝ) <
            recursiveDistanceConstant D * (2 * blockLength D.n₀ k) := by
        have hbs :
            (blockLength D.n₀ (k + 1) : ℝ) =
              2 * (blockLength D.n₀ k : ℝ) := by
          exact_mod_cast blockLength_succ_eq_two D.n₀ k
        rw [hbs] at htotal_lt
        exact htotal_lt
      have hdelta_pos : 0 < recursiveDistanceConstant D := by
        dsimp [recursiveDistanceConstant]
        have hden : (0 : ℝ) < 4 * D.n₀ := by
          exact_mod_cast (Nat.mul_pos (by norm_num) D.n₀_pos)
        exact lt_min (one_div_pos.mpr hden) (by norm_num)
      have hdelta_gamma :
          recursiveDistanceConstant D ≤ (1 / (2 ^ 32 : ℝ)) / 8 :=
        min_le_right _ _
      have htop_lt :
          (PCP.DinurReingold.hammingDistance x y : ℝ) <
            (1 / (2 ^ 32 : ℝ)) * (Fintype.card (D.layerA k).graph.E) / 2 := by
        have hMcard := (D.layerA k).message_le
        have hMcardR :
            (messageLength D.n₀ (k + 1) : ℝ) ≤
              Fintype.card (D.layerA k).graph.E := by
          exact_mod_cast hMcard
        have hmsg := htop_le
        have hmsgR :
            (PCP.DinurReingold.hammingDistance x y : ℝ) ≤
              PCP.DinurReingold.hammingDistance rawX rawY := by
          exact_mod_cast hmsg
        have hB :
            (blockLength D.n₀ k : ℝ) =
              2 * messageLength D.n₀ (k + 1) := by
          have hBnat : blockLength D.n₀ k =
              2 * messageLength D.n₀ (k + 1) := by
            rw [blockLength_eq_messageLength_succ_succ]
            simpa [Nat.add_assoc] using messageLength_succ D.n₀ (k + 1)
          exact_mod_cast hBnat
        have hfour :
            recursiveDistanceConstant D * (2 * (blockLength D.n₀ k : ℝ)) ≤
              (1 / (2 ^ 32 : ℝ)) *
                (messageLength D.n₀ (k + 1) : ℝ) / 2 := by
          rw [hB]
          nlinarith [hdelta_gamma]
        have hraw_lt' :
            (PCP.DinurReingold.hammingDistance rawX rawY : ℝ) <
              (1 / (2 ^ 32 : ℝ)) *
                (messageLength D.n₀ (k + 1) : ℝ) / 2 :=
          hraw_lt.trans_le hfour
        have hscale :
            (1 / (2 ^ 32 : ℝ)) *
                (messageLength D.n₀ (k + 1) : ℝ) / 2 ≤
              (1 / (2 ^ 32 : ℝ)) *
                Fintype.card (D.layerA k).graph.E / 2 := by
          apply div_le_div_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hMcardR (by positivity)
          · norm_num
        exact hmsgR.trans_lt (hraw_lt'.trans_le hscale)
      have hlower_close :
          (PCP.DinurReingold.hammingDistance lowerX lowerY : ℝ) <
            recursiveDistanceConstant D * (2 * (blockLength D.n₀ k : ℝ)) := by
        have hlowerR :
            (PCP.DinurReingold.hammingDistance lowerX lowerY : ℝ) ≤
              PCP.DinurReingold.hammingDistance rawX rawY := by
          exact_mod_cast hlower_le
        have hraw_lt' :
            (PCP.DinurReingold.hammingDistance rawX rawY : ℝ) <
              recursiveDistanceConstant D * (2 * (blockLength D.n₀ k : ℝ)) :=
          hraw_lt
        nlinarith [hdelta_pos, hlowerR, hraw_lt']
      have hcheck_bound :
          (PCP.DinurReingold.hammingDistance checkX
            ((D.layerC k).encoderCircuit.evalOutputs lowerY) : ℝ) ≤
            (1 / (2 ^ 32 : ℝ)) * blockLength D.n₀ k := by
        have hcheckR :
            (PCP.DinurReingold.hammingDistance checkX checkY : ℝ) ≤
              PCP.DinurReingold.hammingDistance rawX rawY := by
          exact_mod_cast hcheck_le
        change (PCP.DinurReingold.hammingDistance checkX checkY : ℝ) ≤ _
        nlinarith [hdelta_gamma, hcheckR, hraw_lt]
      have hmsg_bound :
          (PCP.DinurReingold.hammingDistance lowerX lowerY : ℝ) ≤
            (1 / (2 ^ 32 : ℝ)) * blockLength D.n₀ k := by
        have hraw_lt' := hraw_lt
        have hmsgR :
            (PCP.DinurReingold.hammingDistance lowerX lowerY : ℝ) ≤
              PCP.DinurReingold.hammingDistance rawX rawY := by
          exact_mod_cast hlower_le
        nlinarith [hdelta_gamma, hmsgR, hraw_lt']
      have hreduce := (D.layerC k).reduce_bound lowerX lowerY checkX
        hmsg_bound hcheck_bound
      have hreduce_lt :
          (PCP.DinurReingold.hammingDistance
            ((D.layerC k).reduce lowerX checkX) lowerY : ℝ) <
            recursiveDistanceConstant D * (blockLength D.n₀ k : ℝ) := by
        have hmax : max
            ((PCP.DinurReingold.hammingDistance lowerX lowerY : ℝ) / 2)
            ((PCP.DinurReingold.hammingDistance checkX checkY : ℝ) / 2) <
            recursiveDistanceConstant D * (blockLength D.n₀ k : ℝ) := by
          have hcheckR :
              (PCP.DinurReingold.hammingDistance checkX checkY : ℝ) ≤
                PCP.DinurReingold.hammingDistance rawX rawY := by
            exact_mod_cast hcheck_le
          apply max_lt
          · nlinarith [hlower_close]
          · nlinarith [hdelta_pos, hlowerBlock, hcheckR, hraw_lt]
        exact hreduce.trans_lt hmax
      have hfixed : (D.layerC k).reduce lowerX checkX = lowerX := by
        exact (D.layerC k).reduce_fixed lowerX
      have hlower_close' :
          (PCP.DinurReingold.hammingDistance lowerX lowerY : ℝ) <
            recursiveDistanceConstant D * (blockLength D.n₀ k : ℝ) := by
        simpa [hfixed] using hreduce_lt
      by_cases htop_eq : topX = topY
      · have hA := (D.layerA k).exact_check x y (le_of_lt htop_lt) (by
          simpa [topX, topY] using htop_eq)
        exact hxy hA
      · have hih := ih topX topY htop_eq
        have hihR : recursiveDistanceConstant D ≤
            (RobustLTC.hammingDistance lowerX lowerY : ℝ) /
              (blockLength D.n₀ k : ℝ) := by
          simpa [relativeDistance, Fintype.card_fin, lowerX, lowerY] using hih
        have hham : RobustLTC.hammingDistance lowerX lowerY =
            PCP.DinurReingold.hammingDistance lowerX lowerY := by
          rfl
        rw [hham] at hihR
        have hih' := hihR
        have hih'' := (le_div_iff₀ (by exact_mod_cast hlowerBlock)).mp hih'
        linarith

end

end Codes.Spielman
