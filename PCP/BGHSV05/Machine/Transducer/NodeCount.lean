import PCP.BGHSV05.Machine.Transducer.LiveCount

/-!
# Node counts of the Spielman systematic circuit

`SharedBinaryEncoderCircuit.size` counts only the gates (`not`/`and`/`xor` nodes), and
`spielmanSystematicCircuit_size_le` shows that count is `O(N)`.  But `circuitLayeredProgram`
is indexed by `nNodes`, not by `size`: every layer carries one gate per node, alias nodes
(`var`/`wire`) included, because a node that is already computed has to be carried forward by a
`copy` gate.  So the length of a request word built from `circuitLayeredProgram` is governed by
`nNodes`.

This file bounds `nNodes` from below, and the bound is quadratic: the Tanner check circuit
allocates one fresh `var` node per (vertex, message position) pair, so

  `right * message ≤ (tannerCheckCircuit G C).nNodes`   (`tannerCheckCircuit_nNodes_ge`)

Since the padded Tanner layer of `bghsv2EccData` at level `k` has `message = Θ(M)` and
`right = n = Θ(M)` (the expander's vertex count is within a constant factor of its edge count,
as `strongExpanderLayerIndexPredicate` requires), that is `Θ(M²)` nodes for a layer of
message length `M`, and hence `Ω(N²)` nodes for `spielmanSystematicCircuit D N`
(`spielmanSystematicCircuit_nNodes_ge_sq`).

## Where the quadratic count comes from

`tannerNeighborhoodCircuit G C v = compose (wireCircuit (G.neighborhood v)) C`, and
`wireCircuit f : SharedBinaryEncoderCircuit inputs outputs` has `nNodes = inputs`, the whole
message width, not the `degree` positions actually read.  Those `inputs` nodes are
`SharedNode.var` aliases; they cost no gates, which is why `size` stays linear.  But they are
nodes, they are replicated once per Tanner vertex, and `circuitLayeredProgram` pays for every one
of them in every layer.

The blowup comes from the representation, not from the code: almost all of these alias nodes are
dead, and the live-node count is linear (section 4,
`exists_spielmanSystematicCircuit_liveCount_le`).  The `eccStar` request uses the live layering
`circuitLiveProgram`, so the quadratic bound here does not apply to it.
-/

namespace PCP.BGHSV05
section

open Codes.Spielman
open Codes.Spielman.VariableLength
open Codes.Spielman.SharedBinaryEncoderCircuit
open PCP.DinurReingold.CodeAssembly

noncomputable section

/-! ### 1. Node counts of the combinators -/

@[simp] theorem castOutputs_nNodes {inputs outputs outputs' : ℕ} (h : outputs = outputs')
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    (castOutputs h C).nNodes = C.nNodes := by
  cases h
  rfl

theorem tannerNeighborhoodCircuit_nNodes
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) (v : Fin right) :
    (tannerNeighborhoodCircuit G C v).nNodes = message + C.nNodes := rfl

/-- The `parallelFixedOutput` node count is additive, so a uniform per-component lower bound `B`
gives the lower bound `right * B`. -/
theorem parallelFixedOutput_nNodes_ge {inputs checkLength B : ℕ} :
    ∀ {right : ℕ} (C : Fin right → SharedBinaryEncoderCircuit inputs checkLength),
      (∀ v, B ≤ (C v).nNodes) → right * B ≤ (parallelFixedOutput C).nNodes
  | 0, _, _ => by simp
  | right + 1, C, hC => by
      have ih := parallelFixedOutput_nNodes_ge (fun v => C v.castSucc) (fun v => hC v.castSucc)
      have hlast := hC (Fin.last right)
      show (right + 1) * B ≤
        (parallelFixedOutput (fun v => C v.castSucc)).nNodes + (C (Fin.last right)).nNodes
      have : (right + 1) * B = right * B + B := by ring
      omega

/-- The Tanner check circuit has at least `right * message` nodes: one copy of the whole message
per Tanner vertex. -/
theorem tannerCheckCircuit_nNodes_ge
    {message right degree checkLength : ℕ}
    (G : OrderedTannerGraph (Fin message) (Fin right) degree)
    (C : SharedBinaryEncoderCircuit degree checkLength) :
    right * message ≤ (tannerCheckCircuit G C).nNodes :=
  parallelFixedOutput_nNodes_ge (B := message) (tannerNeighborhoodCircuit G C)
    (fun v => by rw [tannerNeighborhoodCircuit_nNodes]; omega)

theorem expanderTannerCheckCircuit_nNodes_ge
    {D n M k : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M) (C : SharedBinaryEncoderCircuit D k) :
    n * M ≤ (expanderTannerCheckCircuit X hE C).nNodes :=
  tannerCheckCircuit_nNodes_ge (expanderOrderedTannerGraph X hE) C

/-- The padded Tanner check circuit over an arbitrary `OrderedTannerGraph` has at least one copy
of the whole padded message per Tanner vertex. -/
theorem paddedGraphTannerCheckCircuit_nNodes_ge
    {D n M M' k K : ℕ} (G : OrderedTannerGraph (Fin M') (Fin n) D)
    (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    n * M' ≤ (paddedGraphTannerCheckCircuit G hIn hOut C).nNodes := by
  have h := tannerCheckCircuit_nNodes_ge G C
  show n * M' ≤ (castOutputs (Nat.add_sub_of_le hOut)
      (parallel (compose (zeroExtendCircuit hIn) (tannerCheckCircuit G C))
        (constFalseVector M (K - k * n)))).nNodes
  rw [castOutputs_nNodes]
  show n * M' ≤ ((zeroExtendCircuit hIn).nNodes +
      (tannerCheckCircuit G C).nNodes) + (constFalseVector M (K - k * n)).nNodes
  omega

theorem paddedTannerCheckCircuit_nNodes_ge
    {D n M M' k K : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (C : SharedBinaryEncoderCircuit D k) :
    n * M' ≤ (paddedTannerCheckCircuit X hE hIn hOut C).nNodes := by
  have h := expanderTannerCheckCircuit_nNodes_ge X hE C
  show n * M' ≤ (castOutputs (Nat.add_sub_of_le hOut)
      (parallel (compose (zeroExtendCircuit hIn) (expanderTannerCheckCircuit X hE C))
        (constFalseVector M (K - k * n)))).nNodes
  rw [castOutputs_nNodes]
  show n * M' ≤ ((zeroExtendCircuit hIn).nNodes +
      (expanderTannerCheckCircuit X hE C).nNodes) + (constFalseVector M (K - k * n)).nNodes
  omega

/-- The padded Tanner layer of a `StrongPaddedLayer` has at least `n * M` nodes: one alias per
`(vertex, message position)` pair. -/
theorem StrongPaddedLayer_encoderCircuit_nNodes_ge
    {F : StrongPaddedLayerSupply} {M K : ℕ} (L : StrongPaddedLayer F M K) :
    L.n * Fintype.card L.graph.E ≤ (L.encoderCircuit).nNodes :=
  paddedGraphTannerCheckCircuit_nNodes_ge L.tannerGraph L.message_le L.check_le F.circuit

/-! ### 2. Up through the recursion

`nNodes` is additive under `compose`/`parallel` and invariant under `castOutputs`, so every
sub-circuit's node count is a lower bound for the whole. -/

theorem recursiveStep_nNodes_ge {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m)
    (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') :
    A.nNodes ≤ (recursiveStep A L C).nNodes := by
  show A.nNodes ≤ ((m' + A.nNodes) + _)
  omega

theorem recursiveCircuit_nNodes_ge {n₀ : ℕ} (I : RecursiveEncoderData n₀) (k : ℕ) :
    (I.reductionA k).circuit.nNodes ≤ (recursiveCircuit I (k + 1)).nNodes := by
  show (I.reductionA k).circuit.nNodes ≤
    (castOutputs (blockLength_succ n₀ k).symm
      (recursiveStep (I.reductionA k).circuit (recursiveCircuit I k)
        (I.reductionC k).circuit)).nNodes
  rw [castOutputs_nNodes]
  exact recursiveStep_nNodes_ge _ _ _

/-- The Spielman circuit has at least as many nodes as its top `A` layer.  The top recursion level
of `spielmanCircuit D a` is level `Nat.log2 a + 1`, whose `A` layer is `D.layerA (Nat.log2 a)`. -/
theorem spielmanCircuit_nNodes_ge (D : StrongRecursiveData) {a : ℕ} (ha : a ≠ 0) :
    (D.layerA (Nat.log2 a)).encoderCircuit.nNodes ≤ (spielmanCircuit D a).nNodes := by
  have hrec := recursiveCircuit_nNodes_ge D.encoderData (Nat.log2 a)
  have hunfold : (spielmanCircuit D a).nNodes =
      (zeroExtendCircuit (spielman_message_bounds D (Nat.pos_of_ne_zero ha)).1).nNodes +
        (recursiveCircuit D.encoderData (Nat.log2 a + 1)).nNodes := by
    simp only [spielmanCircuit, dite_eq_right ha]
    rw [castOutputs_nNodes]
    rfl
  have hA : (D.encoderData.reductionA (Nat.log2 a)).circuit =
      (D.layerA (Nat.log2 a)).encoderCircuit := rfl
  rw [hA] at hrec
  omega

theorem spielmanSystematicCircuit_nNodes_ge (D : StrongRecursiveData) {N : ℕ} (hN : N ≠ 0) :
    (D.layerA (Nat.log2 N)).encoderCircuit.nNodes ≤
      (spielmanSystematicCircuit D N).nNodes := by
  have h := spielmanCircuit_nNodes_ge D hN
  show _ ≤ (parallel (wireCircuit (fun i : Fin N => i)) (spielmanCircuit D N)).nNodes
  show _ ≤ N + (spielmanCircuit D N).nNodes
  omega

/-- The systematic Spielman circuit at scale `N ≠ 0` has at least `n · |E|` nodes, where `n` and
`E` are the vertex and edge sets of the expander used by the top `A` layer.  Both are
`Θ(messageLength D.n₀ (Nat.log2 N + 1)) = Θ(N)` for `bghsv2EccData`, so this is `Ω(N²)`. -/
theorem spielmanSystematicCircuit_nNodes_ge_mul (D : StrongRecursiveData) {N : ℕ} (hN : N ≠ 0) :
    (D.layerA (Nat.log2 N)).n * Fintype.card (D.layerA (Nat.log2 N)).graph.E ≤
      (spielmanSystematicCircuit D N).nNodes :=
  le_trans (StrongPaddedLayer_encoderCircuit_nNodes_ge _)
    (spielmanSystematicCircuit_nNodes_ge D hN)

/-- A padded layer's node count is quadratic in its message length: `2 M² ≤ strongFiberDegree *
nNodes`.  `expanderEdgeCard` says the expander has `Dg * n / 2` edges and `message_le` says the
message embeds in the edge set, so the vertex count `n` is `Ω(M)`, and the Tanner circuit spends
one node per `(vertex, message position)` pair. -/
theorem StrongPaddedLayer_encoderCircuit_nNodes_ge_sq
    {F : StrongPaddedLayerSupply} {M K : ℕ} (L : StrongPaddedLayer F M K) :
    2 * M * M ≤ strongFiberDegree * (L.encoderCircuit).nNodes := by
  have hnodes := StrongPaddedLayer_encoderCircuit_nNodes_ge L
  have hcard : Fintype.card L.graph.E = strongFiberDegree * L.n / 2 :=
    expanderEdgeCard L.graph
  have hM : M ≤ Fintype.card L.graph.E := L.message_le
  have hn : 2 * M ≤ strongFiberDegree * L.n := by omega
  calc 2 * M * M ≤ (strongFiberDegree * L.n) * M := Nat.mul_le_mul_right M hn
    _ ≤ (strongFiberDegree * L.n) * Fintype.card L.graph.E :=
        Nat.mul_le_mul_left _ hM
    _ = strongFiberDegree * (L.n * Fintype.card L.graph.E) := by ring
    _ ≤ strongFiberDegree * (L.encoderCircuit).nNodes := Nat.mul_le_mul_left _ hnodes

/-- The systematic Spielman circuit at scale `N ≠ 0` has `Ω(N²)` nodes:
`2 N² ≤ strongFiberDegree * nNodes`.  `spielmanSystematicCircuit_size_le` bounds only the gates,
and the alias nodes that `circuitLayeredProgram` carries outnumber them by a factor of `N`.  This
holds for every `StrongRecursiveData`, `bghsv2EccData` included. -/
theorem spielmanSystematicCircuit_nNodes_ge_sq (D : StrongRecursiveData) {N : ℕ} (hN : N ≠ 0) :
    2 * N * N ≤ strongFiberDegree * (spielmanSystematicCircuit D N).nNodes := by
  set k := Nat.log2 N with hk
  have hlayer := StrongPaddedLayer_encoderCircuit_nNodes_ge_sq (D.layerA k)
  have hup := spielmanSystematicCircuit_nNodes_ge D hN
  have hNlt : N < 2 ^ (k + 1) := by
    rw [hk, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by omega) N
  have hMge : N ≤ messageLength D.n₀ (k + 1) := by
    have hn₀ := D.n₀_pos
    have : 1 * 2 ^ (k + 1) ≤ D.n₀ * 2 ^ (k + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [messageLength]
    omega
  have hsq : 2 * N * N ≤ 2 * messageLength D.n₀ (k + 1) * messageLength D.n₀ (k + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hMge) hMge
  have hmono : strongFiberDegree * (D.layerA k).encoderCircuit.nNodes ≤
      strongFiberDegree * (spielmanSystematicCircuit D N).nNodes :=
    Nat.mul_le_mul_left _ hup
  omega

/-! ### 3. What that costs the request word

`circuitLayeredProgram` carries one gate per node in every one of its `circuitDepth + 1` layers,
and `layerPotential_le_length` charges the request at least `2` bits per gate.  So a quadratic
node count gives a quadratic request word for this full-node layering.  The `eccStar` request
uses `circuitLiveProgram` instead, which omits dead aliases (section 4), so this is not a lower
bound for it. -/

theorem circuitLayeredProgram_size_ge {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs) :
    circuitDepth C * C.nNodes ≤ (circuitLayeredProgram C).size := by
  rw [circuitLayeredProgram_size]
  omega

/-- A layered request is at least twice its program's size in bits. -/
theorem length_encodeRequest_ge (P : LayeredProgram) (x : List Bool) :
    2 * P.size ≤ (encodeRequest P x).length := by
  have h := layerPotential_le_length P x
  simp only [layerPotential] at h
  omega

/-! ### 4. The live node count

The alias nodes counted above are dead: no output wire depends on them.  `liveCount`
(defined in `PCP.BGHSV05.Machine.Transducer.LiveLayering`) counts only the nodes an output does
depend on, and it indexes `circuitLiveProgram`, the layering the `eccStar` request word uses.

The gap between the two is the blowup: `wireCircuit f` allocates `inputs` nodes but only
`outputs` of them are live (`liveCount_wireCircuit_le`), and `wireCircuit (G.neighborhood v)` is
allocated with `inputs = message` and `outputs = degree`.

The combinator lemmas that turn that observation into a bound (subadditivity of `liveCount` over
`parallel`/`compose`, additivity over `parallelFixedOutput`, and the resulting geometric sum over
the recursion levels) are in `PCP.BGHSV05.Machine.Transducer.LiveCount`. -/

/-- **The live node count of the Spielman systematic encoder is linear**: there is a constant `c`
with `liveCount (spielmanSystematicCircuit D N) ≤ c * (N + 1)` for every `N`.

This bound makes the request word of `PCP.BGHSV05.eccStarRequest` quasi-linear:
`circuitLiveProgram` has `circuitDepth C * liveCount C + outputs` gates, and `circuitDepth` is
`O(log N)` (`spielmanSystematicCircuit_depth_le`).  By contrast, the node count is `Ω(N²)`
(`spielmanSystematicCircuit_nNodes_ge_sq`); the difference is the dead aliases.

The explicit constant comes from `liveCount_spielmanSystematicCircuit_le`; it is the live-node
analogue of the `6 * D.supply.circuit.size * D.n₀ + 1` of `spielmanSystematicCircuit_size_le`. -/
theorem exists_spielmanSystematicCircuit_liveCount_le (D : StrongRecursiveData) :
    ∃ c : ℕ, ∀ N : ℕ, liveCount (spielmanSystematicCircuit D N) ≤ c * (N + 1) := by
  classical
  set c : ℕ := liveCount (spielmanSystematicCircuit D 0) + liveCount D.base +
    6 * (liveLayerConst D.supply * D.n₀) + 33 * D.n₀ with hc
  refine ⟨c, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.zero_add, Nat.mul_one]
    omega
  · have h := liveCount_spielmanSystematicCircuit_le D hN.ne'
    have hkey : liveCount D.base + 6 * (liveLayerConst D.supply * (D.n₀ * N)) +
        33 * (D.n₀ * N) =
          liveCount D.base + (6 * (liveLayerConst D.supply * D.n₀) + 33 * D.n₀) * N := by
      ring
    have hb : liveCount D.base ≤ c := by omega
    have hcoef : 6 * (liveLayerConst D.supply * D.n₀) + 33 * D.n₀ ≤ c := by omega
    calc liveCount (spielmanSystematicCircuit D N)
        ≤ liveCount D.base + (6 * (liveLayerConst D.supply * D.n₀) + 33 * D.n₀) * N := by
          rw [← hkey]; exact h
      _ ≤ c + c * N := Nat.add_le_add hb (Nat.mul_le_mul_right N hcoef)
      _ = c * (N + 1) := by ring

end

end
end PCP.BGHSV05
