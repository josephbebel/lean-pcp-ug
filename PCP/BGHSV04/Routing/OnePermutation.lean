import PCP.BGHSV04.Routing.ForwardCarrier
import PCP.BGHSV04.Routing.Benes.VertexSeparation

namespace PCP.BGHSV04
section



noncomputable section

/-!
# Routing one permutation on the wrapped de Bruijn graph

For a permutation `p` of `{0,1}^n`, this file builds for every word `x` a walk of length `5n` in
the wrapped de Bruijn graph on `n`-bit words with `5n` layers, from `(0, x)` to `(0, p x)`, such
that the walks of different words never share an edge (`exists_onePermutationWrappedEdge`, and
`exists_onePermutationWrappedEdge_one` for `n = 1`). The walk of `x` (`onePermutationWrappedEdge`)
runs through four blocks of `n`, `2n`, `n` and `n` layers:

* the first half of a Beneš route for `bitReverseWord ∘ p`;
* the canonical bit-reversal route `foldBitReverseRouteBranch` of the word reached;
* the second half of the Beneš route, started from the bit-reversed word;
* `n` steps along the `0`-branch, which keep the word `p x`.

A Beneš route has `2n - 1` switches, while the two-stage butterfly walk `benesTwoStageWalk` takes
`2n`. `onePermutationTwoStageRoute` inserts one extra switch at the repeated middle coordinate,
set to the identity branch; this keeps the endpoint of the route and the vertex-disjointness of
the route table.
-/

/-- A `(2n - 1)`-switch Beneš route stretched to `2n` switches by inserting an identity switch
(branch `false`) at position `n`, the repeated middle coordinate of the two-stage butterfly. -/
def onePermutationTwoStageRoute {n : ℕ}
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (s : Fin (2 * n)) : Bool :=
  if hs : s.1 < n then
    route x ⟨s.1, by omega⟩
  else if hs' : s.1 = n then
    false
  else
    route x ⟨s.1 - 1, by omega⟩

/-- Bit reversal of `n`-bit words as an equivalence (it is an involution). -/
def bitReverseWordEquiv {n : ℕ} :
    (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := bitReverseWord
  invFun := bitReverseWord
  left_inv := bitReverseWord_involutive
  right_inv := bitReverseWord_involutive

/-- The word reached after the first `s` switches of the two-stage butterfly walk from `x` along
the stretched route `onePermutationTwoStageRoute route x`. -/
def onePermutationTwoStagePrefix {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (s : Fin (2 * n)) : Fin n → Bool :=
  benesTwoStageWalk hN s.1 (by omega)
    (fun i => onePermutationTwoStageRoute route x ⟨i.1, by omega⟩) x

/-- The word reached after the first `s` switches of the two-stage butterfly walk from `x` along
a `2n`-switch route `route x`. -/
def twoStageRoutePrefix {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n) → Bool))
    (x : Fin n → Bool) (s : Fin (2 * n)) : Fin n → Bool :=
  benesTwoStageWalk hN s.1 (by omega)
    (fun i => route x ⟨i.1, by omega⟩) x

/-- Edge `k` (`k < n`) of the first block of the walk of `x`: the `k`-th step of the first half
of the stretched route, in layer `k` of the wrapped de Bruijn graph. -/
noncomputable def onePermutationFirstForwardEdge {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (k : Fin n) : WrappedDeBruijnEdge n (5 * n) :=
  channelFirstForwardEdge hN
    (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
    (x, ⟨0, by omega⟩) k

/-- Edge `s` (`s < 2n`) of the middle block of the walk of `x`: the `s`-th step of the canonical
bit-reversal route from the word reached after `n` switches, in layer `n + s`. -/
noncomputable def onePermutationCanonicalMiddleForwardEdge {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (s : Fin (2 * n)) : WrappedDeBruijnEdge n (5 * n) :=
  channelCanonicalMiddleForwardEdge hN
    (onePermutationTwoStagePrefix hN route x ⟨n, by omega⟩) s

/-- Edge `k` (`k < n`) of the third block of the walk of `x`: the `k`-th step of the second half
of the stretched route, applied to the bit-reversed middle word, in layer `3n + k`. -/
noncomputable def onePermutationCanonicalFinalForwardEdge {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (k : Fin n) : WrappedDeBruijnEdge n (5 * n) :=
  channelCanonicalFinalForwardEdge hN
    (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
    (x, ⟨0, by omega⟩) k

/-- Edge `k` (`k < n`) of the last block of the walk of `x`: the `0`-branch edge at the word
`p x` in layer `4n + k`. -/
noncomputable def onePermutationTailForwardEdge {n : ℕ} (_hN : 0 < n)
    (p : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) (k : Fin n) : WrappedDeBruijnEdge n (5 * n) :=
  ((⟨4 * n + k.1, by omega⟩, boolWordToZMod2 (p x)), false)

lemma onePermutationTailForwardEdge_target {n : ℕ} (hN : 0 < n)
    (p : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) (k : Fin n) (hk : k.1 + 1 < n) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationTailForwardEdge hN p x k) =
      (onePermutationTailForwardEdge hN p x ⟨k.1 + 1, by omega⟩).1 := by
  apply Prod.ext
  · apply Fin.ext
    simp only [onePermutationTailForwardEdge, wrappedDeBruijnEdgeTarget,
      wrappedDeBruijnNeighbor, wrappedDeBruijnLayerSuccessor, Fin.val_mk]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp [onePermutationTailForwardEdge, wrappedDeBruijnEdgeTarget,
      wrappedDeBruijnNeighbor, wrappedDeBruijnNeighborZero]

lemma onePermutationTailForwardEdge_final_target {n : ℕ} (hN : 0 < n)
    (p : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationTailForwardEdge hN p x ⟨n - 1, by omega⟩) =
      (⟨0, by omega⟩, boolWordToZMod2 (p x)) := by
  apply Prod.ext
  · apply Fin.ext
    simp only [onePermutationTailForwardEdge, wrappedDeBruijnEdgeTarget,
      wrappedDeBruijnNeighbor, wrappedDeBruijnLayerSuccessor, Fin.val_mk]
    rw [show 4 * n + (n - 1) + 1 = 5 * n by omega, Nat.mod_self]
  · simp [onePermutationTailForwardEdge, wrappedDeBruijnEdgeTarget,
      wrappedDeBruijnNeighbor, wrappedDeBruijnNeighborZero]

lemma onePermutationFirstForwardEdge_target {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (k : Fin n) (hk : k.1 + 1 < n) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationFirstForwardEdge hN route x k) =
      (onePermutationFirstForwardEdge hN route x ⟨k.1 + 1, by omega⟩).1 := by
  simpa [onePermutationFirstForwardEdge] using
    (channelFirstForwardEdge_target hN
      (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
      (x, ⟨0, by omega⟩) k hk)

lemma onePermutationFirstForwardEdge_final_target {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationFirstForwardEdge hN route x ⟨n - 1, by omega⟩) =
      (onePermutationCanonicalMiddleForwardEdge hN route x
        ⟨0, by omega⟩).1 := by
  let selectedRoute :
      ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool) :=
    fun z => onePermutationTwoStageRoute route z.1
  have hfamily : ¬ selectedRoute (x, ⟨0, by omega⟩) ⟨n, by omega⟩ := by
    simp [selectedRoute, onePermutationTwoStageRoute]
  calc
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationFirstForwardEdge hN route x ⟨n - 1, by omega⟩) =
        (channelBenesMiddleForwardEdge hN selectedRoute
          (x, ⟨0, by omega⟩) ⟨0, by omega⟩).1 := by
      simpa [onePermutationFirstForwardEdge, selectedRoute] using
        (channelFirstForwardEdge_final_target_eq_middle_source hN selectedRoute
          (x, ⟨0, by omega⟩))
    _ = (onePermutationCanonicalMiddleForwardEdge hN route x
        ⟨0, by omega⟩).1 := by
      rw [channelBenesMiddleForwardEdge_family_false hN selectedRoute
        (x, ⟨0, by omega⟩) ⟨0, by omega⟩ hfamily]
      rfl

lemma onePermutationCanonicalMiddleForwardEdge_target {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (s : Fin (2 * n)) (hs : s.1 + 1 < 2 * n) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationCanonicalMiddleForwardEdge hN route x s) =
      (onePermutationCanonicalMiddleForwardEdge hN route x
        ⟨s.1 + 1, by omega⟩).1 := by
  rw [onePermutationCanonicalMiddleForwardEdge,
    channelCanonicalMiddleForwardEdge_eq_alignedWrappedEdge hN
      (onePermutationTwoStagePrefix hN route x ⟨n, by omega⟩) s,
    onePermutationCanonicalMiddleForwardEdge,
    channelCanonicalMiddleForwardEdge_eq_alignedWrappedEdge hN
      (onePermutationTwoStagePrefix hN route x ⟨n, by omega⟩)
      ⟨s.1 + 1, by omega⟩]
  simp [wrappedDeBruijnEdgeTarget, wrappedDeBruijnWalk, finBranchToNat, s.isLt]

lemma onePermutationCanonicalMiddleForwardEdge_final_target {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationCanonicalMiddleForwardEdge hN route x
          ⟨2 * n - 1, by omega⟩) =
      (onePermutationCanonicalFinalForwardEdge hN route x
        ⟨0, by omega⟩).1 := by
  let selectedRoute :
      ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool) :=
    fun z => onePermutationTwoStageRoute route z.1
  have hfamily : ¬ selectedRoute (x, ⟨0, by omega⟩) ⟨n, by omega⟩ := by
    simp [selectedRoute, onePermutationTwoStageRoute]
  calc
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationCanonicalMiddleForwardEdge hN route x
          ⟨2 * n - 1, by omega⟩) =
        wrappedDeBruijnEdgeTarget hN (by omega)
          (channelBenesMiddleForwardEdge hN selectedRoute
            (x, ⟨0, by omega⟩) ⟨2 * n - 1, by omega⟩) := by
      rw [channelBenesMiddleForwardEdge_family_false hN selectedRoute
        (x, ⟨0, by omega⟩) ⟨2 * n - 1, by omega⟩ hfamily]
      rfl
    _ = (channelBenesFinalForwardEdge hN selectedRoute
        (x, ⟨0, by omega⟩) ⟨0, by omega⟩).1 :=
      channelBenesMiddleForwardEdge_final_target_eq_final_source hN selectedRoute
        (x, ⟨0, by omega⟩)
    _ = (onePermutationCanonicalFinalForwardEdge hN route x
        ⟨0, by omega⟩).1 := by
      simp [channelBenesFinalForwardEdge, hfamily,
        onePermutationCanonicalFinalForwardEdge, selectedRoute]

lemma onePermutationCanonicalFinalForwardEdge_target {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (k : Fin n) (hk : k.1 + 1 < n) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationCanonicalFinalForwardEdge hN route x k) =
      (onePermutationCanonicalFinalForwardEdge hN route x
        ⟨k.1 + 1, by omega⟩).1 := by
  rw [onePermutationCanonicalFinalForwardEdge,
    channelCanonicalFinalForwardEdge_eq_alignedWrappedEdge hN
      (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
      (x, ⟨0, by omega⟩) k,
    onePermutationCanonicalFinalForwardEdge,
    channelCanonicalFinalForwardEdge_eq_alignedWrappedEdge hN
      (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
      (x, ⟨0, by omega⟩) ⟨k.1 + 1, by omega⟩]
  simp [wrappedDeBruijnEdgeTarget, wrappedDeBruijnWalk, finBranchToNat, k.isLt]

lemma onePermutationCanonicalFinalForwardEdge_final_target_eq_fourForwardEndpoint
    {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationCanonicalFinalForwardEdge hN route x
          ⟨n - 1, by omega⟩) =
      (⟨4 * n, by omega⟩,
        boolWordToZMod2
          (channelFourForwardEndpoint hN
            (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
            (x, ⟨0, by omega⟩))) := by
  let selectedRoute :
      ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool) :=
    fun z => onePermutationTwoStageRoute route z.1
  let z : (Fin n → Bool) × Fin 2 := (x, ⟨0, by omega⟩)
  let midpoint : Fin n → Bool :=
    benesTwoStagePrefix hN selectedRoute z ⟨n, by omega⟩
  let secondBranch : Fin n → Bool :=
    fun i => selectedRoute z ⟨n + i.1, by omega⟩
  let allBranch : ℕ → Bool := finBranchToNat secondBranch
  let start : Fin (5 * n) × (Fin n → ZMod 2) :=
    (⟨3 * n, by omega⟩,
      boolWordToZMod2 (bitReverseWord midpoint))
  let last : Fin n := ⟨n - 1, by omega⟩
  have hbranch : allBranch last.1 = selectedRoute z ⟨n + last.1, by omega⟩ := by
    exact finBranchToNat_at_lt secondBranch last.isLt
  have hfamily : ¬ selectedRoute z ⟨n, by omega⟩ := by
    simp [selectedRoute, z, onePermutationTwoStageRoute]
  have hcurrent := channelCanonicalFinalForwardEdge_eq_alignedWrappedEdge hN
    selectedRoute z last
  have hwalkNext :
      wrappedDeBruijnEdgeTarget hN (by omega)
          (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            start allBranch last.1,
            selectedRoute z ⟨n + last.1, by omega⟩) =
        wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          start (fun s => allBranch s) (n) := by
    rw [← hbranch]
    change wrappedDeBruijnNeighbor hN (by omega)
      (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
        start allBranch (n - 1)).1 (allBranch (n - 1))
      (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
        start allBranch (n - 1)).2 =
      wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
        start (fun s => allBranch s) n
    have hrec :
        wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            start allBranch ((n - 1) + 1) =
          wrappedDeBruijnNeighbor hN (by omega)
            (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
              start allBranch (n - 1)).1 (allBranch (n - 1))
            (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
              start allBranch (n - 1)).2 := by
      rfl
    have hn1 : 1 ≤ n := by omega
    change _ = wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
      start allBranch n
    simpa only [Nat.sub_add_cancel hn1] using hrec.symm
  have hwrap :=
    forwardButterflyWalk_eq_wrappedWalk_from_aligned_start_up_to_twoN
      (N := n) (l := 5 * n) hN (by omega) ⟨3 * n, by omega⟩ (by simp)
      (by nlinarith)
      (boolWordToZMod2 (bitReverseWord midpoint))
      (finBranchToNat secondBranch) (s := n) (by omega)
  have hbool := boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
    hN n (by omega) secondBranch (bitReverseWord midpoint)
  have hendpoint :
      channelFourForwardEndpoint hN selectedRoute z =
        forwardButterflyWordWalkFull hN n (by omega) secondBranch
          (bitReverseWord midpoint) := by
    simp [channelFourForwardEndpoint, selectedRoute, z, midpoint, secondBranch,
      hfamily]
  have hstate :
      wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          start allBranch n =
        (⟨4 * n, by omega⟩,
          boolWordToZMod2 (channelFourForwardEndpoint hN selectedRoute z)) := by
    apply Prod.ext
    · apply Fin.ext
      rw [wrappedDeBruijnWalk_layer]
      change (3 * n + n) % (5 * n) = 4 * n
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · change
        (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
          start (finBranchToNat secondBranch) n).2 = _
      rw [hwrap, ← hbool, hendpoint]
  calc
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationCanonicalFinalForwardEdge hN route x last) =
        wrappedDeBruijnEdgeTarget hN (by omega)
          (wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
            start allBranch last.1,
            selectedRoute z ⟨n + last.1, by omega⟩) := by
      rw [onePermutationCanonicalFinalForwardEdge, hcurrent]
    _ = wrappedDeBruijnWalk (N := n) (l := 5 * n) hN (by omega)
        start allBranch n := hwalkNext
    _ = (⟨4 * n, by omega⟩,
        boolWordToZMod2 (channelFourForwardEndpoint hN selectedRoute z)) := hstate
    _ = (⟨4 * n, by omega⟩,
        boolWordToZMod2
          (channelFourForwardEndpoint hN
            (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
            (x, ⟨0, by omega⟩))) := by
      rfl

lemma onePermutationCanonicalFinalForwardEdge_final_target {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (p : (Fin n → Bool) ≃ (Fin n → Bool))
    (hroute : ∀ y, benesTwoStageWalk hN (2 * n) (by omega)
      (onePermutationTwoStageRoute route y) y = bitReverseWord (p y))
    (x : Fin n → Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationCanonicalFinalForwardEdge hN route x
          ⟨n - 1, by omega⟩) =
      (⟨4 * n, by omega⟩, boolWordToZMod2 (p x)) := by
  rw [onePermutationCanonicalFinalForwardEdge_final_target_eq_fourForwardEndpoint
    hN route x]
  rw [channelFourForwardEndpoint_eq_bitReverse_benesTwoStageWalk]
  have hx := hroute x
  have hdouble := congrArg
    (fun w => boolWordToZMod2 (bitReverseWord w)) hx
  simpa [bitReverseWord_involutive] using hdouble

/-- Edge `s` (`s < 5n`) of the walk of `x` in the wrapped de Bruijn graph: layers `[0, n)` follow
the first half of the stretched route, `[n, 3n)` the canonical bit-reversal route, `[3n, 4n)` the
second half of the route, and `[4n, 5n)` the `0`-branch at `p x`. -/
noncomputable def onePermutationWrappedEdge {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (p : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) (s : Fin (5 * n)) : WrappedDeBruijnEdge n (5 * n) :=
  if hs : s.1 < n then
    onePermutationFirstForwardEdge hN route x ⟨s.1, by omega⟩
  else if hs' : s.1 < 3 * n then
    onePermutationCanonicalMiddleForwardEdge hN route x
      ⟨s.1 - n, by omega⟩
  else if hs'' : s.1 < 4 * n then
    onePermutationCanonicalFinalForwardEdge hN route x
      ⟨s.1 - 3 * n, by omega⟩
  else
    onePermutationTailForwardEdge hN p x ⟨s.1 - 4 * n, by omega⟩

lemma onePermutationWrappedEdge_target {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (p : (Fin n → Bool) ≃ (Fin n → Bool))
    (hroute : ∀ y, benesTwoStageWalk hN (2 * n) (by omega)
      (onePermutationTwoStageRoute route y) y = bitReverseWord (p y))
    (x : Fin n → Bool) (s : Fin (5 * n)) (hs : s.1 + 1 < 5 * n) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationWrappedEdge hN route p x s) =
      (onePermutationWrappedEdge hN route p x
        ⟨s.1 + 1, by omega⟩).1 := by
  by_cases hfirst : s.1 < n
  · by_cases hfirst_next : s.1 + 1 < n
    · simpa [onePermutationWrappedEdge, hfirst, hfirst_next] using
        (onePermutationFirstForwardEdge_target hN route x
          ⟨s.1, by omega⟩ (by omega))
    · have hlast : s.1 = n - 1 := by omega
      have hs_eq : s = (⟨n - 1, by omega⟩ : Fin (5 * n)) := by
        apply Fin.ext
        exact hlast
      have hcur : n - 1 < n := by omega
      have hnext : ¬ (n - 1) + 1 < n := by omega
      have hnext_middle : (n - 1) + 1 < 3 * n := by omega
      have hnext_first : ¬ (n - 1) + 1 < n := by omega
      simpa [onePermutationWrappedEdge, hcur, hnext, hnext_first,
        hnext_middle, hlast] using
        (onePermutationFirstForwardEdge_final_target hN route x)
  · by_cases hmiddle : s.1 < 3 * n
    · by_cases hmiddle_next : s.1 + 1 < 3 * n
      · simpa [onePermutationWrappedEdge, hfirst, hmiddle, hmiddle_next] using
          (by
            have hindex : s.1 + 1 - n = s.1 - n + 1 := by omega
            have hnext_first : ¬ s.1 + 1 < n := by omega
            simpa [hindex, hnext_first] using
            (onePermutationCanonicalMiddleForwardEdge_target hN route x
              ⟨s.1 - n, by omega⟩ (by
                have hsub : s.1 - n + n = s.1 := Nat.sub_add_cancel (by omega)
                change s.1 - n + 1 < 2 * n
                omega)))
      · have hlast : s.1 = 3 * n - 1 := by omega
        have hs_eq : s = (⟨3 * n - 1, by omega⟩ : Fin (5 * n)) := by
          apply Fin.ext
          exact hlast
        have hcur : ¬ (3 * n - 1) < n := by omega
        have hcur_middle : 3 * n - 1 < 3 * n := by omega
        have hnext : ¬ (3 * n - 1) + 1 < 3 * n := by omega
        have hnext_final : (3 * n - 1) + 1 < 4 * n := by omega
        have hnext_first : ¬ (3 * n - 1) + 1 < n := by omega
        simpa [onePermutationWrappedEdge, hcur, hcur_middle, hnext,
          hnext_first, hnext_final, hlast,
          show 3 * n - 1 - n = 2 * n - 1 by omega] using
          (onePermutationCanonicalMiddleForwardEdge_final_target hN route x)
    · by_cases hfinal : s.1 < 4 * n
      · by_cases hfinal_next : s.1 + 1 < 4 * n
        · simpa [onePermutationWrappedEdge, hfirst, hmiddle, hfinal,
            hfinal_next] using
            (by
              have hindex : s.1 + 1 - 3 * n = s.1 - 3 * n + 1 := by omega
              have hnext_first : ¬ s.1 + 1 < n := by omega
              have hnext_middle : ¬ s.1 + 1 < 3 * n := by omega
              simpa [hindex, hnext_first, hnext_middle] using
            (onePermutationCanonicalFinalForwardEdge_target hN route x
              ⟨s.1 - 3 * n, by omega⟩ (by
                have hsub : s.1 - 3 * n + 3 * n = s.1 :=
                  Nat.sub_add_cancel (by omega)
                change s.1 - 3 * n + 1 < n
                omega)))
        · have hlast : s.1 = 4 * n - 1 := by omega
          have hs_eq : s = (⟨4 * n - 1, by omega⟩ : Fin (5 * n)) := by
            apply Fin.ext
            exact hlast
          have hcur : ¬ (4 * n - 1) < n := by omega
          have hcur_middle : ¬ (4 * n - 1) < 3 * n := by omega
          have hcur_final : 4 * n - 1 < 4 * n := by omega
          have hnext : ¬ (4 * n - 1) + 1 < 4 * n := by omega
          have hnext_tail : ¬ (4 * n - 1) + 1 < 3 * n := by omega
          have hnext_middle : ¬ (4 * n - 1) + 1 < n := by omega
          simpa [onePermutationWrappedEdge, hcur, hcur_middle, hcur_final,
            hnext, hnext_middle, hnext_tail, hlast,
            onePermutationTailForwardEdge,
            show 4 * n - 1 - 3 * n = n - 1 by omega] using
            (onePermutationCanonicalFinalForwardEdge_final_target hN route p
              hroute x)
      · have htail : 4 * n ≤ s.1 := by omega
        have htail_next : ¬ s.1 + 1 < 4 * n := by omega
        have htail_next_middle : ¬ s.1 + 1 < 3 * n := by omega
        have htail_next_first : ¬ s.1 + 1 < n := by omega
        let k : Fin n := ⟨s.1 - 4 * n, by omega⟩
        have hk : k.1 + 1 < n := by
          dsimp [k]
          omega
        have hindex : s.1 + 1 - 4 * n = k.1 + 1 := by
          dsimp [k]
          omega
        simpa [onePermutationWrappedEdge, hfirst, hmiddle, hfinal,
          htail_next, htail_next_middle, htail_next_first,
          onePermutationTailForwardEdge, hindex, k] using
          (onePermutationTailForwardEdge_target hN p x k hk)

lemma onePermutationWrappedEdge_endpoint {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (p : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationWrappedEdge hN route p x
          ⟨5 * n - 1, by omega⟩) =
      (⟨0, by omega⟩, boolWordToZMod2 (p x)) := by
  have hfirst : ¬ (5 * n - 1) < n := by omega
  have hmiddle : ¬ (5 * n - 1) < 3 * n := by omega
  have hfinal : ¬ (5 * n - 1) < 4 * n := by omega
  simpa [onePermutationWrappedEdge, hfirst, hmiddle, hfinal,
    show 5 * n - 1 - 4 * n = n - 1 by omega] using
    (onePermutationTailForwardEdge_final_target hN p x)

lemma onePermutationWrappedEdge_source_layer {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (p : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) (s : Fin (5 * n)) :
    (onePermutationWrappedEdge hN route p x s).1.1 = s := by
  by_cases hs : s.1 < n
  · simp [onePermutationWrappedEdge, onePermutationFirstForwardEdge,
      channelFirstForwardEdge, hs]
  · by_cases hs' : s.1 < 3 * n
    · apply Fin.ext
      simp [onePermutationWrappedEdge, onePermutationCanonicalMiddleForwardEdge,
        channelCanonicalMiddleForwardEdge, hs, hs']
      omega
    · by_cases hs'' : s.1 < 4 * n
      · apply Fin.ext
        simp [onePermutationWrappedEdge, onePermutationCanonicalFinalForwardEdge,
          channelCanonicalFinalForwardEdge, hs, hs', hs'']
        omega
      · apply Fin.ext
        simp [onePermutationWrappedEdge, onePermutationTailForwardEdge,
          hs, hs', hs'']
        omega

lemma onePermutationTwoStagePrefix_one_endpoint
    (route : (Fin 1 → Bool) → (Fin (2 * 1 - 1) → Bool))
    (p : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (hroute : ∀ x, benesTwoStageWalk (by omega) (2 * 1) (by omega)
      (onePermutationTwoStageRoute route x) x =
        bitReverseWord (p x))
    (x : Fin 1 → Bool) :
    onePermutationTwoStagePrefix (by omega) route x ⟨1, by omega⟩ =
      bitReverseWord (p x) := by
  have hx := hroute x
  simpa [onePermutationTwoStagePrefix, onePermutationTwoStageRoute,
    benesTwoStageWalk, benesTwoStageStep, benesStageStep] using hx

/-- The case `n = 1` of `onePermutationWrappedEdge_injective`: the walks of distinct words, and the
distinct steps of one walk, use distinct edges. -/
theorem onePermutationWrappedEdge_injective_one
    (route : (Fin 1 → Bool) → (Fin (2 * 1 - 1) → Bool))
    (p : (Fin 1 → Bool) ≃ (Fin 1 → Bool))
    (hroute : ∀ x, benesTwoStageWalk (by omega) (2 * 1) (by omega)
      (onePermutationTwoStageRoute route x) x =
        bitReverseWord (p x)) :
    Function.Injective (fun z : (Fin 1 → Bool) × Fin (5 * 1) =>
      onePermutationWrappedEdge (by omega) route p z.1 z.2) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hsource := congrArg
    (fun e : WrappedDeBruijnEdge 1 (5 * 1) => e.1.1) h
  have hs_layer := onePermutationWrappedEdge_source_layer (by omega) route p x s
  have ht_layer := onePermutationWrappedEdge_source_layer (by omega) route p y t
  have hstage : s = t := by
    apply Fin.ext
    exact congrArg Fin.val (hs_layer.symm.trans (hsource.trans ht_layer))
  subst t
  have hmid (u : Fin 1 → Bool) :
      onePermutationTwoStagePrefix (by omega) route u ⟨1, by omega⟩ =
        bitReverseWord (p u) := by
    exact onePermutationTwoStagePrefix_one_endpoint route p hroute u
  fin_cases s
  · have hword : x = y := by
      apply boolWordToZMod2_injective
      simpa [onePermutationWrappedEdge, onePermutationFirstForwardEdge,
        channelFirstForwardEdge, benesTwoStagePrefix, benesTwoStageWalk] using
        congrArg (fun e : WrappedDeBruijnEdge 1 (5 * 1) => e.1.2) h
    cases hword
    rfl
  · have hfold :
        foldBitReverseRoutePrefix (by omega)
            (onePermutationTwoStagePrefix (by omega) route x ⟨1, by omega⟩)
            ⟨0, by omega⟩ =
          foldBitReverseRoutePrefix (by omega)
            (onePermutationTwoStagePrefix (by omega) route y ⟨1, by omega⟩)
            ⟨0, by omega⟩ := by
      apply boolWordToZMod2_injective
      simpa [onePermutationWrappedEdge, onePermutationCanonicalMiddleForwardEdge,
        channelCanonicalMiddleForwardEdge] using
        congrArg (fun e : WrappedDeBruijnEdge 1 (5 * 1) => e.1.2) h
    have hmidxy := foldBitReverseRoutePrefix_injective (by omega) ⟨0, by omega⟩ hfold
    have hpxy : p x = p y := by
      apply (bitReverseWordEquiv).injective
      change bitReverseWord (p x) = bitReverseWord (p y)
      exact (hmid x).symm.trans (hmidxy.trans (hmid y))
    have hxy : x = y := p.injective hpxy
    cases hxy
    rfl
  · have hfold :
        foldBitReverseRoutePrefix (by omega)
            (onePermutationTwoStagePrefix (by omega) route x ⟨1, by omega⟩)
            ⟨1, by omega⟩ =
          foldBitReverseRoutePrefix (by omega)
            (onePermutationTwoStagePrefix (by omega) route y ⟨1, by omega⟩)
            ⟨1, by omega⟩ := by
      apply boolWordToZMod2_injective
      simpa [onePermutationWrappedEdge, onePermutationCanonicalMiddleForwardEdge,
        channelCanonicalMiddleForwardEdge] using
        congrArg (fun e : WrappedDeBruijnEdge 1 (5 * 1) => e.1.2) h
    have hmidxy := foldBitReverseRoutePrefix_injective (by omega) ⟨1, by omega⟩ hfold
    have hpxy : p x = p y := by
      apply (bitReverseWordEquiv).injective
      change bitReverseWord (p x) = bitReverseWord (p y)
      exact (hmid x).symm.trans (hmidxy.trans (hmid y))
    have hxy : x = y := p.injective hpxy
    cases hxy
    rfl
  · have hstate :
        (channelCanonicalFinalEdge (by omega)
          (fun z : (Fin 1 → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
          (x, ⟨0, by omega⟩) ⟨0, by omega⟩).1.2 =
          (channelCanonicalFinalEdge (by omega)
            (fun z : (Fin 1 → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
            (y, ⟨0, by omega⟩) ⟨0, by omega⟩).1.2 := by
      apply boolWordToZMod2_injective
      simpa [onePermutationWrappedEdge, onePermutationCanonicalFinalForwardEdge,
        channelCanonicalFinalForwardEdge] using
        congrArg (fun e : WrappedDeBruijnEdge 1 (5 * 1) => e.1.2) h
    have hprefix :
        bitReverseWord
            (onePermutationTwoStagePrefix (by omega) route x ⟨1, by omega⟩) =
          bitReverseWord
            (onePermutationTwoStagePrefix (by omega) route y ⟨1, by omega⟩) := by
      calc
        bitReverseWord
            (onePermutationTwoStagePrefix (by omega) route x ⟨1, by omega⟩) =
            (channelCanonicalFinalEdge (by omega)
              (fun z : (Fin 1 → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
              (x, ⟨0, by omega⟩) ⟨0, by omega⟩).1.2 := by
          simpa [channelCanonicalFinalEdge, onePermutationTwoStagePrefix,
            benesTwoStagePrefix] using
            (channelCanonicalFinalPrefix_eq_bitReverse_benesTwoStagePrefix
              (by omega)
              (fun z : (Fin 1 → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
              (x, ⟨0, by omega⟩) ⟨0, by omega⟩).symm
        _ = (channelCanonicalFinalEdge (by omega)
              (fun z : (Fin 1 → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
              (y, ⟨0, by omega⟩) ⟨0, by omega⟩).1.2 := hstate
        _ = bitReverseWord
            (onePermutationTwoStagePrefix (by omega) route y ⟨1, by omega⟩) := by
          simpa [channelCanonicalFinalEdge, onePermutationTwoStagePrefix,
            benesTwoStagePrefix] using
            (channelCanonicalFinalPrefix_eq_bitReverse_benesTwoStagePrefix
              (by omega)
              (fun z : (Fin 1 → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
              (y, ⟨0, by omega⟩) ⟨0, by omega⟩)
    have hmidxy :
        onePermutationTwoStagePrefix (by omega) route x ⟨1, by omega⟩ =
          onePermutationTwoStagePrefix (by omega) route y ⟨1, by omega⟩ := by
      exact (bitReverseWordEquiv).injective hprefix
    have hpxy : p x = p y := by
      have hpxy' : bitReverseWord (p x) =
          bitReverseWord (p y) := by
        exact (hmid x).symm.trans (hmidxy.trans (hmid y))
      exact (bitReverseWordEquiv).injective hpxy'
    have hxy : x = y := p.injective hpxy
    cases hxy
    rfl
  · have hword : p x = p y := by
      apply boolWordToZMod2_injective
      simpa [onePermutationWrappedEdge, onePermutationTailForwardEdge] using
        congrArg (fun e : WrappedDeBruijnEdge 1 (5 * 1) => e.1.2) h
    have hxy : x = y := p.injective hword
    cases hxy
    rfl

lemma onePermutationTwoStageRoute_first {n : ℕ}
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (s : Fin n) :
    onePermutationTwoStageRoute route x ⟨s.1, by omega⟩ = route x ⟨s.1, by omega⟩ := by
  simp [onePermutationTwoStageRoute, s.isLt]

lemma onePermutationTwoStageRoute_middle {n : ℕ}
    (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) :
    onePermutationTwoStageRoute route x ⟨n, by omega⟩ = false := by
  simp [onePermutationTwoStageRoute]

lemma onePermutationTwoStageRoute_second {n : ℕ}
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (k : Fin (n - 1)) :
    onePermutationTwoStageRoute route x ⟨n + 1 + k.1, by omega⟩ =
      route x ⟨n + k.1, by omega⟩ := by
  have hk : n + 1 + k.1 < 2 * n := by omega
  have hfirst : ¬ n + 1 + k.1 < n := by omega
  have hmiddle : ¬ n + 1 + k.1 = n := by omega
  simp [onePermutationTwoStageRoute, hfirst, hmiddle]

lemma benesTwoStageWalk_onePermutationRoute_prefix_first {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    benesTwoStageWalk hN k (by omega)
        (fun i => onePermutationTwoStageRoute route x ⟨i.1, by omega⟩) x =
      benesStageWalk hN k (by omega)
        (fun i => route x ⟨i.1, by omega⟩) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hklt : k < n := by omega
      simp only [benesTwoStageWalk, benesStageWalk]
      have hstate :
          benesTwoStageWalk hN k (by omega)
              (fun i => onePermutationTwoStageRoute route x ⟨i.castSucc.1, by omega⟩) x =
            benesStageWalk hN k (by omega)
              (fun i => route x ⟨i.castSucc.1, by omega⟩) x := by
        simpa using ih (by omega)
      have hbranch :
          onePermutationTwoStageRoute route x ⟨k, by omega⟩ = route x ⟨k, by omega⟩ := by
        exact onePermutationTwoStageRoute_first route x ⟨k, hklt⟩
      have hcoord : benesTwoStageCoordinate ⟨k, by omega⟩ =
          benesStageCoordinate hN ⟨k, by omega⟩ := by
        simp [benesTwoStageCoordinate, benesStageCoordinate, hklt]
      calc
        benesTwoStageStep ⟨k, by omega⟩
            (onePermutationTwoStageRoute route x ⟨k, by omega⟩)
            (benesTwoStageWalk hN k (by omega)
              (fun i => onePermutationTwoStageRoute route x ⟨i.castSucc.1, by omega⟩) x) =
          benesTwoStageStep ⟨k, by omega⟩
            (route x ⟨k, by omega⟩)
            (benesStageWalk hN k (by omega)
              (fun i => route x ⟨i.castSucc.1, by omega⟩) x) := by
            rw [hbranch]
            exact congrArg (benesTwoStageStep ⟨k, by omega⟩
              (route x ⟨k, by omega⟩)) hstate
        _ = benesStageStep hN ⟨k, by omega⟩
            (route x ⟨k, by omega⟩)
            (benesStageWalk hN k (by omega)
              (fun i => route x ⟨i.castSucc.1, by omega⟩) x) := by
            funext q
            rw [benesTwoStageStep_apply, benesStageStep_apply, hcoord]

lemma benesTwoStageWalk_onePermutationRoute_suffix {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n - 1) :
    benesTwoStageWalk hN (n + 1 + k) (by omega)
        (fun i => onePermutationTwoStageRoute route x ⟨i.1, by omega⟩) x =
      benesStageWalk hN (n + k) (by omega)
        (fun i => route x ⟨i.1, by omega⟩) x := by
  induction k with
  | zero =>
      change benesTwoStageStep ⟨n, by omega⟩
          (onePermutationTwoStageRoute route x ⟨n, by omega⟩)
          (benesTwoStageWalk hN n (by omega)
            (fun i => onePermutationTwoStageRoute route x ⟨i.1, by omega⟩) x) =
        benesStageWalk hN n (by omega)
          (fun i => route x ⟨i.1, by omega⟩) x
      rw [benesTwoStageWalk_onePermutationRoute_prefix_first hN route x n (by omega)]
      rw [onePermutationTwoStageRoute_middle hN route x]
      simp [benesTwoStageStep]
  | succ k ih =>
      have hklt : k < n - 1 := by omega
      simp only [benesTwoStageWalk, benesStageWalk]
      have hstate :
          benesTwoStageWalk hN (n + 1 + k) (by omega)
              (fun i => onePermutationTwoStageRoute route x ⟨i.castSucc.1, by omega⟩) x =
            benesStageWalk hN (n + k) (by omega)
              (fun i => route x ⟨i.castSucc.1, by omega⟩) x := by
        simpa using ih (by omega)
      have hbranch :
          onePermutationTwoStageRoute route x ⟨n + 1 + k, by omega⟩ =
            route x ⟨n + k, by omega⟩ := by
        exact onePermutationTwoStageRoute_second route x ⟨k, hklt⟩
      have hcoord : benesTwoStageCoordinate ⟨n + 1 + k, by omega⟩ =
          benesStageCoordinate hN ⟨n + k, by omega⟩ := by
        apply Fin.ext
        have hlt : ¬ n + 1 + k < n := by omega
        simp [benesTwoStageCoordinate, benesStageCoordinate, hlt]
        omega
      calc
        benesTwoStageStep ⟨n + 1 + k, by omega⟩
            (onePermutationTwoStageRoute route x ⟨n + 1 + k, by omega⟩)
            (benesTwoStageWalk hN (n + 1 + k) (by omega)
              (fun i => onePermutationTwoStageRoute route x ⟨i.castSucc.1, by omega⟩) x) =
          benesTwoStageStep ⟨n + 1 + k, by omega⟩
            (route x ⟨n + k, by omega⟩)
            (benesStageWalk hN (n + k) (by omega)
              (fun i => route x ⟨i.castSucc.1, by omega⟩) x) := by
            rw [hbranch]
            exact congrArg (benesTwoStageStep ⟨n + 1 + k, by omega⟩
              (route x ⟨n + k, by omega⟩)) hstate
        _ = benesStageStep hN ⟨n + k, by omega⟩
            (route x ⟨n + k, by omega⟩)
            (benesStageWalk hN (n + k) (by omega)
              (fun i => route x ⟨i.castSucc.1, by omega⟩) x) := by
            funext q
            rw [benesTwoStageStep_apply, benesStageStep_apply, hcoord]

lemma benesTwoStageWalk_onePermutationRoute {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) :
    benesTwoStageWalk hN (2 * n) (by omega)
        (onePermutationTwoStageRoute route x) x =
      benesStageWalk hN (2 * n - 1) (by omega) (route x) x := by
  have hsuffix := benesTwoStageWalk_onePermutationRoute_suffix hN route x (n - 1) (by omega)
  have hlen1 : n + 1 + (n - 1) = 2 * n := by omega
  have hlen2 : n + (n - 1) = 2 * n - 1 := by omega
  have hcastTwo := benesTwoStageWalk_cast hN hlen1 (by omega) (by omega)
    (fun i : Fin (n + 1 + (n - 1)) =>
      onePermutationTwoStageRoute route x ⟨i.1, by omega⟩) x
  have hcastTwo' :
      benesTwoStageWalk hN (2 * n) (by omega)
          (onePermutationTwoStageRoute route x) x =
        benesTwoStageWalk hN (n + 1 + (n - 1)) (by omega)
          (fun i => onePermutationTwoStageRoute route x ⟨i.1, by omega⟩) x := by
    convert hcastTwo.symm using 1
    funext i
    rfl
  have hcastStage := benesStageWalk_cast hN hlen2 (by omega) (by omega)
    (fun i : Fin (n + (n - 1)) => route x ⟨i.1, by omega⟩) x
  have hcastStage' :
      benesStageWalk hN (2 * n - 1) (by omega) (route x) x =
        benesStageWalk hN (n + (n - 1)) (by omega)
          (fun i => route x ⟨i.1, by omega⟩) x := by
    calc
      benesStageWalk hN (2 * n - 1) (by omega) (route x) x =
          benesStageWalk hN (2 * n - 1) (by omega)
            (fun i => route x ⟨(Fin.cast hlen2.symm i).1, by omega⟩) x := by
        congr 2
      _ = benesStageWalk hN (n + (n - 1)) (by omega)
          (fun i => route x ⟨i.1, by omega⟩) x := hcastStage
  exact hcastTwo'.trans (hsuffix.trans hcastStage'.symm)

lemma onePermutationTwoStagePrefix_first {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (s : Fin (2 * n)) (hs : s.1 < n) :
    onePermutationTwoStagePrefix hN route x s =
      benesStagePrefix hN route x ⟨s.1, by omega⟩ := by
  simp only [onePermutationTwoStagePrefix, benesStagePrefix]
  simpa using benesTwoStageWalk_onePermutationRoute_prefix_first hN route x s.1 (by omega)

lemma onePermutationTwoStagePrefix_later {n : ℕ} (hN : 0 < n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (x : Fin n → Bool) (k : Fin (n - 1)) :
    onePermutationTwoStagePrefix hN route x ⟨n + 1 + k.1, by omega⟩ =
      benesStagePrefix hN route x ⟨n + k.1, by omega⟩ := by
  simp only [onePermutationTwoStagePrefix, benesStagePrefix]
  convert benesTwoStageWalk_onePermutationRoute_suffix hN route x k.1 (by omega) using 1

/-- Stretching a vertex-disjoint Beneš route table by an identity middle switch keeps it
vertex-disjoint: the pair (step, word reached) determines the source word and the step. -/
theorem onePermutationTwoStagePrefix_injective {n : ℕ} (hN : 0 < n)
    (hN2 : 2 ≤ n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (hvertex : Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
      (z.2, benesStagePrefix hN route z.1 z.2))) :
    Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n) =>
      (z.2, onePermutationTwoStagePrefix hN route z.1 z.2)) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hstage : s = t := congrArg Prod.fst h
  subst t
  have hprefix :
      onePermutationTwoStagePrefix hN route x s =
        onePermutationTwoStagePrefix hN route y s := congrArg Prod.snd h
  by_cases hs : s.1 < n
  · have hstandard :
        benesStagePrefix hN route x ⟨s.1, by omega⟩ =
          benesStagePrefix hN route y ⟨s.1, by omega⟩ := by
      rw [← onePermutationTwoStagePrefix_first hN route x s hs,
        ← onePermutationTwoStagePrefix_first hN route y s hs]
      exact hprefix
    have hcar :
        (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
          (z.2, benesStagePrefix hN route z.1 z.2))
            (x, ⟨s.1, by omega⟩) =
          (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
            (z.2, benesStagePrefix hN route z.1 z.2))
            (y, ⟨s.1, by omega⟩) := by
      exact Prod.ext rfl hstandard
    have hxy := hvertex hcar
    have hxy' : x = y := congrArg
      (fun z : (Fin n → Bool) × Fin (2 * n - 1) => z.1) hxy
    cases hxy'
    rfl
  · by_cases hmiddle : s.1 = n
    · have hn0 : 1 ≤ n := by omega
      have hnTwo : n < 2 * n := by omega
      have hnStage : n < 2 * n - 1 := by omega
      have hs_eq : s = (⟨n, hnTwo⟩ : Fin (2 * n)) := by
        apply Fin.ext
        exact hmiddle
      rw [hs_eq] at hprefix
      have hprefix_x :
          onePermutationTwoStagePrefix hN route x ⟨n, hnTwo⟩ =
            benesStagePrefix hN route x ⟨n, hnStage⟩ := by
        simp only [onePermutationTwoStagePrefix, benesStagePrefix]
        simpa using benesTwoStageWalk_onePermutationRoute_prefix_first
          hN route x n (by omega)
      have hprefix_y :
          onePermutationTwoStagePrefix hN route y ⟨n, hnTwo⟩ =
            benesStagePrefix hN route y ⟨n, hnStage⟩ := by
        simp only [onePermutationTwoStagePrefix, benesStagePrefix]
        simpa using benesTwoStageWalk_onePermutationRoute_prefix_first
          hN route y n (by omega)
      have hstandard :
          benesStagePrefix hN route x ⟨n, hnStage⟩ =
            benesStagePrefix hN route y ⟨n, hnStage⟩ := by
        rw [← hprefix_x, ← hprefix_y]
        exact hprefix
      have hcar :
          (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
            (z.2, benesStagePrefix hN route z.1 z.2))
              (x, ⟨n, hnStage⟩) =
            (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
              (z.2, benesStagePrefix hN route z.1 z.2))
              (y, ⟨n, hnStage⟩) := by
        exact Prod.ext rfl hstandard
      have hxy := hvertex hcar
      have hxy' : x = y := congrArg
        (fun z : (Fin n → Bool) × Fin (2 * n - 1) => z.1) hxy
      cases hxy'
      rfl
    · have hspos : n + 1 ≤ s.1 := by omega
      let k : Fin (n - 1) := ⟨s.1 - (n + 1), by omega⟩
      have hsrepr : s = ⟨n + 1 + k.1, by omega⟩ := by
        apply Fin.ext
        simp [k]
        omega
      rw [hsrepr] at hprefix
      have hstandard :
          benesStagePrefix hN route x ⟨n + k.1, by omega⟩ =
            benesStagePrefix hN route y ⟨n + k.1, by omega⟩ := by
        rw [← onePermutationTwoStagePrefix_later hN route x k,
          ← onePermutationTwoStagePrefix_later hN route y k]
        exact hprefix
      have hcar :
          (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
            (z.2, benesStagePrefix hN route z.1 z.2))
              (x, ⟨n + k.1, by omega⟩) =
            (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
              (z.2, benesStagePrefix hN route z.1 z.2))
              (y, ⟨n + k.1, by omega⟩) := by
        exact Prod.ext rfl hstandard
      have hxy := hvertex hcar
      have hxy' : x = y := congrArg
        (fun z : (Fin n → Bool) × Fin (2 * n - 1) => z.1) hxy
      cases hxy'
      rfl

theorem onePermutationFirstForwardEdge_injective {n : ℕ} (hN : 0 < n)
    (hN2 : 2 ≤ n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (hvertex : Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
      (z.2, benesStagePrefix hN route z.1 z.2))) :
    Function.Injective (fun z : (Fin n → Bool) × Fin n =>
      onePermutationFirstForwardEdge hN route z.1 z.2) := by
  rintro ⟨x, k⟩ ⟨y, l⟩ h
  have hstage : k = l := by
    apply Fin.ext
    simpa [onePermutationFirstForwardEdge, channelFirstForwardEdge] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1.1) h
  subst l
  have hprefix :
      twoStageRoutePrefix hN (fun u => onePermutationTwoStageRoute route u)
          x ⟨k.1, by omega⟩ =
        twoStageRoutePrefix hN (fun u => onePermutationTwoStageRoute route u)
          y ⟨k.1, by omega⟩ := by
    apply boolWordToZMod2_injective
    simpa [onePermutationFirstForwardEdge, channelFirstForwardEdge,
      twoStageRoutePrefix, benesTwoStagePrefix, boolWordToZMod2] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.2) h
  have hpack : (x, (⟨k.1, by omega⟩ : Fin (2 * n))) =
      (y, (⟨k.1, by omega⟩ : Fin (2 * n))) := by
    apply onePermutationTwoStagePrefix_injective hN hN2 route hvertex
    exact Prod.ext rfl hprefix
  have hxy : x = y := congrArg
    (fun z : (Fin n → Bool) × Fin (2 * n) => z.1) hpack
  cases hxy
  rfl

theorem onePermutationCanonicalMiddleForwardEdge_injective {n : ℕ} (hN : 0 < n)
    (hN2 : 2 ≤ n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (hvertex : Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
      (z.2, benesStagePrefix hN route z.1 z.2))) :
    Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n) =>
      onePermutationCanonicalMiddleForwardEdge hN route z.1 z.2) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hstage : s = t := by
    apply Fin.ext
    simpa [onePermutationCanonicalMiddleForwardEdge,
      channelCanonicalMiddleForwardEdge] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1.1) h
  subst t
  have hfold :
      foldBitReverseRoutePrefix hN
          (onePermutationTwoStagePrefix hN route x ⟨n, by omega⟩) s =
        foldBitReverseRoutePrefix hN
          (onePermutationTwoStagePrefix hN route y ⟨n, by omega⟩) s := by
    apply boolWordToZMod2_injective
    simpa [onePermutationCanonicalMiddleForwardEdge,
      channelCanonicalMiddleForwardEdge] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.2) h
  have hmid :
      onePermutationTwoStagePrefix hN route x ⟨n, by omega⟩ =
        onePermutationTwoStagePrefix hN route y ⟨n, by omega⟩ :=
    foldBitReverseRoutePrefix_injective hN s hfold
  have hpack :
      (x, (⟨n, by omega⟩ : Fin (2 * n))) =
        (y, (⟨n, by omega⟩ : Fin (2 * n))) := by
    apply onePermutationTwoStagePrefix_injective hN hN2 route hvertex
    exact Prod.ext rfl hmid
  have hxy : x = y := congrArg
    (fun z : (Fin n → Bool) × Fin (2 * n) => z.1) hpack
  cases hxy
  rfl

theorem onePermutationCanonicalFinalForwardEdge_injective {n : ℕ} (hN : 0 < n)
    (hN2 : 2 ≤ n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (hvertex : Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
      (z.2, benesStagePrefix hN route z.1 z.2))) :
    Function.Injective (fun z : (Fin n → Bool) × Fin n =>
      onePermutationCanonicalFinalForwardEdge hN route z.1 z.2) := by
  rintro ⟨x, k⟩ ⟨y, l⟩ h
  have hstage : k = l := by
    apply Fin.ext
    simpa [onePermutationCanonicalFinalForwardEdge,
      channelCanonicalFinalForwardEdge] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1.1) h
  subst l
  have hstate :
      (channelCanonicalFinalEdge hN
        (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
        (x, ⟨0, by omega⟩) k).1.2 =
        (channelCanonicalFinalEdge hN
          (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
          (y, ⟨0, by omega⟩) k).1.2 := by
    apply boolWordToZMod2_injective
    simpa [onePermutationCanonicalFinalForwardEdge,
      channelCanonicalFinalForwardEdge] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.2) h
  have hprefix :
      onePermutationTwoStagePrefix hN route x ⟨n + k.1, by omega⟩ =
        onePermutationTwoStagePrefix hN route y ⟨n + k.1, by omega⟩ := by
    have hprefix' :
        bitReverseWord
            (benesTwoStagePrefix hN
              (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
              (x, ⟨0, by omega⟩) ⟨n + k.1, by omega⟩) =
          bitReverseWord
            (benesTwoStagePrefix hN
              (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
              (y, ⟨0, by omega⟩) ⟨n + k.1, by omega⟩) := by
      rw [← channelCanonicalFinalPrefix_eq_bitReverse_benesTwoStagePrefix
        hN (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
        (x, ⟨0, by omega⟩) k,
        ← channelCanonicalFinalPrefix_eq_bitReverse_benesTwoStagePrefix
        hN (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
        (y, ⟨0, by omega⟩) k]
      exact hstate
    have hprefix'' := congrArg (bitReverseWord) hprefix'
    simpa [onePermutationTwoStagePrefix, benesTwoStagePrefix,
      bitReverseWord_involutive] using hprefix''
  have hpack :
      (x, (⟨n + k.1, by omega⟩ : Fin (2 * n))) =
        (y, (⟨n + k.1, by omega⟩ : Fin (2 * n))) := by
    apply onePermutationTwoStagePrefix_injective hN hN2 route hvertex
    exact Prod.ext rfl hprefix
  have hxy : x = y := congrArg
    (fun z : (Fin n → Bool) × Fin (2 * n) => z.1) hpack
  cases hxy
  rfl

theorem onePermutationTailForwardEdge_injective {n : ℕ} (hN : 0 < n)
    (p : (Fin n → Bool) ≃ (Fin n → Bool)) :
    Function.Injective (fun z : (Fin n → Bool) × Fin n =>
      onePermutationTailForwardEdge hN p z.1 z.2) := by
  rintro ⟨x, k⟩ ⟨y, l⟩ h
  have hstage : k = l := by
    apply Fin.ext
    simpa [onePermutationTailForwardEdge] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1.1) h
  subst l
  have hstate : p x = p y := by
    apply boolWordToZMod2_injective
    simpa [onePermutationTailForwardEdge] using
      congrArg (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.2) h
  have hxy : x = y := p.injective hstate
  cases hxy
  rfl

/-- For `n ≥ 2` and a vertex-disjoint Beneš route table, the map `(x, s) ↦` edge `s` of the walk of
`x` is injective: the walks of all words use pairwise distinct edges. -/
theorem onePermutationWrappedEdge_injective {n : ℕ} (hN : 0 < n)
    (hN2 : 2 ≤ n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (p : (Fin n → Bool) ≃ (Fin n → Bool))
    (hvertex : Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
      (z.2, benesStagePrefix hN route z.1 z.2))) :
    Function.Injective (fun z : (Fin n → Bool) × Fin (5 * n) =>
      onePermutationWrappedEdge hN route p z.1 z.2) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hsource := congrArg
    (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1) h
  have hs_layer := onePermutationWrappedEdge_source_layer hN route p x s
  have ht_layer := onePermutationWrappedEdge_source_layer hN route p y t
  have hstage : s = t := by
    apply Fin.ext
    exact congrArg Fin.val (hs_layer.symm.trans (hsource.trans ht_layer))
  subst t
  by_cases hs : s.1 < n
  · have hxy := onePermutationFirstForwardEdge_injective hN hN2 route hvertex (show
      (fun z : (Fin n → Bool) × Fin n =>
        onePermutationFirstForwardEdge hN route z.1 z.2) (x, ⟨s.1, by omega⟩) =
      (fun z : (Fin n → Bool) × Fin n =>
        onePermutationFirstForwardEdge hN route z.1 z.2) (y, ⟨s.1, by omega⟩) by
      simpa [onePermutationWrappedEdge, hs] using h)
    have hfirst : x = y := congrArg Prod.fst hxy
    cases hfirst
    rfl
  · by_cases hs' : s.1 < 3 * n
    · have hmiddle := onePermutationCanonicalMiddleForwardEdge_injective
        hN hN2 route hvertex (show
          (fun z : (Fin n → Bool) × Fin (2 * n) =>
            onePermutationCanonicalMiddleForwardEdge hN route z.1 z.2)
              (x, ⟨s.1 - n, by omega⟩) =
            (fun z : (Fin n → Bool) × Fin (2 * n) =>
              onePermutationCanonicalMiddleForwardEdge hN route z.1 z.2)
              (y, ⟨s.1 - n, by omega⟩) by
          simpa [onePermutationWrappedEdge, hs, hs'] using h)
      have hxy : x = y := congrArg Prod.fst hmiddle
      cases hxy
      rfl
    · by_cases hs'' : s.1 < 4 * n
      · have hfinal := onePermutationCanonicalFinalForwardEdge_injective
          hN hN2 route hvertex (show
            (fun z : (Fin n → Bool) × Fin n =>
              onePermutationCanonicalFinalForwardEdge hN route z.1 z.2)
                (x, ⟨s.1 - 3 * n, by omega⟩) =
              (fun z : (Fin n → Bool) × Fin n =>
                onePermutationCanonicalFinalForwardEdge hN route z.1 z.2)
                (y, ⟨s.1 - 3 * n, by omega⟩) by
            simpa [onePermutationWrappedEdge, hs, hs', hs''] using h)
        have hxy : x = y := congrArg Prod.fst hfinal
        cases hxy
        rfl
      · have htail := onePermutationTailForwardEdge_injective hN p (show
          (fun z : (Fin n → Bool) × Fin n =>
            onePermutationTailForwardEdge hN p z.1 z.2)
              (x, ⟨s.1 - 4 * n, by omega⟩) =
            (fun z : (Fin n → Bool) × Fin n =>
              onePermutationTailForwardEdge hN p z.1 z.2)
              (y, ⟨s.1 - 4 * n, by omega⟩) by
          simpa [onePermutationWrappedEdge, hs, hs', hs''] using h)
        have hxy : x = y := congrArg Prod.fst htail
        cases hxy
        rfl

/-- **Routing one permutation.** For `n ≥ 2` and a permutation `p` of `n`-bit words there is a
route such that the walks `onePermutationWrappedEdge` of all words are edge-disjoint, each walk is
connected (each edge ends where the next begins), and the walk of `x` ends at `(0, p x)`. -/
theorem exists_onePermutationWrappedEdge {n : ℕ} (hN : 0 < n)
    (hN2 : 2 ≤ n) (p : (Fin n → Bool) ≃ (Fin n → Bool)) :
    ∃ route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool),
      (∀ x, benesTwoStageWalk hN (2 * n) (by omega)
        (onePermutationTwoStageRoute route x) x = bitReverseWord (p x)) ∧
      Function.Injective (fun z : (Fin n → Bool) × Fin (5 * n) =>
        onePermutationWrappedEdge hN route p z.1 z.2) ∧
      (∀ x s (hs : s.1 + 1 < 5 * n),
        wrappedDeBruijnEdgeTarget hN (by omega)
            (onePermutationWrappedEdge hN route p x s) =
          (onePermutationWrappedEdge hN route p x
            ⟨s.1 + 1, hs⟩).1) ∧
      (∀ x, wrappedDeBruijnEdgeTarget hN (by omega)
        (onePermutationWrappedEdge hN route p x
          ⟨5 * n - 1, by omega⟩) =
        (⟨0, by omega⟩, boolWordToZMod2 (p x))) := by
  let target : (Fin n → Bool) ≃ (Fin n → Bool) :=
    p.trans (bitReverseWordEquiv)
  obtain ⟨route, hroute, hvertex⟩ :=
    exists_benes_vertexDisjointRouteTable hN target
  have hone : ∀ x, benesTwoStageWalk hN (2 * n) (by omega)
      (onePermutationTwoStageRoute route x) x = bitReverseWord (p x) := by
    intro x
    rw [benesTwoStageWalk_onePermutationRoute hN route x, hroute]
    rfl
  refine ⟨route, hone, onePermutationWrappedEdge_injective hN hN2 route p hvertex,
    ?_, ?_⟩
  · intro x s hs
    exact onePermutationWrappedEdge_target hN route p hone x s hs
  · intro x
    exact onePermutationWrappedEdge_endpoint hN route p x

/-- The case `n = 1` of `exists_onePermutationWrappedEdge`. -/
theorem exists_onePermutationWrappedEdge_one
    (p : (Fin 1 → Bool) ≃ (Fin 1 → Bool)) :
    ∃ route : (Fin 1 → Bool) → (Fin (2 * 1 - 1) → Bool),
      (∀ x, benesTwoStageWalk (by omega) (2 * 1) (by omega)
        (onePermutationTwoStageRoute route x) x = bitReverseWord (p x)) ∧
      Function.Injective (fun z : (Fin 1 → Bool) × Fin (5 * 1) =>
        onePermutationWrappedEdge (by omega) route p z.1 z.2) ∧
      (∀ x s (hs : s.1 + 1 < 5 * 1),
        wrappedDeBruijnEdgeTarget (by omega) (by omega)
            (onePermutationWrappedEdge (by omega) route p x s) =
          (onePermutationWrappedEdge (by omega) route p x
            ⟨s.1 + 1, hs⟩).1) ∧
      (∀ x, wrappedDeBruijnEdgeTarget (by omega) (by omega)
        (onePermutationWrappedEdge (by omega) route p x
          ⟨5 * 1 - 1, by omega⟩) =
        (⟨0, by omega⟩, boolWordToZMod2 (p x))) := by
  let target : (Fin 1 → Bool) ≃ (Fin 1 → Bool) :=
    p.trans (bitReverseWordEquiv)
  obtain ⟨route, hroute, _⟩ := exists_benes_vertexDisjointRouteTable (by omega) target
  have hone : ∀ x, benesTwoStageWalk (by omega) (2 * 1) (by omega)
      (onePermutationTwoStageRoute route x) x = bitReverseWord (p x) := by
    intro x
    rw [benesTwoStageWalk_onePermutationRoute (by omega) route x, hroute]
    rfl
  refine ⟨route, hone, onePermutationWrappedEdge_injective_one route p hone,
    ?_, ?_⟩
  · intro x s hs
    exact onePermutationWrappedEdge_target (by omega) route p hone x s hs
  · intro x
    exact onePermutationWrappedEdge_endpoint (by omega) route p x

/-- For `n ≥ 2` and a permutation `p`, there is a `2n`-switch two-stage butterfly route sending
each `x` to `bitReverseWord (p x)` whose route table is vertex-disjoint. -/
theorem exists_onePermutationTwoStageRouteTable {n : ℕ} (hN : 0 < n)
    (hN2 : 2 ≤ n)
    (p : (Fin n → Bool) ≃ (Fin n → Bool)) :
    ∃ route : (Fin n → Bool) → (Fin (2 * n) → Bool),
      (∀ x, benesTwoStageWalk hN (2 * n) (by omega) (route x) x =
        bitReverseWord (p x)) ∧
      Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n) =>
        (z.2, twoStageRoutePrefix hN route z.1 z.2)) := by
  let target : (Fin n → Bool) ≃ (Fin n → Bool) := p.trans (bitReverseWordEquiv)
  obtain ⟨baseRoute, hroute, hvertex⟩ := exists_benes_vertexDisjointRouteTable hN target
  refine ⟨fun x => onePermutationTwoStageRoute baseRoute x, ?_, ?_⟩
  · intro x
    rw [benesTwoStageWalk_onePermutationRoute hN baseRoute x, hroute]
    rfl
  · exact onePermutationTwoStagePrefix_injective hN hN2 baseRoute hvertex

/-- For every permutation `p`, there is a `2n`-switch two-stage butterfly route sending each `x`
to `bitReverseWord (p x)`. -/
theorem exists_onePermutationTwoStageRouteEndpoint {n : ℕ} (hN : 0 < n)
    (p : (Fin n → Bool) ≃ (Fin n → Bool)) :
    ∃ route : (Fin n → Bool) → (Fin (2 * n) → Bool),
      ∀ x, benesTwoStageWalk hN (2 * n) (by omega) (route x) x =
        bitReverseWord (p x) := by
  let target : (Fin n → Bool) ≃ (Fin n → Bool) := p.trans (bitReverseWordEquiv)
  obtain ⟨route, hroute, _⟩ := exists_benes_vertexDisjointRouteTable hN target
  refine ⟨fun x => onePermutationTwoStageRoute route x, ?_⟩
  intro x
  rw [benesTwoStageWalk_onePermutationRoute hN route x, hroute]
  rfl

end

end
end PCP.BGHSV04
