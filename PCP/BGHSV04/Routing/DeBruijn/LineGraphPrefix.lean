import PCP.BGHSV04.Routing.DeBruijn.LineGraph
import PCP.BGHSV04.Routing.OnePermutation

/-!
# Routing two permutations through the line-graph projection (§6.1)

Given two permutations `p` and `q` of `n`-bit words, this file routes the `2 · 2ⁿ` packets
`(x, b)` (to `p x` for `b = false`, to `q x` for `b = true`) along `5n`-step walks in the wrapped
de Bruijn graph on `n`-bit words with `5n` layers, with no two packets sharing an edge. The walks
are the line-graph projections (`PCP.BGHSV04.Routing.DeBruijn.LineGraph`) of vertex-disjoint walks
in the `(n + 1)`-bit wrapped graph that route the single permutation
`lineGraphTwoPermutationEndpointLift p q`: the first `4(n + 1)` layers of the one-permutation walk
`onePermutationWrappedEdge` (which fit into `5n` layers when `n ≥ 4`), followed by `n - 4` steps
that stay at the endpoint.

## Main results

* `exists_lineGraphTwoPermutationFullRoute`: the routing for `n ≥ 5`.
* `exists_lineGraphTwoPermutationFourRoute`: the routing for `n = 4`, where `4(n + 1) = 5n` and
  there is no tail.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The `s`-th edge, for `s < 4(n + 1)`, of the one-permutation walk of `x` in the `(n + 1)`-bit
wrapped graph, placed in a graph with `5n ≥ 4(n + 1)` layers. -/
noncomputable def onePermutationPrefixEdge {n : ℕ}
    (hK : 4 * (n + 1) ≤ 5 * n)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (x : Fin (n + 1) → Bool) (s : Fin (4 * (n + 1))) :
    WrappedDeBruijnEdge (n + 1) (5 * n) :=
  let e := onePermutationWrappedEdge (by omega) route p x ⟨s.1, by omega⟩
  ((⟨⟨s.1, by omega⟩, e.1.2⟩, e.2))

/-- The `k`-th tail edge, for `k < n - 4`, of the two-permutation route: the projection of the
vertex `p x` of the `(n + 1)`-bit wrapped graph in layer `4(n + 1) + k`. -/
noncomputable def lineGraphTwoPermutationTailEdge {n : ℕ}
    (hN : 0 < n) (hN5 : 5 ≤ n)
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (x : Fin (n + 1) → Bool) (k : Fin (n - 4)) :
    WrappedDeBruijnEdge n (5 * n) :=
  lineGraphProjectedWrappedEdge hN
    ((⟨⟨4 * (n + 1) + k.1, by omega⟩, boolWordToZMod2 (p x)⟩ :
      WrappedDeBruijnVertex (n + 1) (5 * n)))

theorem lineGraphTwoPermutationTailEdge_target {n : ℕ}
    (hN : 0 < n) (hN5 : 5 ≤ n)
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (x : Fin (n + 1) → Bool) (k : Fin (n - 4))
    (hk : k.1 + 1 < n - 4) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphTwoPermutationTailEdge hN hN5 p x k) =
      (lineGraphTwoPermutationTailEdge hN hN5 p x
        ⟨k.1 + 1, by omega⟩).1 := by
  let e : WrappedDeBruijnEdge (n + 1) (5 * n) :=
    (⟨⟨4 * (n + 1) + k.1, by omega⟩, boolWordToZMod2 (p x)⟩, false)
  have htarget :
      wrappedDeBruijnEdgeTarget (Nat.succ_pos n) (by omega) e =
        (⟨⟨4 * (n + 1) + k.1 + 1, by omega⟩,
          boolWordToZMod2 (p x)⟩) := by
    apply Prod.ext
    · apply Fin.ext
      change (4 * (n + 1) + k.1 + 1) % (5 * n) =
        4 * (n + 1) + k.1 + 1
      exact Nat.mod_eq_of_lt (by omega)
    · simp [e, wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor,
        wrappedDeBruijnNeighborZero]
  have hprojected := lineGraphProjectedWrappedEdge_target hN (by omega) e (by
    change 4 * (n + 1) + k.1 + 1 < 5 * n
    omega)
  rw [htarget] at hprojected
  simpa [lineGraphTwoPermutationTailEdge, e, Nat.add_assoc] using hprojected

theorem lineGraphTwoPermutationTailEdge_final_target {n : ℕ}
    (hN : 0 < n) (hN5 : 5 ≤ n)
    (p q : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) (b : Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphTwoPermutationTailEdge hN hN5
          (lineGraphTwoPermutationEndpointLift p q)
          (Fin.snoc x b) ⟨n - 5, by omega⟩) =
      (⟨0, by omega⟩,
        boolWordToZMod2 (if b then q x else p x)) := by
  let v : Fin (n + 1) → ZMod 2 :=
    boolWordToZMod2
      (lineGraphTwoPermutationEndpointLift p q (Fin.snoc x b))
  have hstate :
      lineGraphWrappedState hN 0
          (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) =
        boolWordToZMod2 (if b then q x else p x) := by
    cases hb : b with
    | false =>
        have hsource :
            lineGraphSource hN
                (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) =
              finToDeBruijnBits hN (boolWordToZMod2 (p x)) := by
          calc
            lineGraphSource hN
                (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) =
                finToDeBruijnBits hN
                  (deBruijnBitsToFin
                    (lineGraphSource hN
                      (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v))) := by
              rw [finToDeBruijnBits_deBruijnBitsToFin]
            _ = finToDeBruijnBits hN (boolWordToZMod2 (p x)) := by
              congr 1
              simpa [v, hb] using
                lineGraphTwoPermutationEndpointLift_source_false hN p q x
        apply deBruijnLayerCoordinate_injective hN 0
        calc
          deBruijnLayerCoordinate hN 0
              (lineGraphWrappedState hN 0
                (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v)) =
              lineGraphSource hN
                (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) :=
            lineGraphWrappedState_coordinate hN 0 _
          _ = finToDeBruijnBits hN (boolWordToZMod2 (p x)) := hsource
          _ = deBruijnLayerCoordinate hN 0 (boolWordToZMod2 (p x)) := by
            funext q
            simp [deBruijnLayerCoordinate]
    | true =>
        have hsource :
            lineGraphSource hN
                (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) =
              finToDeBruijnBits hN (boolWordToZMod2 (q x)) := by
          calc
            lineGraphSource hN
                (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) =
                finToDeBruijnBits hN
                  (deBruijnBitsToFin
                    (lineGraphSource hN
                      (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v))) := by
              rw [finToDeBruijnBits_deBruijnBitsToFin]
            _ = finToDeBruijnBits hN (boolWordToZMod2 (q x)) := by
              congr 1
              simpa [v, hb] using
                lineGraphTwoPermutationEndpointLift_source_true hN p q x
        apply deBruijnLayerCoordinate_injective hN 0
        calc
          deBruijnLayerCoordinate hN 0
              (lineGraphWrappedState hN 0
                (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v)) =
              lineGraphSource hN
                (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) :=
            lineGraphWrappedState_coordinate hN 0 _
          _ = finToDeBruijnBits hN (boolWordToZMod2 (q x)) := hsource
          _ = deBruijnLayerCoordinate hN 0 (boolWordToZMod2 (q x)) := by
            funext q
            simp [deBruijnLayerCoordinate]
  have hwrap := lineGraphProjectedFinalWrap_target hN v
  simpa [lineGraphTwoPermutationTailEdge, v,
    show 4 * (n + 1) + (n - 5) = 5 * n - 1 by omega, hstate] using hwrap

/-- At the wrap-around to layer `0`, the endpoint `lineGraphTwoPermutationEndpointLift p q`
of `Fin.snoc x b` projects to the `n`-bit node `p x` (for `b = false`) or `q x` (for
`b = true`). -/
theorem lineGraphTwoPermutationEndpointLift_state_at_wrap {n : ℕ}
    (hN : 0 < n) (p q : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) (b : Bool) :
    lineGraphWrappedState hN 0
        (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n)
          (boolWordToZMod2
            (lineGraphTwoPermutationEndpointLift p q (Fin.snoc x b)))) =
      boolWordToZMod2 (if b then q x else p x) := by
  let v : Fin (n + 1) → ZMod 2 :=
    boolWordToZMod2
      (lineGraphTwoPermutationEndpointLift p q (Fin.snoc x b))
  have hsource :
      lineGraphSource hN
          (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) =
        finToDeBruijnBits hN
          (boolWordToZMod2 (if b then q x else p x)) := by
    cases hb : b with
    | false =>
        calc
          lineGraphSource hN
              (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) =
              finToDeBruijnBits hN
                (deBruijnBitsToFin
                  (lineGraphSource hN
                    (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v))) := by
            rw [finToDeBruijnBits_deBruijnBitsToFin]
          _ = finToDeBruijnBits hN (boolWordToZMod2 (p x)) := by
            congr 1
            simpa [v, hb] using
              lineGraphTwoPermutationEndpointLift_source_false hN p q x
    | true =>
        calc
          lineGraphSource hN
              (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) =
              finToDeBruijnBits hN
                (deBruijnBitsToFin
                  (lineGraphSource hN
                    (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v))) := by
            rw [finToDeBruijnBits_deBruijnBitsToFin]
          _ = finToDeBruijnBits hN (boolWordToZMod2 (q x)) := by
            congr 1
            simpa [v, hb] using
              lineGraphTwoPermutationEndpointLift_source_true hN p q x
  apply deBruijnLayerCoordinate_injective hN 0
  calc
    deBruijnLayerCoordinate hN 0
        (lineGraphWrappedState hN 0
          (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v)) =
      lineGraphSource hN
        (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v) :=
      lineGraphWrappedState_coordinate hN 0 _
    _ = finToDeBruijnBits hN
        (boolWordToZMod2 (if b then q x else p x)) := hsource
    _ = deBruijnLayerCoordinate hN 0
        (boolWordToZMod2 (if b then q x else p x)) := by
      funext q
      simp [deBruijnLayerCoordinate]

theorem lineGraphTwoPermutationTailEdge_injective {n : ℕ}
    (hN : 0 < n) (hN5 : 5 ≤ n)
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool)) :
    Function.Injective (fun z : (Fin (n + 1) → Bool) × Fin (n - 4) =>
      lineGraphTwoPermutationTailEdge hN hN5 p z.1 z.2) := by
  rintro ⟨x, k⟩ ⟨y, l⟩ h
  have hstage_val : k.1 = l.1 := by
    have hstage := congrArg
      (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1.1) h
    simpa [lineGraphTwoPermutationTailEdge, lineGraphProjectedWrappedEdge,
      lineGraphWrappedEdge] using hstage
  have hstage : k = l := Fin.ext hstage_val
  subst l
  have hk := k.isLt
  have hn4 : 4 ≤ n := by omega
  have hsub : n - 4 + 4 = n := Nat.sub_add_cancel hn4
  have hk4 : k.1 + 4 < n := by omega
  have hfin : 4 * (n + 1) + k.1 < 5 * n := by omega
  have hline :
      lineGraphWrappedEdge hN
          ⟨4 * (n + 1) + k.1, hfin⟩
          (deBruijnLayerCoordinate (Nat.succ_pos n)
            (⟨4 * (n + 1) + k.1, hfin⟩ : Fin (5 * n))
            (boolWordToZMod2 (p x))) =
        lineGraphWrappedEdge hN
          ⟨4 * (n + 1) + k.1, hfin⟩
          (deBruijnLayerCoordinate (Nat.succ_pos n)
            (⟨4 * (n + 1) + k.1, hfin⟩ : Fin (5 * n))
            (boolWordToZMod2 (p y))) := by
    simpa [lineGraphTwoPermutationTailEdge, lineGraphProjectedWrappedEdge] using
      h
  have hcoord := lineGraphWrappedEdge_injective hN
    (⟨4 * (n + 1) + k.1, hfin⟩ : Fin (5 * n)) hline
  have hword : boolWordToZMod2 (p x) = boolWordToZMod2 (p y) :=
    deBruijnLayerCoordinate_injective (Nat.succ_pos n)
      (⟨4 * (n + 1) + k.1, hfin⟩ : Fin (5 * n)) hcoord
  have hxy : x = y := p.injective (boolWordToZMod2_injective hword)
  exact Prod.ext hxy rfl

theorem onePermutationPrefixEdge_target {n : ℕ}
    (hK : 4 * (n + 1) ≤ 5 * n)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (hroute : ∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
      (onePermutationTwoStageRoute route y) y = bitReverseWord (p y))
    (x : Fin (n + 1) → Bool) (s : Fin (4 * (n + 1)))
    (hs : s.1 + 1 < 4 * (n + 1)) :
    wrappedDeBruijnEdgeTarget (by omega) (by omega)
      (onePermutationPrefixEdge hK route p x s) =
      (onePermutationPrefixEdge hK route p x ⟨s.1 + 1, by omega⟩).1 := by
  have hslt : s.1 < 4 * (n + 1) := s.isLt
  have hnextNat : s.1 + 1 < 5 * (n + 1) := by omega
  have htarget := onePermutationWrappedEdge_target
    (n := n + 1) (by omega) route p hroute x ⟨s.1, by omega⟩ hnextNat
  apply Prod.ext
  · apply Fin.ext
    change (s.1 + 1) % (5 * n) = s.1 + 1
    exact Nat.mod_eq_of_lt (by omega)
  · have hstate := congrArg
      (fun v : WrappedDeBruijnVertex (n + 1) (5 * (n + 1)) => v.2) htarget
    have hs_layer := onePermutationWrappedEdge_source_layer (by omega) route p x
      ⟨s.1, by omega⟩
    convert hstate using 1 <;>
      simp [onePermutationPrefixEdge, wrappedDeBruijnEdgeTarget,
        wrappedDeBruijnNeighbor, hs_layer] ;
      rfl

theorem onePermutationProjectedPrefixEdge_target {n : ℕ} (hN : 0 < n)
    (hK : 4 * (n + 1) ≤ 5 * n)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (hroute : ∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
      (onePermutationTwoStageRoute route y) y = bitReverseWord (p y))
    (x : Fin (n + 1) → Bool) (s : Fin (4 * (n + 1)))
    (hs : s.1 + 1 < 4 * (n + 1)) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphProjectedWrappedEdge hN
          (onePermutationPrefixEdge hK route p x s).1) =
      (lineGraphProjectedWrappedEdge hN
        (onePermutationPrefixEdge hK route p x ⟨s.1 + 1, by omega⟩).1).1 := by
  have hslt : s.1 < 4 * (n + 1) := s.isLt
  have hbaseNext : s.1 + 1 < 5 * n := by omega
  have hprojected := lineGraphProjectedWrappedEdge_target hN (by omega)
    (onePermutationPrefixEdge hK route p x s) hbaseNext
  rw [onePermutationPrefixEdge_target hK route p hroute x s hs] at hprojected
  exact hprojected

theorem onePermutationWrappedEdge_source_injective_four {n : ℕ}
    (hN : 0 < n) (hN2 : 2 ≤ n)
    (route : (Fin n → Bool) → (Fin (2 * n - 1) → Bool))
    (p : (Fin n → Bool) ≃ (Fin n → Bool))
    (hvertex : Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n - 1) =>
      (z.2, benesStagePrefix hN route z.1 z.2))) :
    Function.Injective (fun z : (Fin n → Bool) × Fin (4 * n) =>
      (onePermutationWrappedEdge hN route p z.1
        ⟨z.2.1, by omega⟩).1) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hsource := congrArg (fun v : WrappedDeBruijnVertex n (5 * n) => v.1) h
  have hs_layer := onePermutationWrappedEdge_source_layer hN route p x
    ⟨s.1, by omega⟩
  have ht_layer := onePermutationWrappedEdge_source_layer hN route p y
    ⟨t.1, by omega⟩
  have hstage : s = t := by
    apply Fin.ext
    simpa using congrArg Fin.val (hs_layer.symm.trans (hsource.trans ht_layer))
  subst t
  by_cases hs : s.1 < n
  · have hprefix :
        onePermutationTwoStagePrefix hN route x ⟨s.1, by omega⟩ =
          onePermutationTwoStagePrefix hN route y ⟨s.1, by omega⟩ := by
      apply boolWordToZMod2_injective
      simpa [onePermutationWrappedEdge, onePermutationFirstForwardEdge,
        channelFirstForwardEdge, onePermutationTwoStagePrefix,
        benesTwoStagePrefix, hs] using
        congrArg (fun v : WrappedDeBruijnVertex n (5 * n) => v.2) h
    have hpack :
        (x, (⟨s.1, by omega⟩ : Fin (2 * n))) =
          (y, (⟨s.1, by omega⟩ : Fin (2 * n))) := by
      apply onePermutationTwoStagePrefix_injective hN hN2 route hvertex
      exact Prod.ext rfl hprefix
    have hxy : x = y := congrArg Prod.fst hpack
    exact Prod.ext hxy rfl
  · by_cases hmiddle : s.1 < 3 * n
    · let k : Fin (2 * n) := ⟨s.1 - n, by omega⟩
      have hfold :
          foldBitReverseRoutePrefix hN
              (onePermutationTwoStagePrefix hN route x ⟨n, by omega⟩) k =
            foldBitReverseRoutePrefix hN
              (onePermutationTwoStagePrefix hN route y ⟨n, by omega⟩) k := by
        apply boolWordToZMod2_injective
        simpa [onePermutationWrappedEdge,
          onePermutationCanonicalMiddleForwardEdge,
          channelCanonicalMiddleForwardEdge, k, hs, hmiddle] using
          congrArg (fun v : WrappedDeBruijnVertex n (5 * n) => v.2) h
      have hmid :
          onePermutationTwoStagePrefix hN route x ⟨n, by omega⟩ =
            onePermutationTwoStagePrefix hN route y ⟨n, by omega⟩ :=
        foldBitReverseRoutePrefix_injective hN k hfold
      have hpack :
          (x, (⟨n, by omega⟩ : Fin (2 * n))) =
            (y, (⟨n, by omega⟩ : Fin (2 * n))) := by
        apply onePermutationTwoStagePrefix_injective hN hN2 route hvertex
        exact Prod.ext rfl hmid
      have hxy : x = y := congrArg Prod.fst hpack
      exact Prod.ext hxy rfl
    · have hfinal : s.1 < 4 * n := s.isLt
      let k : Fin n := ⟨s.1 - 3 * n, by omega⟩
      have hstate :
          (channelCanonicalFinalEdge hN
            (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
            (x, ⟨0, by omega⟩) k).1.2 =
            (channelCanonicalFinalEdge hN
              (fun z : (Fin n → Bool) × Fin 2 => onePermutationTwoStageRoute route z.1)
              (y, ⟨0, by omega⟩) k).1.2 := by
        apply boolWordToZMod2_injective
        simpa [onePermutationWrappedEdge,
          onePermutationCanonicalFinalForwardEdge,
          channelCanonicalFinalForwardEdge, k, hs, hmiddle, hfinal] using
          congrArg (fun v : WrappedDeBruijnVertex n (5 * n) => v.2) h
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
      have hmid :
          onePermutationTwoStagePrefix hN route x ⟨n + k.1, by omega⟩ =
            onePermutationTwoStagePrefix hN route y ⟨n + k.1, by omega⟩ := by
        simpa [onePermutationTwoStagePrefix, benesTwoStagePrefix,
          bitReverseWord_involutive] using hprefix''
      have hpack :
          (x, (⟨n + k.1, by omega⟩ : Fin (2 * n))) =
            (y, (⟨n + k.1, by omega⟩ : Fin (2 * n))) := by
        apply onePermutationTwoStagePrefix_injective hN hN2 route hvertex
        exact Prod.ext rfl hmid
      have hxy : x = y := congrArg Prod.fst hpack
      exact Prod.ext hxy rfl

theorem onePermutationProjectedWrappedEdge_source_injective_four_at_base {n : ℕ}
    (hN : 0 < n) (hK : 4 * (n + 1) ≤ 5 * n)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (hvertex : Function.Injective (fun z : (Fin (n + 1) → Bool) ×
      Fin (2 * (n + 1) - 1) =>
      (z.2, benesStagePrefix (by omega) route z.1 z.2))) :
    Function.Injective (fun z : (Fin (n + 1) → Bool) × Fin (4 * (n + 1)) =>
      lineGraphProjectedWrappedEdge hN
        (onePermutationPrefixEdge hK route p z.1 z.2).1) := by
  have hsource_inj := onePermutationWrappedEdge_source_injective_four
    (n := n + 1) (by omega) (by omega) route p hvertex
  apply lineGraphProjectedWrappedEdge_injective_of_prefix hN hK
    (onePermutationPrefixEdge hK route p)
  · intro z
    rfl
  · intro z z' h
    rcases z with ⟨x, s⟩
    rcases z' with ⟨y, t⟩
    have hword :
        (onePermutationWrappedEdge (by omega) route p x ⟨s.1, by omega⟩).1.2 =
          (onePermutationWrappedEdge (by omega) route p y ⟨t.1, by omega⟩).1.2 := by
      have hword' := congrArg
        (fun v : WrappedDeBruijnVertex (n + 1) (5 * n) => v.2) h
      simpa [onePermutationPrefixEdge] using hword'
    have hstage_val : s.1 = t.1 := by
      have hstage : (⟨s.1, by omega⟩ : Fin (5 * n)) = ⟨t.1, by omega⟩ := by
        have hstage' := congrArg
          (fun v : WrappedDeBruijnVertex (n + 1) (5 * n) => v.1) h
        simpa [onePermutationPrefixEdge] using hstage'
      simpa using congrArg (fun u : Fin (5 * n) => u.1) hstage
    have hstage : s = t := Fin.ext hstage_val
    subst t
    have hnatural :
        (onePermutationWrappedEdge (by omega) route p x ⟨s.1, by omega⟩).1 =
          (onePermutationWrappedEdge (by omega) route p y ⟨s.1, by omega⟩).1 := by
      apply Prod.ext
      · exact (onePermutationWrappedEdge_source_layer (by omega) route p x
          ⟨s.1, by omega⟩).trans
          (onePermutationWrappedEdge_source_layer (by omega) route p y
            ⟨s.1, by omega⟩).symm
      · exact hword
    exact hsource_inj hnatural

/-- For `n ≥ 4` there is a one-permutation Beneš route for the endpoint lift of `p` and `q` whose
first `4(n + 1)` steps, projected to the `n`-bit wrapped graph, are edge-injective in
`(packet, step)` and form walks (each edge's target is the next edge's source). -/
theorem exists_lineGraphTwoPermutationFourForwardPrefix {n : ℕ}
    (hN : 0 < n) (hN4 : 4 ≤ n)
    (p q : (Fin n → Bool) ≃ (Fin n → Bool)) :
    ∃ route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool),
      (∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
        (onePermutationTwoStageRoute route y) y =
          bitReverseWord
            (lineGraphTwoPermutationEndpointLift p q y)) ∧
      Function.Injective (fun z : ((Fin n → Bool) × Bool) × Fin (4 * (n + 1)) =>
        lineGraphProjectedWrappedEdge hN
          (onePermutationPrefixEdge (by omega) route
            (lineGraphTwoPermutationEndpointLift p q)
            (Fin.snoc z.1.1 z.1.2) z.2).1) ∧
      (∀ x b s (hs : s.1 + 1 < 4 * (n + 1)),
        wrappedDeBruijnEdgeTarget hN (by omega)
          (lineGraphProjectedWrappedEdge hN
            (onePermutationPrefixEdge (by omega) route
              (lineGraphTwoPermutationEndpointLift p q)
              (Fin.snoc x b) s).1) =
          (lineGraphProjectedWrappedEdge hN
            (onePermutationPrefixEdge (by omega) route
              (lineGraphTwoPermutationEndpointLift p q)
              (Fin.snoc x b) ⟨s.1 + 1, by omega⟩).1).1) := by
  let pExt : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
    lineGraphTwoPermutationEndpointLift p q
  let target : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
    pExt.trans (bitReverseWordEquiv)
  obtain ⟨route, hrouteBase, hvertex⟩ :=
    exists_benes_vertexDisjointRouteTable (by omega) target
  have hroute : ∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
      (onePermutationTwoStageRoute route y) y =
        bitReverseWord (pExt y) := by
    intro y
    rw [benesTwoStageWalk_onePermutationRoute (by omega) route y, hrouteBase]
    rfl
  have hsource := onePermutationProjectedWrappedEdge_source_injective_four_at_base
    (n := n) hN (by omega) route pExt hvertex
  refine ⟨route, ?_, ?_, ?_⟩
  · simpa [pExt] using hroute
  · intro z z' h
    rcases z with ⟨⟨x, b⟩, s⟩
    rcases z' with ⟨⟨y, c⟩, t⟩
    have h' :
        (fun z : (Fin (n + 1) → Bool) × Fin (4 * (n + 1)) =>
          lineGraphProjectedWrappedEdge hN
            (onePermutationPrefixEdge (by omega) route pExt z.1 z.2).1)
            (Fin.snoc x b, s) =
          (fun z : (Fin (n + 1) → Bool) × Fin (4 * (n + 1)) =>
            lineGraphProjectedWrappedEdge hN
              (onePermutationPrefixEdge (by omega) route pExt z.1 z.2).1)
            (Fin.snoc y c, t) := by
      simpa using h
    have hzext := hsource h'
    have hpack :
        (Fin.snoc x b : Fin (n + 1) → Bool) =
          (Fin.snoc y c : Fin (n + 1) → Bool) := by
      simpa using congrArg
        (fun z : (Fin (n + 1) → Bool) × Fin (4 * (n + 1)) => z.1) hzext
    have hxy : x = y := by
      simpa [Fin.init_snoc] using congrArg Fin.init hpack
    have hbc : b = c := by
      simpa using congrArg (fun w : Fin (n + 1) → Bool => w (Fin.last n)) hpack
    have hst : s = t := by
      simpa using congrArg
        (fun z : (Fin (n + 1) → Bool) × Fin (4 * (n + 1)) => z.2) hzext
    subst y
    subst c
    subst t
    rfl
  · intro x b s hs
    exact onePermutationProjectedPrefixEdge_target hN (by omega) route pExt hroute
      (Fin.snoc x b) s hs

theorem onePermutationProjectedPrefixEdge_final_target_of_five_le {n : ℕ}
    (hN : 0 < n) (hN5 : 5 ≤ n)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (hroute : ∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
      (onePermutationTwoStageRoute route y) y =
        bitReverseWord (p y))
    (x : Fin (n + 1) → Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphProjectedWrappedEdge hN
          (onePermutationPrefixEdge (by omega) route p x
            ⟨4 * (n + 1) - 1, by omega⟩).1) =
    (lineGraphProjectedWrappedEdge hN
        ((⟨⟨4 * (n + 1), by omega⟩, boolWordToZMod2 (p x)⟩ :
          WrappedDeBruijnVertex (n + 1) (5 * n)))).1 := by
  have hbudget : 4 * (n + 1) < 5 * n := by
    calc
      4 * (n + 1) = 4 * n + 4 := by ring
      _ < 4 * n + n := by omega
      _ = 5 * n := by ring
  have hlastStage : 4 * (n + 1) - 1 < 4 * (n + 1) := by
    have hpos : 0 < 4 * (n + 1) := by positivity
    omega
  have hprefixLayer :
      (onePermutationPrefixEdge (by omega) route p x
        ⟨4 * (n + 1) - 1, hlastStage⟩).1.1.1 =
        (⟨4 * (n + 1) - 1, hlastStage⟩ : Fin (4 * (n + 1))) := by
    rfl
  have hnextStage :
        (onePermutationPrefixEdge (by omega) route p x
        ⟨4 * (n + 1) - 1, hlastStage⟩).1.1.1 + 1 < 5 * n := by
    rw [hprefixLayer]
    rw [Nat.sub_add_cancel (by omega)]
    exact hbudget
  have hprojected := lineGraphProjectedWrappedEdge_target hN (by omega)
    (onePermutationPrefixEdge (by omega) route p x
      ⟨4 * (n + 1) - 1, hlastStage⟩) hnextStage
  have hfinal := onePermutationCanonicalFinalForwardEdge_final_target
    (n := n + 1) (by omega) route p hroute x
  have hlast :
      onePermutationWrappedEdge (by omega) route p x
          ⟨4 * (n + 1) - 1, by omega⟩ =
        onePermutationCanonicalFinalForwardEdge (by omega) route x
          ⟨n + 1 - 1, by omega⟩ := by
    have hfirst : ¬ (4 * (n + 1) - 1) < n + 1 := by omega
    have hmiddle : ¬ (4 * (n + 1) - 1) < 3 * (n + 1) := by omega
    have hfinal' : 4 * (n + 1) - 1 < 4 * (n + 1) := by omega
    simp [onePermutationWrappedEdge, onePermutationCanonicalFinalForwardEdge,
      hfirst, hmiddle, hfinal', show
        4 * (n + 1) - 1 - 3 * (n + 1) = n + 1 - 1 by omega]
  have hsourceLayer :
      (onePermutationCanonicalFinalForwardEdge (by omega) route x
        ⟨n + 1 - 1, by omega⟩).1.1 =
        (⟨4 * (n + 1) - 1, by omega⟩ : Fin (5 * (n + 1))) := by
    exact (congrArg (fun e : WrappedDeBruijnEdge (n + 1) (5 * (n + 1)) => e.1.1)
      hlast).symm.trans
      (onePermutationWrappedEdge_source_layer (by omega) route p x
        ⟨4 * (n + 1) - 1, by omega⟩)
  have hsourceLayerVal :
      (onePermutationCanonicalFinalForwardEdge (by omega) route x
        ⟨n + 1 - 1, by omega⟩).1.1.1 = 4 * (n + 1) - 1 := by
    exact congrArg Fin.val hsourceLayer
  have htarget :
      wrappedDeBruijnEdgeTarget (by omega) (by omega)
          (onePermutationPrefixEdge (by omega) route p x
            ⟨4 * (n + 1) - 1, by omega⟩) =
        (⟨4 * (n + 1), by omega⟩, boolWordToZMod2 (p x)) := by
    apply Prod.ext
    · apply Fin.ext
      change (4 * (n + 1) - 1 + 1) % (5 * n) = 4 * (n + 1)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hstate := congrArg Prod.snd (hfinal)
      simp only [wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor] at hstate
      rw [hsourceLayerVal] at hstate
      simpa [hlast, onePermutationPrefixEdge, wrappedDeBruijnEdgeTarget,
        wrappedDeBruijnNeighbor, hsourceLayer] using hstate
  rw [htarget] at hprojected
  exact hprojected

theorem onePermutationProjectedPrefixEdge_final_target_eq_tail_source_of_five_le
    {n : ℕ} (hN : 0 < n) (hN5 : 5 ≤ n)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (hroute : ∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
      (onePermutationTwoStageRoute route y) y =
        bitReverseWord (p y))
    (x : Fin (n + 1) → Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphProjectedWrappedEdge hN
          (onePermutationPrefixEdge (by omega) route p x
            ⟨4 * (n + 1) - 1, by omega⟩).1) =
      (lineGraphTwoPermutationTailEdge hN hN5 p x
        ⟨0, by omega⟩).1 := by
  simpa [lineGraphTwoPermutationTailEdge] using
    onePermutationProjectedPrefixEdge_final_target_of_five_le
      hN hN5 route p hroute x

theorem onePermutationProjectedPrefixEdge_final_target_of_four {n : ℕ}
    (hN : 0 < n) (hN4 : n = 4)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (hroute : ∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
      (onePermutationTwoStageRoute route y) y =
        bitReverseWord (p y))
    (x : Fin (n + 1) → Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphProjectedWrappedEdge hN
          (onePermutationPrefixEdge (by omega) route p x
            ⟨4 * (n + 1) - 1, by omega⟩).1) =
      (⟨0, by omega⟩,
        lineGraphWrappedState hN 0
          (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n)
            (boolWordToZMod2 (p x)))) := by
  let s : Fin (4 * (n + 1)) := ⟨4 * (n + 1) - 1, by omega⟩
  let e : WrappedDeBruijnEdge (n + 1) (5 * (n + 1)) :=
    onePermutationWrappedEdge (by omega) route p x
      ⟨4 * (n + 1) - 1, by omega⟩
  let w : ZMod (n + 1) → ZMod 2 :=
    deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n - 1) e.1.2
  have hproject :
      lineGraphProjectedWrappedEdge hN
          (onePermutationPrefixEdge (by omega) route p x s).1 =
        lineGraphWrappedEdge hN
          (⟨5 * n - 1, by omega⟩ : Fin (5 * n)) w := by
    simp [lineGraphProjectedWrappedEdge, onePermutationPrefixEdge, e, s, w,
      hN4]
  have hExtPos : 0 < 5 * (n + 1) := by positivity
  have hStageLt : 4 * (n + 1) - 1 < 5 * (n + 1) := by omega
  have hStageNext : 4 * (n + 1) - 1 + 1 < 5 * (n + 1) := by omega
  have hnatural := onePermutationWrappedEdge_target
    (n := n + 1) (by omega) route p hroute x
      ⟨4 * (n + 1) - 1, hStageLt⟩ hStageNext
  have hnatural' :
      wrappedDeBruijnEdgeTarget (by omega) (by omega) e =
        (⟨4 * (n + 1), by omega⟩,
          boolWordToZMod2 (p x)) := by
    simpa [e, onePermutationWrappedEdge, onePermutationTailForwardEdge,
      hN4,
      show ¬ 4 * (n + 1) < n + 1 by omega,
      show ¬ 4 * (n + 1) < 3 * (n + 1) by omega,
      show ¬ 4 * (n + 1) < 4 * (n + 1) by omega,
      show 4 * (n + 1) - 4 * (n + 1) = 0 by omega] using hnatural
  have hEdgeLayerExt : e.1.1.1 = 4 * (n + 1) - 1 := by
    have hlayer := onePermutationWrappedEdge_source_layer
      (n := n + 1) (by omega) route p x
        ⟨4 * (n + 1) - 1, hStageLt⟩
    simpa [e] using congrArg Fin.val hlayer
  have hEdgeNext : e.1.1.1 + 1 < 5 * (n + 1) := by
    rw [hEdgeLayerExt]
    exact hStageNext
  have hEdgeLayer : e.1.1.1 = 5 * n - 1 := by
    rw [hEdgeLayerExt]
    omega
  have htransport := wrappedVertexToLayeredDeBruijn_neighbor
    (Nat.succ_pos n) hExtPos e hEdgeNext
  have hnext :
      ordinaryDeBruijnNeighbor e.2 w =
        deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n)
          (boolWordToZMod2 (p x)) := by
    have hstate := congrArg Prod.snd htransport
    simp only [wrappedVertexToLayeredDeBruijn] at hstate
    rw [hnatural'] at hstate
    rw [hEdgeLayer] at hstate
    simpa [w, hN4] using hstate.symm
  have hwrap := lineGraphProjectedFinalWrap_target_branch hN w e.2
  rw [hproject]
  simpa [hnext] using hwrap

theorem lineGraphTwoPermutationPrefixFinal_target_of_four {n : ℕ}
    (hN : 0 < n) (hN4 : n = 4)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p q : (Fin n → Bool) ≃ (Fin n → Bool))
    (hroute : ∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
      (onePermutationTwoStageRoute route y) y =
        bitReverseWord
          (lineGraphTwoPermutationEndpointLift p q y))
    (x : Fin n → Bool) (b : Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphProjectedWrappedEdge hN
          (onePermutationPrefixEdge (by omega) route
            (lineGraphTwoPermutationEndpointLift p q)
            (Fin.snoc x b) ⟨4 * (n + 1) - 1, by omega⟩).1) =
      (⟨0, by omega⟩,
        boolWordToZMod2 (if b then q x else p x)) := by
  have htarget := onePermutationProjectedPrefixEdge_final_target_of_four
    hN hN4 route (lineGraphTwoPermutationEndpointLift p q) hroute
    (Fin.snoc x b)
  have hstate := lineGraphTwoPermutationEndpointLift_state_at_wrap hN p q x b
  rw [hstate] at htarget
  exact htarget

/-- The `s`-th edge (`s < 5n`) of the two-permutation route of packet `(x, b)` in the `n`-bit
wrapped graph, for `n ≥ 5`: the projected one-permutation edge for `s < 4(n + 1)`, and a tail edge
after that. -/
noncomputable def lineGraphTwoPermutationFullEdge {n : ℕ}
    (hN : 0 < n) (hN5 : 5 ≤ n)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (x : Fin n → Bool) (b : Bool) (s : Fin (5 * n)) :
    WrappedDeBruijnEdge n (5 * n) :=
  if hs : s.1 < 4 * (n + 1) then
    lineGraphProjectedWrappedEdge hN
      (onePermutationPrefixEdge (by omega) route p (Fin.snoc x b)
        ⟨s.1, by omega⟩).1
  else
    lineGraphTwoPermutationTailEdge hN hN5 p (Fin.snoc x b)
      ⟨s.1 - 4 * (n + 1), by omega⟩

theorem lineGraphTwoPermutationFullEdge_target {n : ℕ}
    (hN : 0 < n) (hN5 : 5 ≤ n)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (hroute : ∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
      (onePermutationTwoStageRoute route y) y =
        bitReverseWord (p y))
    (x : Fin n → Bool) (b : Bool) (s : Fin (5 * n))
    (hs : s.1 + 1 < 5 * n) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphTwoPermutationFullEdge hN hN5 route p x b s) =
      (lineGraphTwoPermutationFullEdge hN hN5 route p x b
        ⟨s.1 + 1, by omega⟩).1 := by
  have hn4 : 4 ≤ n := by omega
  have hsub : n - 4 + 4 = n := Nat.sub_add_cancel hn4
  by_cases hprefix : s.1 < 4 * (n + 1)
  · by_cases hprefix_next : s.1 + 1 < 4 * (n + 1)
    · let sPrefix : Fin (4 * (n + 1)) := ⟨s.1, hprefix⟩
      have htarget := onePermutationProjectedPrefixEdge_target hN (by omega)
        route p hroute (Fin.snoc x b) sPrefix (by simpa [sPrefix] using hprefix_next)
      simpa [lineGraphTwoPermutationFullEdge, hprefix, hprefix_next, sPrefix] using
        htarget
    · have hlast : s.1 = 4 * (n + 1) - 1 := by omega
      have hnext_neg : ¬ 4 * (n + 1) - 1 + 1 < 4 * (n + 1) := by omega
      have htarget :=
        onePermutationProjectedPrefixEdge_final_target_eq_tail_source_of_five_le
          hN hN5 route p hroute (Fin.snoc x b)
      simpa [lineGraphTwoPermutationFullEdge, hprefix, hprefix_next, hlast,
        hnext_neg, hsub] using htarget
  · have htail : s.1 - 4 * (n + 1) < n - 4 := by omega
    let k : Fin (n - 4) := ⟨s.1 - 4 * (n + 1), htail⟩
    have hk0 : s.1 - 4 * (n + 1) + 1 < n - 4 := by omega
    have hk : k.1 + 1 < n - 4 := by simpa [k] using hk0
    have hnext_tail : ¬ s.1 + 1 < 4 * (n + 1) := by omega
    have hshift : s.1 + 1 - 4 * (n + 1) =
        (s.1 - 4 * (n + 1)) + 1 := by omega
    have htarget := lineGraphTwoPermutationTailEdge_target hN hN5 p
      (Fin.snoc x b) k hk
    simpa [lineGraphTwoPermutationFullEdge, hprefix, hnext_tail, k, hsub,
      hshift] using htarget

theorem lineGraphTwoPermutationFullEdge_injective_of_prefix {n : ℕ}
    (hN : 0 < n) (hN5 : 5 ≤ n)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (hprefix : Function.Injective
      (fun z : ((Fin n → Bool) × Bool) × Fin (4 * (n + 1)) =>
        lineGraphProjectedWrappedEdge hN
          (onePermutationPrefixEdge (by omega) route p
            (Fin.snoc z.1.1 z.1.2) z.2).1)) :
    Function.Injective (fun z : ((Fin n → Bool) × Bool) × Fin (5 * n) =>
      lineGraphTwoPermutationFullEdge hN hN5 route p z.1.1 z.1.2 z.2) := by
  have hn4 : 4 ≤ n := by omega
  have hsub : n - 4 + 4 = n := Nat.sub_add_cancel hn4
  rintro ⟨⟨x, b⟩, s⟩ ⟨⟨y, c⟩, t⟩ h
  by_cases hs : s.1 < 4 * (n + 1)
  · by_cases ht : t.1 < 4 * (n + 1)
    · let sPrefix : Fin (4 * (n + 1)) := ⟨s.1, hs⟩
      let tPrefix : Fin (4 * (n + 1)) := ⟨t.1, ht⟩
      have hpre :
          lineGraphProjectedWrappedEdge hN
              (onePermutationPrefixEdge (by omega) route p
                (Fin.snoc x b) sPrefix).1 =
            lineGraphProjectedWrappedEdge hN
              (onePermutationPrefixEdge (by omega) route p
                (Fin.snoc y c) tPrefix).1 := by
        simpa [lineGraphTwoPermutationFullEdge, hs, ht, sPrefix, tPrefix] using h
      have hpack : ((x, b), sPrefix) = ((y, c), tPrefix) := by
        apply hprefix
        simpa using hpre
      have hxb : (x, b) = (y, c) := congrArg Prod.fst hpack
      have hst : sPrefix = tPrefix := congrArg Prod.snd hpack
      apply Prod.ext hxb
      apply Fin.ext
      simpa [sPrefix, tPrefix] using congrArg Fin.val hst
    · have htK : 4 * (n + 1) ≤ t.1 := by omega
      have hbad : s.1 = 4 * (n + 1) + (t.1 - 4 * (n + 1)) := by
        have hlayer := congrArg
          (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1.1) h
        simpa [lineGraphTwoPermutationFullEdge, hs, ht,
          onePermutationPrefixEdge,
          lineGraphTwoPermutationTailEdge, lineGraphProjectedWrappedEdge,
          lineGraphWrappedEdge] using hlayer
      omega
  · by_cases ht : t.1 < 4 * (n + 1)
    · have hsK : 4 * (n + 1) ≤ s.1 := by omega
      have hbad : 4 * (n + 1) + (s.1 - 4 * (n + 1)) = t.1 := by
        have hlayer := congrArg
          (fun e : WrappedDeBruijnEdge n (5 * n) => e.1.1.1) h
        simpa [lineGraphTwoPermutationFullEdge, hs, ht,
          onePermutationPrefixEdge,
          lineGraphTwoPermutationTailEdge, lineGraphProjectedWrappedEdge,
          lineGraphWrappedEdge] using hlayer
      omega
    · have hsK : 4 * (n + 1) ≤ s.1 := by omega
      have htK : 4 * (n + 1) ≤ t.1 := by omega
      have hk : s.1 - 4 * (n + 1) < n - 4 := by omega
      have hl : t.1 - 4 * (n + 1) < n - 4 := by omega
      let k : Fin (n - 4) := ⟨s.1 - 4 * (n + 1), hk⟩
      let l : Fin (n - 4) := ⟨t.1 - 4 * (n + 1), hl⟩
      have htail :
          lineGraphTwoPermutationTailEdge hN hN5 p (Fin.snoc x b) k =
            lineGraphTwoPermutationTailEdge hN hN5 p (Fin.snoc y c) l := by
        simpa [lineGraphTwoPermutationFullEdge, hs, ht, k, l] using h
      have hpack := lineGraphTwoPermutationTailEdge_injective hN hN5 p
        (show (fun z : (Fin (n + 1) → Bool) × Fin (n - 4) =>
            lineGraphTwoPermutationTailEdge hN hN5 p z.1 z.2)
            (Fin.snoc x b, k) =
          (fun z : (Fin (n + 1) → Bool) × Fin (n - 4) =>
            lineGraphTwoPermutationTailEdge hN hN5 p z.1 z.2)
            (Fin.snoc y c, l) from htail)
      have hsnoc : (Fin.snoc x b : Fin (n + 1) → Bool) =
          (Fin.snoc y c : Fin (n + 1) → Bool) := by
        simpa using congrArg
          (fun z : (Fin (n + 1) → Bool) × Fin (n - 4) => z.1) hpack
      have hsnoc' := Fin.snoc_injective2 hsnoc
      have hxy : x = y := hsnoc'.1
      have hbc : b = c := hsnoc'.2
      have hkl : k = l := congrArg
        (fun z : (Fin (n + 1) → Bool) × Fin (n - 4) => z.2) hpack
      have hst : s.1 = t.1 := by
        have hkl_val := congrArg Fin.val hkl
        simp only [k, l] at hkl_val
        omega
      exact Prod.ext (Prod.ext hxy hbc) (Fin.ext hst)

theorem lineGraphTwoPermutationFullEdge_final_target {n : ℕ}
    (hN : 0 < n) (hN5 : 5 ≤ n)
    (route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool))
    (p q : (Fin n → Bool) ≃ (Fin n → Bool))
    (x : Fin n → Bool) (b : Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphTwoPermutationFullEdge hN hN5 route
          (lineGraphTwoPermutationEndpointLift p q) x b
          ⟨5 * n - 1, by omega⟩) =
      (⟨0, by omega⟩,
        boolWordToZMod2 (if b then q x else p x)) := by
  have hnext : ¬ (5 * n - 1 : ℕ) < 4 * (n + 1) := by omega
  have hindex : 5 * n - 1 - 4 * (n + 1) = n - 5 := by omega
  simpa [lineGraphTwoPermutationFullEdge, hnext, hindex] using
    lineGraphTwoPermutationTailEdge_final_target hN hN5 p q x b

/-- Two-permutation routing for `n ≥ 5`: for permutations `p`, `q` of `n`-bit words there is a
route such that the edges `lineGraphTwoPermutationFullEdge` of the packets `(x, b)` are pairwise
distinct, form walks, and end, after the wrap from the last layer, at `(0, p x)` for `b = false`
and `(0, q x)` for `b = true`. -/
theorem exists_lineGraphTwoPermutationFullRoute {n : ℕ}
    (hN : 0 < n) (hN5 : 5 ≤ n)
    (p q : (Fin n → Bool) ≃ (Fin n → Bool)) :
    ∃ route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool),
      (∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
        (onePermutationTwoStageRoute route y) y =
          bitReverseWord
            (lineGraphTwoPermutationEndpointLift p q y)) ∧
      Function.Injective (fun z : ((Fin n → Bool) × Bool) × Fin (5 * n) =>
        lineGraphTwoPermutationFullEdge hN hN5 route
          (lineGraphTwoPermutationEndpointLift p q)
          z.1.1 z.1.2 z.2) ∧
      (∀ (x : Fin n → Bool) (b : Bool) (s : Fin (5 * n))
          (hs : s.1 + 1 < 5 * n),
        wrappedDeBruijnEdgeTarget hN (by omega)
          (lineGraphTwoPermutationFullEdge hN hN5 route
            (lineGraphTwoPermutationEndpointLift p q) x b s) =
          (lineGraphTwoPermutationFullEdge hN hN5 route
            (lineGraphTwoPermutationEndpointLift p q) x b
            ⟨s.1 + 1, by omega⟩).1) ∧
      (∀ (x : Fin n → Bool) (b : Bool),
        wrappedDeBruijnEdgeTarget hN (by omega)
          (lineGraphTwoPermutationFullEdge hN hN5 route
            (lineGraphTwoPermutationEndpointLift p q) x b
            ⟨5 * n - 1, by omega⟩) =
          (⟨0, by omega⟩,
            boolWordToZMod2 (if b then q x else p x))) := by
  obtain ⟨route, hroute, hprefix, hstrict⟩ :=
    exists_lineGraphTwoPermutationFourForwardPrefix hN (by omega) p q
  refine ⟨route, hroute, ?_, ?_, ?_⟩
  · exact lineGraphTwoPermutationFullEdge_injective_of_prefix hN hN5 route
      (lineGraphTwoPermutationEndpointLift p q) hprefix
  · intro x b s hs
    exact lineGraphTwoPermutationFullEdge_target hN hN5 route
      (lineGraphTwoPermutationEndpointLift p q) hroute x b s hs
  · intro x b
    exact lineGraphTwoPermutationFullEdge_final_target hN hN5 route p q x b

/-- Two-permutation routing for `n = 4`, where the `4(n + 1) = 5n` projected one-permutation
edges fill all layers: the same conclusions as `exists_lineGraphTwoPermutationFullRoute`. -/
theorem exists_lineGraphTwoPermutationFourRoute {n : ℕ}
    (hN : 0 < n) (hN4 : n = 4)
    (p q : (Fin n → Bool) ≃ (Fin n → Bool)) :
    ∃ route : (Fin (n + 1) → Bool) → (Fin (2 * (n + 1) - 1) → Bool),
      (∀ y, benesTwoStageWalk (by omega) (2 * (n + 1)) (by omega)
        (onePermutationTwoStageRoute route y) y =
          bitReverseWord
            (lineGraphTwoPermutationEndpointLift p q y)) ∧
      Function.Injective (fun z : ((Fin n → Bool) × Bool) × Fin (5 * n) =>
        lineGraphProjectedWrappedEdge hN
          (onePermutationPrefixEdge (by omega) route
            (lineGraphTwoPermutationEndpointLift p q)
            (Fin.snoc z.1.1 z.1.2) ⟨z.2.1, by omega⟩).1) ∧
      (∀ (x : Fin n → Bool) (b : Bool) (s : Fin (5 * n))
          (hs : s.1 + 1 < 5 * n),
        wrappedDeBruijnEdgeTarget hN (by omega)
          (lineGraphProjectedWrappedEdge hN
            (onePermutationPrefixEdge (by omega) route
              (lineGraphTwoPermutationEndpointLift p q)
              (Fin.snoc x b) ⟨s.1, by omega⟩).1) =
          (lineGraphProjectedWrappedEdge hN
            (onePermutationPrefixEdge (by omega) route
              (lineGraphTwoPermutationEndpointLift p q)
              (Fin.snoc x b) ⟨s.1 + 1, by omega⟩).1).1) ∧
      (∀ (x : Fin n → Bool) (b : Bool),
        wrappedDeBruijnEdgeTarget hN (by omega)
          (lineGraphProjectedWrappedEdge hN
            (onePermutationPrefixEdge (by omega) route
              (lineGraphTwoPermutationEndpointLift p q)
              (Fin.snoc x b) ⟨5 * n - 1, by omega⟩).1) =
          (⟨0, by omega⟩,
            boolWordToZMod2 (if b then q x else p x))) := by
  obtain ⟨route, hroute, hprefix, hstrict⟩ :=
    exists_lineGraphTwoPermutationFourForwardPrefix hN (by omega) p q
  refine ⟨route, hroute, ?_, ?_, ?_⟩
  · intro z z' h
    let s : Fin (4 * (n + 1)) := ⟨z.2.1, by omega⟩
    let t : Fin (4 * (n + 1)) := ⟨z'.2.1, by omega⟩
    have hprefix' :
        lineGraphProjectedWrappedEdge hN
            (onePermutationPrefixEdge (by omega) route
              (lineGraphTwoPermutationEndpointLift p q)
              (Fin.snoc z.1.1 z.1.2) s).1 =
          lineGraphProjectedWrappedEdge hN
            (onePermutationPrefixEdge (by omega) route
              (lineGraphTwoPermutationEndpointLift p q)
              (Fin.snoc z'.1.1 z'.1.2) t).1 := by
      simpa [s, t] using h
    have hpack : (z.1, s) = (z'.1, t) := by
      apply hprefix
      simpa using hprefix'
    have hpacket : z.1 = z'.1 := congrArg
      (fun u : ((Fin n → Bool) × Bool) × Fin (4 * (n + 1)) => u.1) hpack
    have hstage : s = t := congrArg
      (fun u : ((Fin n → Bool) × Bool) × Fin (4 * (n + 1)) => u.2) hpack
    have hslot : z.2 = z'.2 := by
      apply Fin.ext
      simpa [s, t] using congrArg Fin.val hstage
    exact Prod.ext hpacket hslot
  · intro x b s hs
    have hs' : s.1 + 1 < 4 * (n + 1) := by simpa [hN4] using hs
    have hstrict' := hstrict x b ⟨s.1, by omega⟩ hs'
    simpa [hN4] using hstrict'
  · intro x b
    have hfinal := lineGraphTwoPermutationPrefixFinal_target_of_four hN hN4 route
      p q hroute x b
    simpa [hN4] using hfinal

end

end
end PCP.BGHSV04
