import PCP.BGHSV04.Fanout.Route
import PCP.BGHSV04.Routing.Switch

/-!
# Switch settings for the fan-out route in dimension at least five

For `RouteDimension C ≥ 5`, the two-permutation line-graph route on the wrapped de Bruijn graph
(`powerTwoFanoutFullEdge`) induces a switch setting at every vertex (`powerTwoFanoutSwitch`).
`exists_powerTwoFanoutSwitch_full` specializes this to the padded incidence carrier of the
circuit: the routing demand, injective and consecutively linked route paths, bijective switches,
and the transition law saying that each switch maps the incoming edge of a path to its outgoing
edge.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutRoute

open Classical

open PCP.BGHSV04
open FanoutPadding
open FanoutCircuit

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- The `s`-th edge of the route path starting at word `a` with bit `b`, in the wrapped de Bruijn
graph of dimension `RouteDimension C` with `5 * RouteDimension C` layers: the two-permutation
line-graph route for the endpoint lift of `p` and `q`. -/
noncomputable def powerTwoFanoutFullEdge (hN : 5 ≤ RouteDimension C)
    (route : (Fin (RouteDimension C + 1) → Bool) →
      (Fin (2 * (RouteDimension C + 1) - 1) → Bool))
    (p q : PowerWord C ≃ PowerWord C)
    (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)) :
    WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
  lineGraphTwoPermutationFullEdge (by omega) hN route
    (lineGraphTwoPermutationEndpointLift p q) a b s

/-- The switch setting at layer `i` and vertex `v` induced by the route paths
`powerTwoFanoutFullEdge` (`wrappedRouteSwitch`). -/
noncomputable def powerTwoFanoutSwitch (hN : 5 ≤ RouteDimension C)
    (route : (Fin (RouteDimension C + 1) → Bool) →
      (Fin (2 * (RouteDimension C + 1) - 1) → Bool))
    (p q : PowerWord C ≃ PowerWord C) :
    Fin (5 * RouteDimension C) → (Fin (RouteDimension C) → ZMod 2) → Bool → Bool :=
  fun i v b => wrappedRouteSwitch (P := PowerWord C × Bool)
    (E := fun z s => powerTwoFanoutFullEdge C hN route p q z.1 z.2 s)
    (by omega) (by omega) i v b

lemma powerTwoFanoutFullEdge_source_layer (hN : 5 ≤ RouteDimension C)
    (route : (Fin (RouteDimension C + 1) → Bool) →
      (Fin (2 * (RouteDimension C + 1) - 1) → Bool))
    (p q : PowerWord C ≃ PowerWord C)
    (a : PowerWord C) (b : Bool) (s : Fin (5 * RouteDimension C)) :
    (powerTwoFanoutFullEdge C hN route p q a b s).1.1 = s := by
  by_cases hs : s.1 < 4 * (RouteDimension C + 1)
  · simp [powerTwoFanoutFullEdge, lineGraphTwoPermutationFullEdge, hs,
      lineGraphProjectedWrappedEdge, lineGraphWrappedEdge, onePermutationPrefixEdge]
  · simp [powerTwoFanoutFullEdge, lineGraphTwoPermutationFullEdge, hs,
      lineGraphTwoPermutationTailEdge, lineGraphProjectedWrappedEdge,
      lineGraphWrappedEdge]
    apply Fin.ext
    change 4 * (RouteDimension C + 1) +
      (s.1 - 4 * (RouteDimension C + 1)) = s.1
    omega

lemma wrappedDeBruijnNeighbor_injective_of_branch
    {N l : ℕ} (hN : 0 < N) (hl : 0 < l) (i : Fin l) (b : Bool) :
    Function.Injective (fun v : Fin N → ZMod 2 =>
      wrappedDeBruijnNeighbor hN hl i b v) := by
  intro v w h
  cases b with
    | false => exact congrArg Prod.snd h
    | true =>
        funext q
        let c : Fin N := ⟨i.1 % N, Nat.mod_lt _ hN⟩
        by_cases hq : q = c
        · subst q
          have hq' := congrFun (congrArg Prod.snd h) c
          simp [wrappedDeBruijnNeighbor, wrappedDeBruijnNeighborOne, c] at hq'
          simpa [c] using hq'
        · have hq' := congrFun (congrArg Prod.snd h) q
          simp [wrappedDeBruijnNeighbor, wrappedDeBruijnNeighborOne, c, hq] at hq'
          exact hq'

/-- For `RouteDimension C ≥ 5` there are permutations `p`, `q` of `PowerWord C` realizing the
two-permutation routing demand of the padded incidence carrier, a route, and switch settings such
that the route paths are injective, consecutively linked, end at `p a` or `q a` according to
their bit, and every switch is a bijection mapping each path's incoming edge to its outgoing
edge. -/
theorem exists_powerTwoFanoutSwitch_full
    (hN : 5 ≤ RouteDimension C) :
    ∃ p q : PowerWord C ≃ PowerWord C,
      ∃ slot : PowerWord C → Fin 2 → PowerIncidence C,
        (∀ a j, powerSource C (slot a j) =
            (powerNodeWordEquiv C).symm a) ∧
          Function.Injective (fun z : PowerWord C × Fin 2 => slot z.1 z.2) ∧
          ∃ branch : PowerWord C → Fin 2,
            (∀ a, powerTarget C (slot a (branch a)) =
                (powerNodeWordEquiv C).symm (p a)) ∧
              (∀ a, powerTarget C
                  (slot a (routingDemandOtherBranch (branch a))) =
                (powerNodeWordEquiv C).symm (q a)) ∧
                ∃ route : (Fin (RouteDimension C + 1) → Bool) →
                    (Fin (2 * (RouteDimension C + 1) - 1) → Bool),
                  ∃ switch : Fin (5 * RouteDimension C) →
                      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool,
                    (∀ y, benesTwoStageWalk (by omega)
                      (2 * (RouteDimension C + 1)) (by omega)
                      (onePermutationTwoStageRoute route y) y =
                        bitReverseWord
                          (lineGraphTwoPermutationEndpointLift
                            (n := RouteDimension C) p q y)) ∧
                      Function.Injective (fun z :
                          ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
                        powerTwoFanoutFullEdge C hN route p q
                          z.1.1 z.1.2 z.2) ∧
                      (∀ (x : PowerWord C) (b : Bool)
                          (s : Fin (5 * RouteDimension C))
                          (hs : s.1 + 1 < 5 * RouteDimension C),
                        wrappedDeBruijnEdgeTarget (by omega) (by omega)
                          (powerTwoFanoutFullEdge C hN route p q x b s) =
                          (powerTwoFanoutFullEdge C hN route p q x b
                            ⟨s.1 + 1, by omega⟩).1) ∧
                      (∀ (x : PowerWord C) (b : Bool),
                        wrappedDeBruijnEdgeTarget (by omega) (by omega)
                          (powerTwoFanoutFullEdge C hN route p q x b
                            ⟨5 * RouteDimension C - 1, by omega⟩) =
                          (⟨0, by omega⟩,
                            boolWordToZMod2 (if b then q x else p x))) ∧
                      (∀ i v, Function.Bijective (switch i v)) ∧
                      (∀ (x : PowerWord C) (b : Bool)
                          (i : Fin (5 * RouteDimension C)) (hi : 0 < i.1),
                        switch i
                            (powerTwoFanoutFullEdge C hN route p q x b i).1.2
                            (powerTwoFanoutFullEdge C hN route p q x b
                              ⟨i.1 - 1, by omega⟩).2 =
                          (powerTwoFanoutFullEdge C hN route p q x b i).2) := by
  obtain ⟨p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch,
      route, hroute, hdisj, hstep, hfinal⟩ :=
    exists_powerTwoFanoutRoute_full C hN
  let E : (PowerWord C × Bool) → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge (RouteDimension C) (5 * RouteDimension C) :=
    fun z s => powerTwoFanoutFullEdge C hN route p q z.1 z.2 s
  let switch : Fin (5 * RouteDimension C) →
      (Fin (RouteDimension C) → ZMod 2) → Bool → Bool :=
    fun i v b => wrappedRouteSwitch (P := PowerWord C × Bool)
      (E := E) (by omega) (by omega) i v b
  refine ⟨p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch, route, switch,
    hroute, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [E, powerTwoFanoutFullEdge] using hdisj
  · intro x b s hs
    simpa [E, powerTwoFanoutFullEdge] using hstep x b s hs
  · intro x b
    simpa [E, powerTwoFanoutFullEdge] using hfinal x b
  · intro i v
    exact wrappedRouteSwitch_bijective E
      (by simpa [E, powerTwoFanoutFullEdge] using hdisj)
      (by omega) (by omega) (by
        intro z s hs
        simpa [E, powerTwoFanoutFullEdge] using hstep z.1 z.2 s hs) i v
  · intro x b i hi
    let prev : Fin (5 * RouteDimension C) := ⟨i.1 - 1, by omega⟩
    let v : (Fin (RouteDimension C) → ZMod 2) :=
      (E (x, b) i).1.2
    let incoming : Bool := (E (x, b) prev).2
    have hprev : prev.1 + 1 < 5 * RouteDimension C := by
      dsimp [prev]
      omega
    have htarget := hstep x b prev hprev
    have hsource : (E (x, b) i).1 = (i, v) := by
      apply Prod.ext
      · rw [powerTwoFanoutFullEdge_source_layer]
      · rfl
    have hprevSource : (E (x, b) prev).1.1 = prev := by
      rw [powerTwoFanoutFullEdge_source_layer]
    have hprevLayer : prev = wrappedRoutePredecessorStep i hi := by
      apply Fin.ext
      dsimp [prev, wrappedRoutePredecessorStep]
    have hpred : wrappedRoutePredecessorStep i hi =
        wrappedDeBruijnLayerPredecessor (by omega) i := by
      apply Fin.ext
      simp [wrappedRoutePredecessorStep, wrappedDeBruijnLayerPredecessor]
      omega
    have hpredSource :
        (E (x, b) (wrappedDeBruijnLayerPredecessor (by omega) i)).1.1 =
          wrappedDeBruijnLayerPredecessor (by omega) i := by
      rw [powerTwoFanoutFullEdge_source_layer]
    have hnext : (⟨prev.1 + 1, hprev⟩ : Fin (5 * RouteDimension C)) = i := by
      apply Fin.ext
      dsimp [prev]
      omega
    have htargetE :
        wrappedDeBruijnEdgeTarget (by omega) (by omega) (E (x, b) prev) = (i, v) := by
      have htarget' :
          wrappedDeBruijnEdgeTarget (by omega) (by omega) (E (x, b) prev) =
            (E (x, b) ⟨prev.1 + 1, hprev⟩).1 := by
        simpa [E, powerTwoFanoutFullEdge] using htarget
      rw [htarget', hnext]
      exact hsource
    have hincoming : E (x, b) prev =
        wrappedDeBruijnIncomingEdge (by omega) (by omega) i
          v incoming := by
      apply Prod.ext
      · apply Prod.ext
        · apply Fin.ext
          have hlayer : (E (x, b) prev).1.1 =
              (wrappedDeBruijnIncomingEdge (by omega) (by omega) i v incoming).1.1 := by
            rw [hprevSource, hprevLayer]
            exact hpred
          exact congrArg Fin.val hlayer
        · apply (wrappedDeBruijnNeighbor_injective_of_branch
            (by omega) (by omega) (wrappedRoutePredecessorStep i hi) incoming)
          have htargetIncoming := wrappedDeBruijnIncomingEdge_target
            (by omega) (by omega) i v incoming
          have hEqTargets :
              wrappedDeBruijnEdgeTarget (by omega) (by omega) (E (x, b) prev) =
                wrappedDeBruijnEdgeTarget (by omega) (by omega)
                  (wrappedDeBruijnIncomingEdge (by omega) (by omega) i v incoming) :=
            htargetE.trans htargetIncoming.symm
          simpa [wrappedDeBruijnEdgeTarget, wrappedDeBruijnIncomingEdge,
            wrappedDeBruijnIncomingVertex, hprevSource, hpredSource,
            hprevLayer, hpred, incoming] using
            hEqTargets
      · rfl
    have htransition := wrappedRouteSwitch_route_transition E
      (by simpa [E, powerTwoFanoutFullEdge] using hdisj) (by omega) (by omega)
      (by
        intro z s hs
        simpa [E, powerTwoFanoutFullEdge] using hstep z.1 z.2 s hs) i hi
      v incoming (x, b) hincoming
    simpa [switch, E, prev, v, incoming] using htransition.2

end FanoutRoute
end PCP.BGHSV04.TwoIndex
