import PCP.BGHSV04.Fanout.Switch
import PCP.BGHSV04.Fanout.SmallRoute

/-!
# Switch settings for small route dimension

When `RouteDimension C ≤ 4`, the routing is done on the 4-bit wrapped de Bruijn network with
`20 = 5 · 4` layers, after padding the words `PowerWord C` with dummy vertices to the 16-element
type `FourWordCarrier C`. This file proves the switch realization in that case
(`exists_powerTwoFanoutSwitch_padded_four`), by the same argument as
`exists_powerTwoFanoutSwitch_full` for `RouteDimension C ≥ 5`: the route paths of
`exists_powerTwoFanoutRoute_padded_four`, with their padded labels, determine Boolean switches on
every layer.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutRoute

open Classical

open PCP.BGHSV04
open FanoutPadding
open FanoutCircuit

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- The case `RouteDimension C ≤ 4` of `exists_powerTwoFanoutSwitch_full`: there are permutations
`p`, `q` of `PowerWord C` realizing the two-permutation routing demand, a route on the 20-layer
4-bit wrapped de Bruijn network indexed by the padded words `FourWordCarrier C`, and switch
settings, such that the route paths are injective, start at their word, are consecutively linked,
end at the image of their word under `p` or `q` according to their bit (extended to the dummy
words by `fourWordCarrierExtend`), and every switch is a bijection mapping each path's incoming
edge to its outgoing edge. -/
theorem exists_powerTwoFanoutSwitch_padded_four
    (hNle : RouteDimension C ≤ 4) :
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
                ∃ edge : FourWordCarrier C → Bool → Fin 20 →
                    WrappedDeBruijnEdge 4 20,
                  ∃ switch : Fin 20 → (Fin 4 → ZMod 2) → Bool → Bool,
                    Function.Injective (fun z :
                        ((FourWordCarrier C × Bool) × Fin 20) =>
                      edge z.1.1 z.1.2 z.2) ∧
                    (∀ (a : FourWordCarrier C) (b : Bool) (s : Fin 20),
                      (edge a b s).1.1 = s) ∧
                    (∀ (a : FourWordCarrier C) (b : Bool),
                      (edge a b 0).1.2 =
                        boolWordToZMod2 (fourWordCarrierEquiv C hNle a)) ∧
                    (∀ (a : FourWordCarrier C) (b : Bool)
                        (s : Fin 20) (hs : s.1 + 1 < 20),
                      wrappedDeBruijnEdgeTarget (by decide) (by decide)
                        (edge a b s) =
                        (edge a b ⟨s.1 + 1, by omega⟩).1) ∧
                    (∀ (a : PowerWord C) (b : Bool),
                      wrappedDeBruijnEdgeTarget (by decide) (by decide)
                        (edge (Sum.inl a) b ⟨19, by decide⟩) =
                        (⟨0, by decide⟩,
                          boolWordToZMod2
                              (fourWordCarrierEquiv C hNle
                              (Sum.inl (if b then q a else p a))))) ∧
                    (∀ (a : FourWordCarrier C) (b : Bool),
                      wrappedDeBruijnEdgeTarget (by decide) (by decide)
                        (edge a b ⟨19, by decide⟩) =
                        (⟨0, by decide⟩,
                          boolWordToZMod2
                            (fourWordCarrierEquiv C hNle
                              (fourWordCarrierExtend C
                                (if b then q else p) a)))) ∧
                    (∀ i v, Function.Bijective (switch i v)) ∧
                    (∀ (a : FourWordCarrier C) (b : Bool)
                        (i : Fin 20) (hi : 0 < i.1),
                      switch i
                          (edge a b i).1.2
                          (edge a b ⟨i.1 - 1, by omega⟩).2 =
                        (edge a b i).2) := by
  obtain ⟨p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch,
      edge, hdisj, hsource, hzeroSource, hstep, hfinal, _hfinalAll⟩ :=
    exists_powerTwoFanoutRoute_padded_four C hNle
  let E : (FourWordCarrier C × Bool) → Fin 20 → WrappedDeBruijnEdge 4 20 :=
    fun z s => edge z.1 z.2 s
  let switch : Fin 20 → (Fin 4 → ZMod 2) → Bool → Bool :=
    fun i v b => wrappedRouteSwitch (P := FourWordCarrier C × Bool)
      (E := E) (by decide) (by decide) i v b
  refine ⟨p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch, edge, switch,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [E] using hdisj
  · simpa [E] using hsource
  · intro a b
    simpa [E] using hzeroSource a b
  · intro a b s hs
    simpa [E] using hstep a b s hs
  · intro a b
    simpa [E] using hfinal a b
  · intro a b
    simpa [E] using _hfinalAll a b
  · intro i v
    exact wrappedRouteSwitch_bijective E
      (by simpa [E] using hdisj)
      (by decide) (by decide) (by
        intro z s hs
        simpa [E] using hstep z.1 z.2 s hs) i v
  · intro a b i hi
    let prev : Fin 20 := ⟨i.1 - 1, by omega⟩
    let v : (Fin 4 → ZMod 2) := (E (a, b) i).1.2
    let incoming : Bool := (E (a, b) prev).2
    have hprev : prev.1 + 1 < 20 := by
      dsimp [prev]
      omega
    have htarget := hstep a b prev hprev
    have hsourceCurrent : (E (a, b) i).1 = (i, v) := by
      apply Prod.ext
      · rw [hsource]
      · rfl
    have hprevSource : (E (a, b) prev).1.1 = prev := by
      rw [hsource]
    have hprevLayer : prev = wrappedRoutePredecessorStep i hi := by
      apply Fin.ext
      dsimp [prev, wrappedRoutePredecessorStep]
    have hpred : wrappedRoutePredecessorStep i hi =
        wrappedDeBruijnLayerPredecessor (by decide) i := by
      apply Fin.ext
      simp [wrappedRoutePredecessorStep, wrappedDeBruijnLayerPredecessor]
      omega
    have hpredSource :
        (E (a, b) (wrappedDeBruijnLayerPredecessor (by decide) i)).1.1 =
          wrappedDeBruijnLayerPredecessor (by decide) i := by
      rw [hsource]
    have hnext : (⟨prev.1 + 1, hprev⟩ : Fin 20) = i := by
      apply Fin.ext
      dsimp [prev]
      omega
    have htargetE :
        wrappedDeBruijnEdgeTarget (by decide) (by decide) (E (a, b) prev) =
          (i, v) := by
      have htarget' :
          wrappedDeBruijnEdgeTarget (by decide) (by decide) (E (a, b) prev) =
            (E (a, b) ⟨prev.1 + 1, hprev⟩).1 := by
        simpa using htarget
      rw [htarget', hnext]
      exact hsourceCurrent
    have hincoming : E (a, b) prev =
        wrappedDeBruijnIncomingEdge (by decide) (by decide) i v incoming := by
      apply Prod.ext
      · apply Prod.ext
        · apply Fin.ext
          have hlayer : (E (a, b) prev).1.1 =
              (wrappedDeBruijnIncomingEdge (by decide) (by decide) i v incoming).1.1 := by
            rw [hprevSource, hprevLayer]
            exact hpred
          exact congrArg Fin.val hlayer
        · apply (wrappedDeBruijnNeighbor_injective_of_branch
            (by decide) (by decide) (wrappedRoutePredecessorStep i hi) incoming)
          have htargetIncoming := wrappedDeBruijnIncomingEdge_target
            (by decide) (by decide) i v incoming
          have hEqTargets :
              wrappedDeBruijnEdgeTarget (by decide) (by decide) (E (a, b) prev) =
                wrappedDeBruijnEdgeTarget (by decide) (by decide)
                  (wrappedDeBruijnIncomingEdge (by decide) (by decide) i v incoming) :=
            htargetE.trans htargetIncoming.symm
          simpa [wrappedDeBruijnEdgeTarget, wrappedDeBruijnIncomingEdge,
            wrappedDeBruijnIncomingVertex, hprevSource, hpredSource,
            hprevLayer, hpred, incoming] using hEqTargets
      · rfl
    have htransition := wrappedRouteSwitch_route_transition E
      (by simpa [E] using hdisj) (by decide) (by decide)
      (by
        intro z s hs
        simpa [E] using hstep z.1 z.2 s hs) i hi v incoming (a, b) hincoming
    simpa [switch, E, prev, v, incoming] using htransition.2

end FanoutRoute
end PCP.BGHSV04.TwoIndex
