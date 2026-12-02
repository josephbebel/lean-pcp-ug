import PCP.BGHSV04.Fanout.RouteDimension
import PCP.BGHSV04.Routing.DeBruijn.LineGraphPrefix

/-!
# Wrapped de Bruijn routes for the padded fan-out demand

The two-permutation routing demand of `exists_powerTwoWord_twoPermutationRoutingDemand` is routed
by edge-disjoint paths through the `5N` layers of the wrapped de Bruijn graph of dimension `N`,
the route dimension (§6.1 of the paper). For `N ≥ 5` this is
`exists_powerTwoFanoutRoute_full`; the case `N = 4` (`exists_powerTwoFanoutRoute_four`) uses the
four-forward line-graph prefix route.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutRoute

open Classical

open PCP.BGHSV04
open FanoutPadding
open FanoutCircuit

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- The identification of `PowerWord C` with `Fin 4 → Bool` when the route dimension is `4`. -/
noncomputable def fourWordCast (hN4 : RouteDimension C = 4) :
    PowerWord C ≃ (Fin 4 → Bool) :=
  Equiv.cast (congrArg (fun n => (Fin n → Bool)) hN4)

/-- The identification of the `5 · RouteDimension C` layers with `Fin 20` when the route dimension
is `4`. -/
noncomputable def fourStageCast (hN4 : RouteDimension C = 4) :
    Fin (5 * RouteDimension C) → Fin 20 :=
  fun s => Fin.cast (by omega) s

/-- For route dimension `N ≥ 5`, the padded two-slot demand is routed on the wrapped de Bruijn graph
of dimension `N` with `5N` layers: the edge used by the path of `(x, b)` in layer `s` is distinct
for distinct triples `(x, b, s)`, consecutive edges of a path are joined, and the path of `(x, b)`
returns to layer `0` at `q x` if `b` and at `p x` otherwise.

The statement also keeps the slot equations of the demand, which tie `p` and `q` to the padded
incidences of the circuit rather than only to two permutations. -/
theorem exists_powerTwoFanoutRoute_full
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
                  (∀ y, benesTwoStageWalk (by omega) (2 * (RouteDimension C + 1)) (by omega)
                    (onePermutationTwoStageRoute route y) y =
                      bitReverseWord
                        (lineGraphTwoPermutationEndpointLift (n := RouteDimension C)
                          p q y)) ∧
                  Function.Injective (fun z :
                      ((Fin (RouteDimension C) → Bool) × Bool) ×
                        Fin (5 * RouteDimension C) =>
                    lineGraphTwoPermutationFullEdge (by omega) hN route
                      (lineGraphTwoPermutationEndpointLift (n := RouteDimension C)
                        p q)
                      z.1.1 z.1.2 z.2) ∧
                  (∀ (x : Fin (RouteDimension C) → Bool) (b : Bool)
                      (s : Fin (5 * RouteDimension C))
                      (hs : s.1 + 1 < 5 * RouteDimension C),
                    wrappedDeBruijnEdgeTarget (by omega) (by omega)
                      (lineGraphTwoPermutationFullEdge (by omega) hN route
                        (lineGraphTwoPermutationEndpointLift (n := RouteDimension C)
                          p q)
                        x b s) =
                      (lineGraphTwoPermutationFullEdge (by omega) hN route
                        (lineGraphTwoPermutationEndpointLift (n := RouteDimension C)
                          p q)
                        x b ⟨s.1 + 1, by omega⟩).1) ∧
                  (∀ (x : Fin (RouteDimension C) → Bool) (b : Bool),
                    wrappedDeBruijnEdgeTarget (by omega) (by omega)
                      (lineGraphTwoPermutationFullEdge (by omega) hN route
                        (lineGraphTwoPermutationEndpointLift (n := RouteDimension C)
                          p q)
                        x b ⟨5 * RouteDimension C - 1, by omega⟩) =
                      (⟨0, by omega⟩,
                        boolWordToZMod2 (if b then q x else p x))) := by
  obtain ⟨p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch⟩ :=
    exists_powerTwoWord_twoPermutationRoutingDemand C
  obtain ⟨route, hroute, hinjective, hstrict, hfinal⟩ :=
    exists_lineGraphTwoPermutationFullRoute (by omega) hN p q
  exact ⟨p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch,
    route, hroute, hinjective, hstrict, hfinal⟩

/-- The case `N = 4`: the same demand is routed on the wrapped de Bruijn graph of dimension `4`
with `20` layers. Here the four-forward line-graph prefix fills all `5N` layers, so no tail is
needed. -/
theorem exists_powerTwoFanoutRoute_four
    (hN4 : RouteDimension C = 4) :
    ∃ p q : PowerWord C ≃ PowerWord C,
      ∃ slot : PowerWord C → Fin 2 → PowerIncidence C,
        (∀ a j, powerSource C (slot a j) =
            (powerNodeWordEquiv C).symm a) ∧
          ∃ branch : PowerWord C → Fin 2,
            (∀ a, powerTarget C (slot a (branch a)) =
                (powerNodeWordEquiv C).symm (p a)) ∧
              (∀ a, powerTarget C
                  (slot a (routingDemandOtherBranch (branch a))) =
                (powerNodeWordEquiv C).symm (q a)) ∧
                ∃ edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
                    WrappedDeBruijnEdge 4 20,
                  Function.Injective (fun z :
                      ((PowerWord C × Bool) × Fin (5 * RouteDimension C)) =>
                    edge z.1.1 z.1.2 z.2) ∧
                  (∀ (a : PowerWord C) (b : Bool)
                      (s : Fin (5 * RouteDimension C))
                      (hs : s.1 + 1 < 5 * RouteDimension C),
                    wrappedDeBruijnEdgeTarget (by omega) (by omega)
                      (edge a b s) =
                      (edge a b ⟨s.1 + 1, by omega⟩).1) ∧
                  (∀ (a : PowerWord C) (b : Bool),
                    wrappedDeBruijnEdgeTarget (by omega) (by omega)
                      (edge a b ⟨5 * RouteDimension C - 1, by omega⟩) =
                      (⟨0, by omega⟩,
                        boolWordToZMod2
                          (fourWordCast C hN4 (if b then q a else p a)))) := by
  obtain ⟨p, q, slot, hslot, _hslot_inj, branch, hpbranch, hqbranch⟩ :=
    exists_powerTwoWord_twoPermutationRoutingDemand C
  let wordCast : PowerWord C ≃ (Fin 4 → Bool) := fourWordCast C hN4
  let stageCast : Fin (5 * RouteDimension C) → Fin 20 := fourStageCast C hN4
  let pFour : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
    wordCast.symm.trans (p.trans wordCast)
  let qFour : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
    wordCast.symm.trans (q.trans wordCast)
  obtain ⟨route, hroute, hinjective, hstrict, hfinal⟩ :=
    exists_lineGraphTwoPermutationFourRoute (n := 4) (by decide) rfl pFour qFour
  let edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge 4 20 := fun a b s =>
    lineGraphProjectedWrappedEdge (by decide)
      (onePermutationPrefixEdge (n := 4) (by decide) route
        (lineGraphTwoPermutationEndpointLift (n := 4) pFour qFour)
        (Fin.snoc (wordCast a) b) (stageCast s)).1
  refine ⟨p, q, slot, hslot, branch, hpbranch, hqbranch, edge, ?_, ?_, ?_⟩
  · intro ⟨⟨a, b⟩, s⟩ ⟨⟨c, d⟩, t⟩ h
    have hfour :
        (fun z : ((Fin 4 → Bool) × Bool) × Fin 20 =>
          lineGraphProjectedWrappedEdge (by decide)
            (onePermutationPrefixEdge (n := 4) (by decide) route
              (lineGraphTwoPermutationEndpointLift (n := 4)
                pFour qFour)
              (Fin.snoc z.1.1 z.1.2) ⟨z.2.1, by omega⟩).1)
          ((wordCast a, b), stageCast s) =
        (fun z : ((Fin 4 → Bool) × Bool) × Fin 20 =>
          lineGraphProjectedWrappedEdge (by decide)
            (onePermutationPrefixEdge (n := 4) (by decide) route
              (lineGraphTwoPermutationEndpointLift (n := 4)
                pFour qFour)
              (Fin.snoc z.1.1 z.1.2) ⟨z.2.1, by omega⟩).1)
          ((wordCast c, d), stageCast t) := by
      simpa [edge] using h
    have hpack := hinjective hfour
    have hword : wordCast a = wordCast c :=
      congrArg (fun z : ((Fin 4 → Bool) × Bool) × Fin 20 => z.1.1) hpack
    have hbranch : b = d :=
      congrArg (fun z : ((Fin 4 → Bool) × Bool) × Fin 20 => z.1.2) hpack
    have hstage : stageCast s = stageCast t :=
      congrArg (fun z : ((Fin 4 → Bool) × Bool) × Fin 20 => z.2) hpack
    have hac : a = c := wordCast.injective hword
    have hst : s = t := by
      apply Fin.ext
      simpa [stageCast, fourStageCast] using
        congrArg (fun z : Fin 20 => z.1) hstage
    exact Prod.ext (Prod.ext hac hbranch) hst
  · intro a b s hs
    have hs' : (stageCast s).1 + 1 < 20 := by
      have hsCast : (stageCast s).1 = s.1 := by
        simp [stageCast, fourStageCast]
      rw [hsCast]
      omega
    have hsmall := hstrict (wordCast a) b (stageCast s) hs'
    have hnext : stageCast ⟨s.1 + 1, by omega⟩ =
        ⟨(stageCast s).1 + 1, by omega⟩ := by
      apply Fin.ext
      have hleft : (stageCast ⟨s.1 + 1, by omega⟩).1 = s.1 + 1 := by
        simp [stageCast, fourStageCast]
      have hright : (stageCast s).1 = s.1 := by
        simp [stageCast, fourStageCast]
      simp [hleft, hright]
    simpa [edge, hnext] using hsmall
  · intro a b
    have hsmall := hfinal (wordCast a) b
    have hstage : stageCast ⟨5 * RouteDimension C - 1, by omega⟩ =
        ⟨19, by omega⟩ := by
      apply Fin.ext
      have hstage' : (stageCast ⟨5 * RouteDimension C - 1, by omega⟩).1 =
          5 * RouteDimension C - 1 := by
        simp [stageCast, fourStageCast]
      change (stageCast ⟨5 * RouteDimension C - 1, by omega⟩).1 = 19
      exact hstage'.trans (by omega)
    cases b <;> simpa [edge, hstage, pFour, qFour, wordCast] using hsmall

end FanoutRoute
end PCP.BGHSV04.TwoIndex
