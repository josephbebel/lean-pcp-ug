import PCP.BGHSV04.Fanout.RouteDimension
import PCP.BGHSV04.Routing.SmallWrapped
import PCP.BGHSV04.Routing.DeBruijn.LineGraphPrefix

/-!
# Wrapped routes for small route dimensions

The fan-out routes of the circuit-to-de Bruijn embedding for route dimensions below five: the
case `N = 1` (`exists_powerTwoFanoutRoute_one`), and the cases `N ≤ 4`, where the word carrier is
padded with dummy vertices to a carrier of size `16` and routed by the four-dimensional
line-graph route (`exists_powerTwoFanoutRoute_padded_four`).
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutRoute

open Classical

open PCP.BGHSV04
open FanoutPadding
open FanoutCircuit

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- The word carrier `PowerWord C` padded with `16 - 2 ^ RouteDimension C` dummy vertices; for
`RouteDimension C ≤ 4` it has exactly `16` elements. -/
abbrev FourWordCarrier :=
  PowerWord C ⊕ Fin (16 - 2 ^ RouteDimension C)

lemma powerWord_card : Fintype.card (PowerWord C) = 2 ^ RouteDimension C := by
  change Fintype.card (Fin (RouteDimension C) → Bool) = _
  simp

lemma powTwo_route_le_sixteen (hN : RouteDimension C ≤ 4) :
    2 ^ RouteDimension C ≤ 16 := by
  interval_cases h : RouteDimension C <;> norm_num [h]

lemma fourWordCarrier_card (hN : RouteDimension C ≤ 4) :
    Fintype.card (FourWordCarrier C) = 16 := by
  simp only [FourWordCarrier, Fintype.card_sum, Fintype.card_fin,
    powerWord_card]
  have hpow := powTwo_route_le_sixteen C hN
  omega

/-- An identification of the padded carrier `FourWordCarrier C` with `Fin 4 → Bool`, from the
cardinality count `fourWordCarrier_card`. -/
noncomputable def fourWordCarrierEquiv (hN : RouteDimension C ≤ 4) :
    FourWordCarrier C ≃ (Fin 4 → Bool) :=
  Fintype.equivOfCardEq (by
    rw [fourWordCarrier_card C hN]
    simp)

/-- Extension of a permutation of `PowerWord C` to the padded carrier, by the identity on the
dummy vertices. -/
noncomputable def fourWordCarrierExtend
    (p : PowerWord C ≃ PowerWord C) :
    FourWordCarrier C ≃ FourWordCarrier C :=
  Equiv.sumCongr p (Equiv.refl _)

lemma fourWordCarrierExtend_inl
    (p : PowerWord C ≃ PowerWord C) (a : PowerWord C) :
    fourWordCarrierExtend C p (Sum.inl a) = Sum.inl (p a) := by
  rfl

/-- The `s`-th edge of the path from the padded word `a` (with bit `b`) in the four-dimensional
wrapped de Bruijn graph of `20` layers: the one-permutation prefix route for the endpoint lift
of `pFour`, `qFour` on the line graph, projected to edges of the wrapped de Bruijn graph. -/
noncomputable def paddedFourEdge
    (hN : RouteDimension C ≤ 4)
    (route : (Fin 5 → Bool) → (Fin 9 → Bool))
    (pFour qFour : (Fin 4 → Bool) ≃ (Fin 4 → Bool))
    (a : FourWordCarrier C) (b : Bool) (s : Fin 20) :
    WrappedDeBruijnEdge 4 20 :=
  lineGraphProjectedWrappedEdge (by decide)
    (onePermutationPrefixEdge (n := 4) (by decide) route
      (lineGraphTwoPermutationEndpointLift (n := 4) pFour qFour)
      (Fin.snoc (fourWordCarrierEquiv C hN a) b) s).1

lemma paddedFourEdge_source_layer
    (hN : RouteDimension C ≤ 4)
    (route : (Fin 5 → Bool) → (Fin 9 → Bool))
    (pFour qFour : (Fin 4 → Bool) ≃ (Fin 4 → Bool))
    (a : FourWordCarrier C) (b : Bool) (s : Fin 20) :
    (paddedFourEdge C hN route pFour qFour a b s).1.1 = s := by
  simp [paddedFourEdge, lineGraphProjectedWrappedEdge,
    lineGraphWrappedEdge, onePermutationPrefixEdge]

lemma paddedFourEdge_zero_source_word_route
    (hNle : RouteDimension C ≤ 4)
    (route : (Fin 5 → Bool) → (Fin 9 → Bool))
    (pFour qFour : (Fin 4 → Bool) ≃ (Fin 4 → Bool))
    (a : FourWordCarrier C) (b : Bool) :
    (paddedFourEdge C hNle route pFour qFour a b 0).1.2 =
      boolWordToZMod2 (fourWordCarrierEquiv C hNle a) := by
  simp only [paddedFourEdge, lineGraphProjectedWrappedEdge, lineGraphWrappedEdge,
    onePermutationPrefixEdge, onePermutationWrappedEdge,
    onePermutationFirstForwardEdge, channelFirstForwardEdge,
    benesTwoStagePrefix]
  apply deBruijnLayerCoordinate_injective (by decide) 0
  let x : Fin 4 → Bool := fourWordCarrierEquiv C hNle a
  have hcoord :
      deBruijnLayerCoordinate (Nat.succ_pos 4) 0
          (boolWordToZMod2 (Fin.snoc x b)) =
        finToDeBruijnBits (Nat.succ_pos 4)
          (Fin.snoc (boolWordToZMod2 x) (boolToZMod2 b)) := by
    rw [boolWordToZMod2_finSnoc]
    funext q
    simp [deBruijnLayerCoordinate]
  have hsource :
      lineGraphSource (by decide)
          (deBruijnLayerCoordinate (Nat.succ_pos 4) 0
            (boolWordToZMod2 (Fin.snoc x b))) =
        finToDeBruijnBits (by decide) (boolWordToZMod2 x) := by
    rw [hcoord, lineGraphSource_finSnoc]
  calc
    deBruijnLayerCoordinate (by decide) 0
        (lineGraphWrappedState (by decide) 0
          (deBruijnLayerCoordinate (Nat.succ_pos 4) 0
            (boolWordToZMod2 (Fin.snoc x b)))) =
        lineGraphSource (by decide)
          (deBruijnLayerCoordinate (Nat.succ_pos 4) 0
            (boolWordToZMod2 (Fin.snoc x b))) :=
      lineGraphWrappedState_coordinate (by decide) 0 _
    _ = finToDeBruijnBits (by decide) (boolWordToZMod2 x) := hsource
    _ = deBruijnLayerCoordinate (by decide) 0
        (boolWordToZMod2 x) := by
      funext q
      simp [deBruijnLayerCoordinate]

/-- The identification `PowerWord C ≃ (Fin 1 → Bool)` when `RouteDimension C = 1`. -/
noncomputable def oneWordCast (hN1 : RouteDimension C = 1) :
    PowerWord C ≃ (Fin 1 → Bool) :=
  Equiv.cast (congrArg (fun n => (Fin n → Bool)) hN1)

/-- The identification of the stage index `Fin (5 * RouteDimension C)` with `Fin 5` when
`RouteDimension C = 1`. -/
noncomputable def oneStageCast (hN1 : RouteDimension C = 1) :
    Fin (5 * RouteDimension C) → Fin 5 :=
  fun s => Fin.cast (by omega) s

/-- The fan-out route in the case `RouteDimension C = 1`: the two-permutation routing demand on
`PowerWord C` is realized by injective, consecutively linked paths of length `5` in the
wrapped de Bruijn graph of dimension `1`, ending at the word `q a` or `p a` according to the
bit `b`.

The cast `oneWordCast` only identifies `PowerWord C` with `Fin 1 → Bool` under
`RouteDimension C = 1`; the source and target equations are stated on the `PowerIncidence`
carrier of `C`. -/
theorem exists_powerTwoFanoutRoute_one
    (hN1 : RouteDimension C = 1) :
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
                    WrappedDeBruijnEdge 1 5,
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
                          (oneWordCast C hN1 (if b then q a else p a)))) := by
  obtain ⟨p, q, slot, hslot, _hslot_inj, branch, hpbranch, hqbranch⟩ :=
    exists_powerTwoWord_twoPermutationRoutingDemand C
  let wordCast : PowerWord C ≃ (Fin 1 → Bool) := oneWordCast C hN1
  let stageCast : Fin (5 * RouteDimension C) → Fin 5 := oneStageCast C hN1
  let pOne : (Fin 1 → Bool) ≃ (Fin 1 → Bool) :=
    wordCast.symm.trans (p.trans wordCast)
  let qOne : (Fin 1 → Bool) ≃ (Fin 1 → Bool) :=
    wordCast.symm.trans (q.trans wordCast)
  let edge : PowerWord C → Bool → Fin (5 * RouteDimension C) →
      WrappedDeBruijnEdge 1 5 := fun a b s =>
    smallOneWrappedEdge pOne qOne (wordCast a, if b then 1 else 0) (stageCast s)
  refine ⟨p, q, slot, hslot, branch, hpbranch, hqbranch, edge, ?_, ?_, ?_⟩
  · intro ⟨⟨a, b⟩, s⟩ ⟨⟨c, d⟩, t⟩ h
    have hsmall :
        smallOneWrappedEdge pOne qOne
            (wordCast a, if b then 1 else 0) (stageCast s) =
          smallOneWrappedEdge pOne qOne
            (wordCast c, if d then 1 else 0) (stageCast t) := by
      simpa [edge] using h
    have hpack := smallOneWrappedEdge_injective pOne qOne (show
        (fun z : ((Fin 1 → Bool) × Fin 2) × Fin 5 =>
          smallOneWrappedEdge pOne qOne z.1 z.2)
          ((wordCast a, if b then 1 else 0), stageCast s) =
        (fun z : ((Fin 1 → Bool) × Fin 2) × Fin 5 =>
          smallOneWrappedEdge pOne qOne z.1 z.2)
          ((wordCast c, if d then 1 else 0), stageCast t) from hsmall)
    have hword : wordCast a = wordCast c :=
      congrArg (fun z : ((Fin 1 → Bool) × Fin 2) × Fin 5 => z.1.1) hpack
    have hslot : (if b then 1 else 0 : Fin 2) = if d then 1 else 0 :=
      congrArg (fun z : ((Fin 1 → Bool) × Fin 2) × Fin 5 => z.1.2) hpack
    have hstage : stageCast s = stageCast t :=
      congrArg (fun z : ((Fin 1 → Bool) × Fin 2) × Fin 5 => z.2) hpack
    have hab : b = d := by
      cases b <;> cases d <;> simp at hslot ⊢
    have hac : a = c := wordCast.injective hword
    have hst : s = t := by
      apply Fin.ext
      simpa [stageCast, oneStageCast] using
        congrArg (fun z : Fin 5 => z.1) hstage
    exact Prod.ext (Prod.ext hac hab) hst
  · intro a b s hs
    have hs' : (stageCast s).1 + 1 < 5 := by
      have hsCast : (stageCast s).1 = s.1 := by
        simp [stageCast, oneStageCast]
      rw [hsCast]
      omega
    have hsmall := smallOneWrappedEdge_target pOne qOne
      (wordCast a, if b then 1 else 0) (stageCast s) hs'
    have hnext : stageCast ⟨s.1 + 1, by omega⟩ =
        ⟨(stageCast s).1 + 1, by omega⟩ := by
      apply Fin.ext
      have hleft : (stageCast ⟨s.1 + 1, by omega⟩).1 = s.1 + 1 := by
        simp [stageCast, oneStageCast]
      have hright : (stageCast s).1 = s.1 := by
        simp [stageCast, oneStageCast]
      simp [hleft, hright]
    simpa [edge, hnext] using hsmall
  · intro a b
    have hsmall := smallOneWrappedEdge_final_target pOne qOne
      (wordCast a, if b then 1 else 0)
    have hstage : stageCast ⟨5 * RouteDimension C - 1, by omega⟩ =
        ⟨4, by omega⟩ := by
      apply Fin.ext
      have hstage' : (stageCast ⟨5 * RouteDimension C - 1, by omega⟩).1 =
          5 * RouteDimension C - 1 := by
        simp [stageCast, oneStageCast]
      change (stageCast ⟨5 * RouteDimension C - 1, by omega⟩).1 = 4
      exact hstage'.trans (by omega)
    cases b <;> simpa [edge, hstage, pOne, qOne, wordCast] using hsmall

/-! ### Dimension padding for route dimensions at most four

For route dimensions at most four, the balanced word carrier is completed by dummy word vertices
to a carrier of size `16`. The dummy summand is routed by the identity extension of the two
permutations, and the four-dimensional line-graph route then gives a complete directed carrier.
The circuit demand is still the `PowerWord C` summand.
-/

theorem exists_powerTwoFanoutRoute_padded_four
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
                              (if b then q else p) a)))) := by
  obtain ⟨p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch⟩ :=
    exists_powerTwoWord_twoPermutationRoutingDemand C
  let wordCast : FourWordCarrier C ≃ (Fin 4 → Bool) :=
    fourWordCarrierEquiv C hNle
  let pFour : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
    wordCast.symm.trans
      ((fourWordCarrierExtend C p).trans wordCast)
  let qFour : (Fin 4 → Bool) ≃ (Fin 4 → Bool) :=
    wordCast.symm.trans
      ((fourWordCarrierExtend C q).trans wordCast)
  obtain ⟨route, hroute, hinjective, hstrict, hfinal⟩ :=
    exists_lineGraphTwoPermutationFourRoute (n := 4) (by decide) rfl pFour qFour
  let edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20 :=
    paddedFourEdge C hNle route pFour qFour
  refine ⟨p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch,
    edge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨⟨a, b⟩, s⟩ ⟨⟨c, d⟩, t⟩ h
    have hfour :
        (fun z : ((Fin 4 → Bool) × Bool) × Fin 20 =>
          lineGraphProjectedWrappedEdge (by decide)
            (onePermutationPrefixEdge (n := 4) (by decide) route
              (lineGraphTwoPermutationEndpointLift (n := 4)
                pFour qFour)
              (Fin.snoc z.1.1 z.1.2) z.2).1)
          ((wordCast a, b), s) =
        (fun z : ((Fin 4 → Bool) × Bool) × Fin 20 =>
          lineGraphProjectedWrappedEdge (by decide)
            (onePermutationPrefixEdge (n := 4) (by decide) route
              (lineGraphTwoPermutationEndpointLift (n := 4)
                pFour qFour)
              (Fin.snoc z.1.1 z.1.2) z.2).1)
          ((wordCast c, d), t) := by
      simpa [edge, paddedFourEdge] using h
    have hpack := hinjective hfour
    have hword : wordCast a = wordCast c :=
      congrArg (fun z : ((Fin 4 → Bool) × Bool) × Fin 20 => z.1.1) hpack
    have hslot : b = d :=
      congrArg (fun z : ((Fin 4 → Bool) × Bool) × Fin 20 => z.1.2) hpack
    have hstage : s = t :=
      congrArg (fun z : ((Fin 4 → Bool) × Bool) × Fin 20 => z.2) hpack
    have hac : a = c := wordCast.injective hword
    exact Prod.ext (Prod.ext hac hslot) hstage
  · intro a b s
    simpa [edge, paddedFourEdge] using
      paddedFourEdge_source_layer C hNle route pFour qFour a b s
  · intro a b
    simpa [edge, paddedFourEdge] using
      paddedFourEdge_zero_source_word_route C hNle route pFour qFour a b
  · intro a b s hs
    have hsmall := hstrict (wordCast a) b s hs
    simpa [edge, paddedFourEdge] using hsmall
  · intro a b
    have hsmall := hfinal (wordCast (Sum.inl a)) b
    have htarget :
        (if b then qFour (wordCast (Sum.inl a))
          else pFour (wordCast (Sum.inl a))) =
          wordCast (Sum.inl (if b then q a else p a)) := by
      cases b <;>
        simp [pFour, qFour, fourWordCarrierExtend, wordCast]
    rw [htarget] at hsmall
    simpa [edge, paddedFourEdge, wordCast] using hsmall
  · intro a b
    have hsmall := hfinal (wordCast a) b
    have htarget :
        (if b then qFour (wordCast a) else pFour (wordCast a)) =
          wordCast (fourWordCarrierExtend C (if b then q else p) a) := by
      cases b <;>
        simp [pFour, qFour, fourWordCarrierExtend, wordCast]
    rw [htarget] at hsmall
    simpa [edge, paddedFourEdge, wordCast] using hsmall

end FanoutRoute
end PCP.BGHSV04.TwoIndex
