import PCP.BGHSV04.Fanout.Assignment

/-!
# The padded two-index Structured-CktSAT instance

For route dimension at most four, the route and assignment tables are assembled into the
legality predicate of Structured-CktSAT (§6.1 of the paper), giving
`exists_paddedFourStructuredCktSat`. The layer-zero node gate records the input orientation of
the routed incoming edge (`paddedFourNodeOrientation`); this is needed because the two
permutation demands need not preserve the circuit's left/right input order.
-/

namespace PCP.BGHSV04.TwoIndex
namespace FanoutCircuit

open Classical

open PCP.BGHSV04
open FanoutPadding
open FanoutRoute

noncomputable section

variable {nNodes nVars : ℕ}
variable (C : Circuit nNodes nVars)

/-- The input orientation of expanded node `i` in the padded four-dimensional route: `true`
exactly when the routed edge entering the word of `i` at layer `0` (with bit `false`) comes from
a circuit wire that enters its target as input `1`. -/
noncomputable def paddedFourNodeOrientation
    (hNle : RouteDimension C ≤ 4)
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (hdisj : Function.Injective (fun z :
        ((FourWordCarrier C × Bool) × Fin 20) =>
      edge z.1.1 z.1.2 z.2))
    (slot : PowerWord C → Fin 2 → PowerIncidence C)
    (branch : PowerWord C → Fin 2)
    (i : Fin (Fintype.card (ExpandedNode C))) : Bool :=
  let v : Fin 4 → ZMod 2 :=
    boolWordToZMod2
      (fourWordCarrierEquiv C hNle (Sum.inl (powerNodeWordEquiv C (Sum.inl i))))
  let incoming : WrappedDeBruijnEdge 4 20 :=
    wrappedDeBruijnIncomingEdge (N := 4) (l := 20) (by decide) (by decide) 0 v false
  let z : ((FourWordCarrier C × Bool) × Fin 20) :=
    Classical.choose ((paddedFourRouteEdge_bijective C hNle edge hdisj).2 incoming)
  match z.1.1 with
  | Sum.inl w =>
      match (powerNodeWordEquiv C).symm w with
      | Sum.inl _ =>
          match slot w
              (if z.1.2 then routingDemandOtherBranch (branch w) else branch w) with
          | Sum.inl (Sum.inl e) => decide (e.2 = 1)
          | _ => false
      | Sum.inr _ => false
  | Sum.inr _ => false

set_option maxHeartbeats 800000 in
lemma paddedFourNodeOrientation_eq_zeroIncoming
    (hNle : RouteDimension C ≤ 4)
    (p q : PowerWord C ≃ PowerWord C)
    (slot : PowerWord C → Fin 2 → PowerIncidence C)
    (hslot : ∀ a j, powerSource C (slot a j) =
      (powerNodeWordEquiv C).symm a)
    (branch : PowerWord C → Fin 2)
    (hpbranch : ∀ a, powerTarget C (slot a (branch a)) =
      (powerNodeWordEquiv C).symm (p a))
    (hqbranch : ∀ a, powerTarget C
      (slot a (routingDemandOtherBranch (branch a))) =
      (powerNodeWordEquiv C).symm (q a))
    (edge : FourWordCarrier C → Bool → Fin 20 → WrappedDeBruijnEdge 4 20)
    (hdisj : Function.Injective (fun z :
        ((FourWordCarrier C × Bool) × Fin 20) =>
      edge z.1.1 z.1.2 z.2))
    (hsource : ∀ (a : FourWordCarrier C) (b : Bool) (s : Fin 20),
      (edge a b s).1.1 = s)
    (hfinalAll : ∀ (a : FourWordCarrier C) (b : Bool),
      wrappedDeBruijnEdgeTarget (by decide) (by decide)
        (edge a b ⟨19, by decide⟩) =
        (⟨0, by decide⟩,
          boolWordToZMod2
            (fourWordCarrierEquiv C hNle
              (fourWordCarrierExtend C (if b then q else p) a))))
    (i : Fin (Fintype.card (ExpandedNode C)))
    (hi : i ∈ (fanoutCircuit C).gates) :
    ∃ e : CircuitInputIncidence (fanoutCircuit C),
      incidenceTarget (fanoutCircuit C) e = i ∧
        paddedFourNodeOrientation C hNle edge hdisj slot branch i =
          decide (e.2 = 1) := by
  obtain ⟨c, a, j, u, hendpoint, hj, htarget, hsourceSlot, hzedge, hvalue⟩ :=
    paddedFourZeroIncoming_source C (σ := fun _ => false) hNle p q slot hslot
      branch hpbranch hqbranch edge hdisj hsource hfinalAll i false
  have hactual : ∃ e : CircuitInputIncidence (fanoutCircuit C),
      slot a j = Sum.inl (Sum.inl e) ∧
        incidenceTarget (fanoutCircuit C) e = i := by
    cases hs : slot a j with
    | inl e =>
        cases he : e with
        | inl e' =>
            refine ⟨e', ?_, ?_⟩
            · simp
            · simpa [powerTarget, paddedTarget, hs, he] using htarget
        | inr d =>
            have hnot : i ∉ (fanoutCircuit C).gates := by
              have hd : d.1.1 = i := by
                simpa [powerTarget, paddedTarget, hs, he] using htarget
              simpa [hd] using d.1.2
            exact (hnot hi).elim
    | inr d =>
        have hcontra : (Sum.inr d.1 : PowerNode C) = Sum.inl i := by
          simp [powerTarget, hs] at htarget
        cases hcontra
  obtain ⟨e, hslotE, htargetE⟩ := hactual
  have hsourceE : (powerNodeWordEquiv C).symm a =
      Sum.inl (paddedSource C (Sum.inl e)) := by
    calc
      (powerNodeWordEquiv C).symm a = powerSource C (slot a j) :=
        (hslot a j).symm
      _ = Sum.inl (paddedSource C (Sum.inl e)) := by
        simp [hslotE, powerSource, paddedSource]
  have ha_actual : ∃ w : PowerWord C,
      a = w ∧ (powerNodeWordEquiv C).symm w =
        Sum.inl (paddedSource C (Sum.inl e)) := by
    exact ⟨a, rfl, hsourceE⟩
  let v : Fin 4 → ZMod 2 :=
    boolWordToZMod2
      (fourWordCarrierEquiv C hNle (Sum.inl (powerNodeWordEquiv C (Sum.inl i))))
  let incoming : WrappedDeBruijnEdge 4 20 :=
    wrappedDeBruijnIncomingEdge (N := 4) (l := 20) (by decide) (by decide) 0 v false
  let z : ((FourWordCarrier C × Bool) × Fin 20) :=
    Classical.choose ((paddedFourRouteEdge_bijective C hNle edge hdisj).2 incoming)
  have hzchoose : edge z.1.1 z.1.2 z.2 = incoming :=
    Classical.choose_spec ((paddedFourRouteEdge_bijective C hNle edge hdisj).2 incoming)
  have hzarg : z = ((Sum.inl a, c), ⟨19, by decide⟩) := by
    apply hdisj
    exact hzchoose.trans hzedge.symm
  have hslotJ : slot a
      (if c then routingDemandOtherBranch (branch a) else branch a) =
        Sum.inl (Sum.inl e) := by
    simpa [hj] using hslotE
  have horient :
      paddedFourNodeOrientation C hNle edge hdisj slot branch i =
        decide (e.2 = 1) := by
    simp [paddedFourNodeOrientation, v, incoming, z, hzarg,
      hsourceE, hslotJ]
  exact ⟨e, htargetE, horient⟩

/-- For a circuit `C` with `RouteDimension C ≤ 4` and an assignment `σ` on which the fan-out
circuit outputs `true`, there are a gate table and an assignment table of size `20 × 2⁴` that are
legal for Structured-CktSAT with `m = 1`, `h = 4`, `l = 20` and the padded four-variable gate
rule over `ZMod 2`. -/
theorem exists_paddedFourStructuredCktSat
    (hNle : RouteDimension C ≤ 4)
    (σ : Fin nVars → Bool)
    (houtput : (fanoutCircuit C).eval σ (fanoutCircuit C).output = true) :
    ∃ gateTable : Fin 20 → (Fin 4 → ZMod 2) → PaddedGateOf C,
      ∃ assignmentTable : Fin 20 → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2),
        structuredCktSatLegal (m := 1) (h := 4) (l := 20)
          (by decide) (by decide) (by decide)
          (paddedFourGateRule (F := ZMod 2))
          gateTable assignmentTable := by
  obtain ⟨p, q, slot, hslot, hslot_inj, branch, hpbranch, hqbranch,
      edge, switch, hdisj, hsource, hzeroSource, hstep, hfinal, hfinalAll, hswitch_bij,
      htransition⟩ :=
    exists_powerTwoFanoutSwitch_padded_four C hNle
  let orientation : Fin (Fintype.card (ExpandedNode C)) → Bool :=
    paddedFourNodeOrientation C hNle edge hdisj slot branch
  refine ⟨paddedFourGateTable C hNle orientation switch,
    paddedFourAssignmentTable C σ edge, ?_⟩
  intro i v
  have hedge := paddedFourAssignmentTable_edge_consistency C σ edge i v
  by_cases hi0 : i = 0
  · subst i
    rw [paddedFourGateTable_zero C hNle orientation switch v]
    rw [paddedFourGateRule_eq_zero_iff]
    constructor
    · exact hedge
    · let a : FourWordCarrier C :=
        (fourWordCarrierEquiv C hNle).symm (zmodWordToBool v)
      have hva : boolWordToZMod2 (fourWordCarrierEquiv C hNle a) = v := by
        dsimp [a]
        rw [(fourWordCarrierEquiv C hNle).apply_symm_apply]
        exact boolWordToZMod2_zmodWordToBool v
      have ha_def : (fourWordCarrierEquiv C hNle).symm (zmodWordToBool v) = a := rfl
      rw [ha_def]
      rw [← hva]
      cases ha : a with
      | inr d =>
          simp [paddedFourGateOfCarrier]
          constructor
          · simpa using
              (show boolToZMod2 (paddedPacketValue C σ (Sum.inr d)) = 0 by
                simp [paddedPacketValue, boolToZMod2]) ▸
              paddedFourAssignmentTable_zero_outgoing C σ hNle edge hdisj hsource
                hzeroSource (Sum.inr d) false
          · simpa using
              (show boolToZMod2 (paddedPacketValue C σ (Sum.inr d)) = 0 by
                simp [paddedPacketValue, boolToZMod2]) ▸
              paddedFourAssignmentTable_zero_outgoing C σ hNle edge hdisj hsource
                hzeroSource (Sum.inr d) true
      | inl w =>
          cases hn : (powerNodeWordEquiv C).symm w with
          | inr d =>
              simp [paddedFourGateOfCarrier,  hn]
              constructor
              · simpa using
                  (show boolToZMod2 (paddedPacketValue C σ (Sum.inl w)) = 0 by
                    simp [paddedPacketValue, boolToZMod2, hn]) ▸
                  paddedFourAssignmentTable_zero_outgoing C σ hNle edge hdisj hsource
                    hzeroSource (Sum.inl w) false
              · simpa using
                  (show boolToZMod2 (paddedPacketValue C σ (Sum.inl w)) = 0 by
                    simp [paddedPacketValue, boolToZMod2, hn]) ▸
                  paddedFourAssignmentTable_zero_outgoing C σ hNle edge hdisj hsource
                    hzeroSource (Sum.inl w) true
          | inl k =>
              simp [paddedFourGateOfCarrier,  hn]
              have hw : w = powerNodeWordEquiv C (Sum.inl k) := by
                rw [← (powerNodeWordEquiv C).apply_symm_apply w, hn]
              rw [hw]
              have h2 := paddedFourAssignmentTable_zero_outgoing C σ hNle edge
                hdisj hsource hzeroSource
                (Sum.inl (powerNodeWordEquiv C (Sum.inl k))) false
              have h3 := paddedFourAssignmentTable_zero_outgoing C σ hNle edge
                hdisj hsource hzeroSource
                (Sum.inl (powerNodeWordEquiv C (Sum.inl k))) true
              norm_num at h2 h3
              cases hkind : expandedNode C k with
              | var x =>
                  simp [paddedNodeConsistency, paddedNodeKind, hkind]
                  rw [h2, h3]
              | const b =>
                  simp [paddedNodeConsistency, paddedNodeKind, hkind]
                  rw [h2, h3]
                  have hnode : (fanoutCircuit C).node k = NodeKind.const b := by
                    simpa [fanoutCircuit] using hkind
                  have hpval : paddedPacketValue C σ
                      (Sum.inl (powerNodeWordEquiv C (Sum.inl k))) =
                        (fanoutCircuit C).eval σ k := by
                    simp [paddedPacketValue, fanoutCircuit]
                  rw [hpval]
                  rw [Circuit.eval_const (C := fanoutCircuit C) (σ := σ) hnode]
                  simp
              | gate label l r =>
                  have hi_gate : k ∈ (fanoutCircuit C).gates := by
                    simp only [fanoutCircuit, expandedGates, Finset.mem_filter,
                      Finset.mem_univ, true_and]
                    simp [isGate, hkind]
                  obtain ⟨c0, a0, j0, u0, hend0, hj0, ht0, hs0, heq0, hv0⟩ :=
                    paddedFourZeroIncoming_source C σ hNle p q slot hslot branch
                      hpbranch hqbranch edge hdisj hsource hfinalAll k false
                  obtain ⟨c1, a1, j1, u1, hend1, hj1, ht1, hs1, heq1, hv1⟩ :=
                    paddedFourZeroIncoming_source C σ hNle p q slot hslot branch
                      hpbranch hqbranch edge hdisj hsource hfinalAll k true
                  have hactual : ∀ (aa : PowerWord C) (jj : Fin 2),
                      powerTarget C (slot aa jj) = Sum.inl k →
                        ∃ e : CircuitInputIncidence (fanoutCircuit C),
                          slot aa jj = Sum.inl (Sum.inl e) ∧
                            incidenceTarget (fanoutCircuit C) e = k := by
                    intro aa jj htarget
                    cases hs : slot aa jj with
                    | inl e =>
                        cases he : e with
                        | inl e' =>
                            refine ⟨e', ?_, ?_⟩
                            · simp
                            · simpa [powerTarget, paddedTarget, hs, he] using htarget
                        | inr d =>
                            have hnot : k ∉ (fanoutCircuit C).gates := by
                              have hd : d.1.1 = k := by
                                simpa [powerTarget, paddedTarget, hs, he] using htarget
                              simpa [hd] using d.1.2
                            exact (hnot hi_gate).elim
                    | inr d =>
                        have hcontra : (Sum.inr d.1 : PowerNode C) = Sum.inl k := by
                          simp [powerTarget, hs] at htarget
                        cases hcontra
                  obtain ⟨e0, hslot0, htarget0⟩ :=
                    hactual a0 j0 ht0
                  obtain ⟨e1, hslot1, htarget1⟩ :=
                    hactual a1 j1 ht1
                  have hslot_ne : slot a0 j0 ≠ slot a1 j1 := by
                    intro hsame
                    have hpair := hslot_inj (show
                      (fun z : PowerWord C × Fin 2 => slot z.1 z.2) (a0, j0) =
                        (fun z : PowerWord C × Fin 2 => slot z.1 z.2) (a1, j1) from
                      hsame)
                    have ha01 : a0 = a1 := congrArg Prod.fst hpair
                    have hj01 : j0 = j1 := congrArg Prod.snd hpair
                    subst a1
                    subst j1
                    cases hc0 : c0 <;> cases hc1 : c1
                    · have hpacket :
                          wrappedDeBruijnIncomingEdge (N := 4) (l := 20) (by decide) (by decide) 0
                              (boolWordToZMod2
                                (fourWordCarrierEquiv C hNle
                                  (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) false ≠
                            wrappedDeBruijnIncomingEdge (N := 4) (l := 20) (by decide) (by decide) 0
                              (boolWordToZMod2
                                (fourWordCarrierEquiv C hNle
                                  (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) true := by
                        intro h
                        have hb : false = true := by
                          simpa [wrappedDeBruijnIncomingEdge] using congrArg Prod.snd h
                        cases hb
                      have hsameEdge : edge (Sum.inl a0) c0 ⟨19, by decide⟩ =
                          edge (Sum.inl a0) c1 ⟨19, by decide⟩ := by
                        rw [hc0, hc1]
                      exact (hpacket (heq0.symm.trans (hsameEdge.trans heq1))).elim
                    · have hjfalse : j0 = branch a0 := by simpa [hc0] using hj0
                      have hjtrue : j0 = routingDemandOtherBranch (branch a0) := by
                        simpa [hc1] using hj1
                      exact (routingDemandOtherBranch_ne _
                        (hjfalse.symm.trans hjtrue).symm).elim
                    · have hjtrue : j0 = routingDemandOtherBranch (branch a0) := by
                        simpa [hc0] using hj0
                      have hjfalse : j0 = branch a0 := by simpa [hc1] using hj1
                      exact (routingDemandOtherBranch_ne _
                        (hjtrue.symm.trans hjfalse)).elim
                    · have hpacket :
                          wrappedDeBruijnIncomingEdge (N := 4) (l := 20) (by decide) (by decide) 0
                              (boolWordToZMod2
                                (fourWordCarrierEquiv C hNle
                                  (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) false ≠
                            wrappedDeBruijnIncomingEdge (N := 4) (l := 20) (by decide) (by decide) 0
                              (boolWordToZMod2
                                (fourWordCarrierEquiv C hNle
                                  (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) true := by
                        intro h
                        have hb : false = true := by
                          simpa [wrappedDeBruijnIncomingEdge] using congrArg Prod.snd h
                        cases hb
                      have hsameEdge : edge (Sum.inl a0) c0 ⟨19, by decide⟩ =
                          edge (Sum.inl a0) c1 ⟨19, by decide⟩ := by
                        rw [hc0, hc1]
                      exact (hpacket (heq0.symm.trans (hsameEdge.trans heq1))).elim
                  have he_ne : e0 ≠ e1 := by
                    intro he
                    apply hslot_ne
                    rw [hslot0, hslot1, he]
                  have hbit_ne : e0.2 ≠ e1.2 := by
                    intro hbit
                    apply he_ne
                    apply Prod.ext
                    · apply Subtype.ext
                      exact htarget0.trans htarget1.symm
                    · exact hbit
                  have hsource0' : (powerNodeWordEquiv C).symm a0 =
                      Sum.inl (incidenceSource (fanoutCircuit C) e0) := by
                    calc
                      (powerNodeWordEquiv C).symm a0 = powerSource C (slot a0 j0) :=
                        (hslot a0 j0).symm
                      _ = Sum.inl (incidenceSource (fanoutCircuit C) e0) := by
                        simp [hslot0, powerSource, paddedSource]
                  have hsource1' : (powerNodeWordEquiv C).symm a1 =
                      Sum.inl (incidenceSource (fanoutCircuit C) e1) := by
                    calc
                      (powerNodeWordEquiv C).symm a1 = powerSource C (slot a1 j1) :=
                        (hslot a1 j1).symm
                      _ = Sum.inl (incidenceSource (fanoutCircuit C) e1) := by
                        simp [hslot1, powerSource, paddedSource]
                  have hsource0'' : powerSource C (slot a0 j0) =
                      Sum.inl (incidenceSource (fanoutCircuit C) e0) := by
                    rw [hslot0]
                    simp [powerSource, paddedSource]
                  have hsource1'' : powerSource C (slot a1 j1) =
                      Sum.inl (incidenceSource (fanoutCircuit C) e1) := by
                    rw [hslot1]
                    simp [powerSource, paddedSource]
                  have hu0 : u0 = incidenceSource (fanoutCircuit C) e0 := by
                    apply Sum.inl.inj
                    exact hs0.symm.trans hsource0''
                  have hu1 : u1 = incidenceSource (fanoutCircuit C) e1 := by
                    apply Sum.inl.inj
                    exact hs1.symm.trans hsource1''
                  simp [paddedNodeConsistency, paddedNodeKind, hkind]
                  have hslot0_selected : slot a0
                      (if c0 then routingDemandOtherBranch (branch a0) else branch a0) =
                      Sum.inl (Sum.inl e0) := by
                    simpa [hj0] using hslot0
                  have hsource0_selected : (powerNodeWordEquiv C).symm a0 =
                      Sum.inl (incidenceSource (fanoutCircuit C) e0) := hsource0'
                  have horient0 : orientation k = decide (e0.2 = 1) := by
                    let incoming0 : WrappedDeBruijnEdge 4 20 :=
                      wrappedDeBruijnIncomingEdge (N := 4) (l := 20)
                        (by decide) (by decide) 0
                        (boolWordToZMod2
                          (fourWordCarrierEquiv C hNle
                            (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) false
                    let z0 : ((FourWordCarrier C × Bool) × Fin 20) :=
                      Classical.choose
                        ((paddedFourRouteEdge_bijective C hNle edge hdisj).2 incoming0)
                    have hzchoose0 : edge z0.1.1 z0.1.2 z0.2 = incoming0 :=
                      Classical.choose_spec
                        ((paddedFourRouteEdge_bijective C hNle edge hdisj).2 incoming0)
                    have hzarg0 : z0 = ((Sum.inl a0, c0), ⟨19, by decide⟩) := by
                      apply hdisj
                      exact hzchoose0.trans (by simpa [incoming0] using heq0.symm)
                    simp [orientation, paddedFourNodeOrientation, incoming0, z0,
                      hzarg0, hsource0_selected, hslot0_selected]
                  have hin0 :
                      paddedFourAssignmentTable C σ edge 0
                          (boolWordToZMod2
                            (fourWordCarrierEquiv C hNle
                              (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) 0 =
                        boolToZMod2 ((fanoutCircuit C).eval σ u0) := by
                    rw [paddedFourAssignmentTable_zero]
                    exact congrArg boolToZMod2 hv0
                  have hin1 :
                      paddedFourAssignmentTable C σ edge 0
                          (boolWordToZMod2
                            (fourWordCarrierEquiv C hNle
                              (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) 1 =
                        boolToZMod2 ((fanoutCircuit C).eval σ u1) := by
                    rw [paddedFourAssignmentTable_one]
                    exact congrArg boolToZMod2 hv1
                  have hpval :
                      paddedPacketValue C σ
                          (Sum.inl (powerNodeWordEquiv C (Sum.inl k))) =
                        (fanoutCircuit C).eval σ k := by
                    simp [paddedPacketValue]
                  have hnode : (fanoutCircuit C).node k = NodeKind.gate label l r := by
                    simpa [fanoutCircuit] using hkind
                  have he0bit : e0.2 = 0 ∨ e0.2 = 1 := by
                    omega
                  rcases he0bit with he0bit | he0bit
                  · have he1bit : e1.2 = 1 := by omega
                    have hs0node : incidenceSource (fanoutCircuit C) e0 = l := by
                      change e0.1.1 = k at htarget0
                      unfold incidenceSource
                      rw [htarget0, hnode]
                      simp [he0bit]
                      rfl
                    have hs1node : incidenceSource (fanoutCircuit C) e1 = r := by
                      change e1.1.1 = k at htarget1
                      unfold incidenceSource
                      rw [htarget1, hnode]
                      simp [he1bit]
                      rfl
                    have hin0' :
                        paddedFourAssignmentTable C σ edge 0
                            (boolWordToZMod2
                              (fourWordCarrierEquiv C hNle
                                (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) 0 =
                          boolToZMod2 ((fanoutCircuit C).eval σ l) := by
                      rw [hu0, hs0node] at hin0
                      exact hin0
                    have hin1' :
                        paddedFourAssignmentTable C σ edge 0
                            (boolWordToZMod2
                              (fourWordCarrierEquiv C hNle
                                (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) 1 =
                          boolToZMod2 ((fanoutCircuit C).eval σ r) := by
                      rw [hu1, hs1node] at hin1
                      exact hin1
                    rw [horient0, he0bit]
                    constructor
                    · rw [h2, hpval, Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode]
                      constructor
                      · norm_num [hin0', hin1', zmodTwoToBool, boolToZMod2, GateLabel.eval] ; rfl
                      · rw [h3, hpval, Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode]
                        norm_num [hin0', hin1', zmodTwoToBool, boolToZMod2, GateLabel.eval] ; rfl
                    · intro hk
                      constructor
                      · rw [h2, hpval, hk]
                        simpa [boolToZMod2] using houtput
                      · rw [h3, hpval, hk]
                        simpa [boolToZMod2] using houtput
                  · have he1bit : e1.2 = 0 := by omega
                    have hs0node : incidenceSource (fanoutCircuit C) e0 = r := by
                      change e0.1.1 = k at htarget0
                      unfold incidenceSource
                      rw [htarget0, hnode]
                      simp [he0bit]
                      rfl
                    have hs1node : incidenceSource (fanoutCircuit C) e1 = l := by
                      change e1.1.1 = k at htarget1
                      unfold incidenceSource
                      rw [htarget1, hnode]
                      simp [he1bit]
                      rfl
                    have hin0' :
                        paddedFourAssignmentTable C σ edge 0
                            (boolWordToZMod2
                              (fourWordCarrierEquiv C hNle
                                (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) 0 =
                          boolToZMod2 ((fanoutCircuit C).eval σ r) := by
                      rw [hu0, hs0node] at hin0
                      exact hin0
                    have hin1' :
                        paddedFourAssignmentTable C σ edge 0
                            (boolWordToZMod2
                              (fourWordCarrierEquiv C hNle
                                (Sum.inl (powerNodeWordEquiv C (Sum.inl k))))) 1 =
                          boolToZMod2 ((fanoutCircuit C).eval σ l) := by
                      rw [hu1, hs1node] at hin1
                      exact hin1
                    rw [horient0, he0bit]
                    constructor
                    · rw [h2, hpval, Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode]
                      constructor
                      · norm_num [hin0', hin1', zmodTwoToBool, boolToZMod2, GateLabel.eval] ; rfl
                      · rw [h3, hpval, Circuit.eval_gate (C := fanoutCircuit C) (σ := σ) hnode]
                        norm_num [hin0', hin1', zmodTwoToBool, boolToZMod2, GateLabel.eval] ; rfl
                    · intro hk
                      constructor
                      · rw [h2, hpval, hk]
                        simpa [boolToZMod2] using houtput
                      · rw [h3, hpval, hk]
                        simpa [boolToZMod2] using houtput
  · have hi : 0 < i.1 := by omega
    rw [paddedFourGateTable_nonzero C hNle orientation switch hi0]
    rw [paddedFourGateRule_eq_zero_iff]
    exact paddedFourGateLegal_switch (switch i v) _ _ _ hedge
      (paddedFourAssignmentTable_switch_consistency C σ hNle edge hdisj hsource hstep
        switch htransition i hi v)

end
end FanoutCircuit
end PCP.BGHSV04.TwoIndex
