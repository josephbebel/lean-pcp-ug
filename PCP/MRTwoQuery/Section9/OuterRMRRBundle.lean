import PCP.MRTwoQuery.Section9.OuterSwitchBundle
import PCP.MRTwoQuery.RightDegreeReduction

/-!
# The §9.1 outer tree geometry under right-degree reduction

The outer RM-RR (Reed–Muller right-reader) of §9.1 of Moshkovitz–Raz (MR), "Two Query PCP with
Sub-Constant Error", is obtained from an RM-LR by switching sides (Lemma 8.6) and then reducing
the right degree (Lemma 8.5, proved in §13).  This file transfers the outer tree geometry
`RMRROuterUniformData B` of a switched algorithm `B` to its right-degree reduction
`section13RMRRReducedAlgorithm family Delta B hlt` (`section13InheritOuterBundle`), composes this
with the switching-sides geometry `switchBundle` (`section91GenuineOuterBundle`), and proves the
Def 7.5 graph-label evaluation law `RMRROuterGraphLabelEvalLaw` for the results.

The reduced graph keeps the left vertices, labels, satisfaction predicate and projection of the
original graph, and replaces each right vertex `b` by cloud vertices `⟨b, i⟩` that read `b`.
So every field of the geometry carries over unchanged except the per-label fiber multiplicity,
which becomes `T(Δ) · m`: each incoming edge is copied `T(Δ)` times with its label
(`section13ReducedComposableGraph_predFiberCard`).
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open RegularTreeShape

/--
The Def 7.5 graph-label codeword-evaluation law for an outer tree geometry: for every graph label
`ξ` and depth `h`, the projection `proj a σ ξ` evaluated at the ancestor point of the reader leaf
`omegaToLeafEquiv (readerOmega ξ)` equals the value table `leafEvalOf` at that leaf and depth.
It aligns leaf evaluations with the graph labels in the §18 RM-Hadamard satisfaction transfer.
-/
def RMRROuterGraphLabelEvalLaw
    (outer : RMRRConstructionAlgorithm) (data : RMRROuterUniformData outer) : Prop :=
  ∀ (tuple : Fin outer.tupleCount → Fin outer.tupleArity → outer.sourceDomain.Point)
    (a : (outer.instanceOf tuple).evalGraph.graph.A)
    (σ : (outer.instanceOf tuple).SigmaA.Decoded)
    (ξ : (outer.instanceOf tuple).evalGraph.graph.Omega)
    (h : Fin outer.params.depth),
    ((outer.instanceOf tuple).evalGraph.graph.proj a σ ξ).1
        (data.pointSpec tuple a
          ((data.omegaToLeafEquiv tuple a) (data.readerOmega tuple ξ)) h) =
      data.leafEvalOf tuple a σ
        ((data.omegaToLeafEquiv tuple a) (data.readerOmega tuple ξ))
        ⟨h.1, by
          rw [data.treeShape_depth_eq tuple a]
          exact h.2⟩

/-- For a depth-1 algorithm, the graph-label evaluation law of an outer geometry gives the same
law `RMRRTreeReaderGraphLabelEvalLaw` for its tree reader `lemma91OuterTreeReader`. -/
theorem RMRROuterGraphLabelEvalLaw.toTreeReader
    (outer : RMRRConstructionAlgorithm)
    (hdepth : outer.params.depth = 1)
    (data : RMRROuterUniformData outer)
    (hlaw : RMRROuterGraphLabelEvalLaw outer data) :
    RMRRTreeReaderGraphLabelEvalLaw outer (lemma91OuterTreeReader outer hdepth data) := by
  intro tuple a σ ξ h
  exact hlaw tuple a σ ξ h

/-- Right-degree reduction multiplies label fibers by `T(Δ)`: for any predicate `P` on labels,
the number of edges at a left vertex of the reduced graph whose label satisfies `P` is `T(Δ)` times
the corresponding number in the original graph, since each original edge is copied `T(Δ)` times
with its label.  This generalizes `section13ReducedComposableGraph_labelFiberCard` from a single
label to a predicate. -/
theorem section13ReducedComposableGraph_predFiberCard {SigmaA SigmaB : FunctionDomain}
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (G : ComposableConstraintGraph SigmaA SigmaB) (a : G.A) (P : G.Omega → Prop) :
    @Fintype.card
        {e : section13ReducedEdge family Delta G //
          (section13ReducedComposableGraph family Delta G).left e = a ∧
            P ((section13ReducedComposableGraph family Delta G).label e)}
        (Fintype.ofFinite _) =
      family.T Delta *
        @Fintype.card {e : G.Edge // G.left e = a ∧ P (G.label e)} (Fintype.ofFinite _) := by
  classical
  let equiv :
      {e : section13ReducedEdge family Delta G //
          (section13ReducedComposableGraph family Delta G).left e = a ∧
            P ((section13ReducedComposableGraph family Delta G).label e)} ≃
        Sigma fun e : {e : G.Edge // G.left e = a ∧ P (G.label e)} =>
          section13ReducedEdgeOverOriginal family Delta G e.1 :=
    { toFun := fun x => by
        rcases x with ⟨⟨bi, incoming, mult⟩, hcond⟩
        rcases bi with ⟨b, i⟩
        rcases incoming with ⟨e, hright⟩
        cases hright
        exact ⟨⟨e, hcond⟩, ⟨i, mult⟩⟩
      invFun := fun x => by
        rcases x with ⟨e, i, mult⟩
        exact ⟨⟨⟨G.right e.1, i⟩, ⟨⟨e.1, rfl⟩, mult⟩⟩, e.2⟩
      left_inv := by
        intro x
        rcases x with ⟨⟨bi, incoming, mult⟩, hcond⟩
        rcases bi with ⟨b, i⟩
        rcases incoming with ⟨e, hright⟩
        cases hright
        rfl
      right_inv := by
        intro x
        rcases x with ⟨e, i, mult⟩
        rfl }
  have hcard :
      Fintype.card
          {e : section13ReducedEdge family Delta G //
            (section13ReducedComposableGraph family Delta G).left e = a ∧
              P ((section13ReducedComposableGraph family Delta G).label e)} =
        family.T Delta *
          Fintype.card {e : G.Edge // G.left e = a ∧ P (G.label e)} := by
    calc
      Fintype.card
          {e : section13ReducedEdge family Delta G //
            (section13ReducedComposableGraph family Delta G).left e = a ∧
              P ((section13ReducedComposableGraph family Delta G).label e)}
          = Fintype.card
              (Sigma fun e : {e : G.Edge // G.left e = a ∧ P (G.label e)} =>
                section13ReducedEdgeOverOriginal family Delta G e.1) :=
            Fintype.card_congr equiv
      _ = ∑ e : {e : G.Edge // G.left e = a ∧ P (G.label e)},
            Fintype.card (section13ReducedEdgeOverOriginal family Delta G e.1) :=
            Fintype.card_sigma
      _ = ∑ _e : {e : G.Edge // G.left e = a ∧ P (G.label e)}, family.T Delta := by
            simp [section13ReducedEdgeOverOriginal_card]
      _ = family.T Delta *
            Fintype.card {e : G.Edge // G.left e = a ∧ P (G.label e)} := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [Subsingleton.elim (Fintype.ofFinite _)
        (id (Subtype.fintype _) :
          Fintype {e : section13ReducedEdge family Delta G //
            (section13ReducedComposableGraph family Delta G).left e = a ∧
              P ((section13ReducedComposableGraph family Delta G).label e)}),
      Subsingleton.elim (Fintype.ofFinite _)
        (id (Subtype.fintype _) :
          Fintype {e : G.Edge // G.left e = a ∧ P (G.label e)})]
  exact hcard

/-- Right-degree reduction (§13) preserves the outer tree geometry: from
`data : RMRROuterUniformData B` this builds the geometry of
`section13RMRRReducedAlgorithm family Delta B hlt`.  Every field is copied except the per-label
fiber multiplicity, which becomes `T(Δ) · m`. -/
noncomputable def section13InheritOuterBundle
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (B : RMRRConstructionAlgorithm)
    (hlt : rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
      B.quality.deltaMin < 1)
    (data : RMRROuterUniformData B) :
    RMRROuterUniformData (section13RMRRReducedAlgorithm family Delta B hlt) where
  Omega := data.Omega
  omegaFintype := data.omegaFintype
  omegaDecEq := data.omegaDecEq
  omega_card_le_degLeft := by
    dsimp [section13RMRRReducedAlgorithm, rightDegreeReducedRMParams]
    exact le_trans data.omega_card_le_degLeft
      (Nat.le_mul_of_pos_left B.params.degLeft (family.T_pos Delta))
  readerOmega := fun tuple ξ => data.readerOmega tuple ξ
  readerOmega_injective := fun tuple => data.readerOmega_injective tuple
  readerOmega_surjective := fun tuple => data.readerOmega_surjective tuple
  treeShape := fun tuple a => data.treeShape tuple a
  treeShape_depth_eq := fun tuple a => data.treeShape_depth_eq tuple a
  omegaToLeafEquiv := fun tuple a => data.omegaToLeafEquiv tuple a
  outLabelFiberMult := family.T Delta * data.outLabelFiberMult
  outLabelFiberMult_pos := Nat.mul_pos (family.T_pos Delta) data.outLabelFiberMult_pos
  outLabelFiber_card_eq_mult := by
    -- Count over the reduced graph, whose edges keep the left endpoint and label of the original
    -- edge: `section13ReducedComposableGraph_predFiberCard` gives `T(Δ)` times the original fiber,
    -- which is `data.outLabelFiberMult` by `outLabelFiber_card_eq_mult`.
    classical
    intro tuple a xi
    set G := (B.instanceOf tuple).evalGraph.graph with hG
    -- `section13ReducedComposableGraph family Delta G` is written out rather than named by a
    -- `let`, so that `rw` matches it against the unfolded forms in `hred` and in the goal.
    -- The nested fiber `{e_out // P e_out.1}` is equivalent to the flat conjunction.
    let bridge : ∀ {SA SB : FunctionDomain} (H : ComposableConstraintGraph SA SB)
        (rom : H.Omega → data.Omega) (a' : H.A),
        {e_out : {e : H.Edge // H.left e = a'} // rom (H.label e_out.1) = xi} ≃
          {e : H.Edge // H.left e = a' ∧ rom (H.label e) = xi} :=
      fun H rom a' =>
        { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := by rintro ⟨⟨e, hl⟩, hx⟩; rfl
          right_inv := by rintro ⟨e, hl, hx⟩; rfl }
    -- Original fiber count.  The two `Fintype.card`s are on the same type with different
    -- `Decidable`-derived instances, which `convert … using 2` identifies.
    have horig : data.outLabelFiberMult =
        Fintype.card {e : G.Edge // G.left e = a ∧ data.readerOmega tuple (G.label e) = xi} := by
      rw [← data.outLabelFiber_card_eq_mult tuple a xi]
      convert Fintype.card_congr (bridge G (data.readerOmega tuple) a) using 2
    -- Reduced fiber count, restated with the `classical` instances that `horig` uses
    -- (`section13ReducedComposableGraph_predFiberCard` is stated with `Fintype.ofFinite`).
    -- `e1`, `e2` take their `Fintype` instance as an explicit argument, so `rw [e1]` fills it by
    -- unification; `convert` would leave `Subsingleton` goals under the product `T(Δ) * ·`.
    have hred := section13ReducedComposableGraph_predFiberCard family Delta G a
      (fun ω => data.readerOmega tuple ω = xi)
    have hred' :
        Fintype.card {e : (section13ReducedComposableGraph family Delta G).Edge //
            (section13ReducedComposableGraph family Delta G).left e = a ∧
              data.readerOmega tuple ((section13ReducedComposableGraph family Delta G).label e) = xi}
        = family.T Delta *
          Fintype.card {e : G.Edge // G.left e = a ∧ data.readerOmega tuple (G.label e) = xi} := by
      have e1 : ∀ i1 : Fintype {e : (section13ReducedComposableGraph family Delta G).Edge //
              (section13ReducedComposableGraph family Delta G).left e = a ∧
                data.readerOmega tuple ((section13ReducedComposableGraph family Delta G).label e) = xi},
          @Fintype.card {e : (section13ReducedComposableGraph family Delta G).Edge //
              (section13ReducedComposableGraph family Delta G).left e = a ∧
                data.readerOmega tuple ((section13ReducedComposableGraph family Delta G).label e) = xi} i1
            = @Fintype.card {e : (section13ReducedComposableGraph family Delta G).Edge //
                (section13ReducedComposableGraph family Delta G).left e = a ∧
                  data.readerOmega tuple ((section13ReducedComposableGraph family Delta G).label e) = xi}
                (Fintype.ofFinite _) :=
        fun i1 => congrArg (@Fintype.card _) (Subsingleton.elim i1 _)
      have e2 : ∀ i2 : Fintype {e : G.Edge // G.left e = a ∧ data.readerOmega tuple (G.label e) = xi},
          @Fintype.card {e : G.Edge // G.left e = a ∧ data.readerOmega tuple (G.label e) = xi}
              (Fintype.ofFinite _)
            = @Fintype.card {e : G.Edge // G.left e = a ∧ data.readerOmega tuple (G.label e) = xi} i2 :=
        fun i2 => congrArg (@Fintype.card _) (Subsingleton.elim _ i2)
      -- Term mode: `rw`'s motive check does not unfold `section13RMRRReducedAlgorithm` far enough
      -- to identify the type of `tuple` at `B` with that at the reduction.
      exact (e1 _).trans (hred.trans (congrArg (family.T Delta * ·) (e2 _)))
    -- Combine, in term mode for the same reason.
    have hnested :
        Fintype.card {e_out : {e : (section13ReducedComposableGraph family Delta G).Edge //
              (section13ReducedComposableGraph family Delta G).left e = a} //
            data.readerOmega tuple ((section13ReducedComposableGraph family Delta G).label e_out.1) = xi}
        = family.T Delta * data.outLabelFiberMult :=
      (Fintype.card_congr (bridge (section13ReducedComposableGraph family Delta G)
        (data.readerOmega tuple) a)).trans (hred'.trans (congrArg (family.T Delta * ·) horig.symm))
    -- Match against the goal, whose `Fintype` instance is the structural one (`decEqA`); it is
    -- definitionally equal to the `classical` one.  Passing through `Nat.card`, with no type
    -- annotation on `h3`, lets the final `exact` pick up the goal's instance by unification.
    have h3 := Nat.card_eq_fintype_card.trans hnested
    exact Nat.card_eq_fintype_card.symm.trans h3
  pointSpec := fun tuple a leaf h => data.pointSpec tuple a leaf h
  valueEquiv := data.valueEquiv
  targetEvalPoints := fun tuple bi j => data.targetEvalPoints tuple bi.1 j
  eval_targetEvalPoints := by
    intro tuple bi σ j
    exact data.eval_targetEvalPoints tuple bi.1 σ j
  leafEvalOf := fun tuple a σ leaf h => data.leafEvalOf tuple a σ leaf h
  sat_iff_allLeavesAgree := by
    intro tuple a σ
    exact data.sat_iff_allLeavesAgree tuple a σ
  completion_nodeVal_to_sat := by
    intro tuple a msg nodeVal hcons
    exact data.completion_nodeVal_to_sat tuple a msg nodeVal hcons
  leafProjSurj := by
    -- The reduction keeps the left side, so projection surjectivity is copied.
    intro tuple a g
    exact data.leafProjSurj tuple a g
  -- The reduction keeps the target domain; the constant message is copied.
  targetConstantMsg := fun v => data.targetConstantMsg v
  targetConstantMsg_apply := fun v p => data.targetConstantMsg_apply v p

/-- Right-degree reduction preserves the Def 7.5 graph-label evaluation law: if `data`
satisfies `RMRROuterGraphLabelEvalLaw B data`, then `section13InheritOuterBundle … data` satisfies
it for the reduced algorithm.  The reduction keeps the labels and the projection, and the
geometry copies `readerOmega`, `omegaToLeafEquiv`, `pointSpec` and `leafEvalOf`. -/
theorem section13InheritOuterBundle_graphLabelEvalLaw
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (B : RMRRConstructionAlgorithm)
    (hlt : rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
      B.quality.deltaMin < 1)
    (data : RMRROuterUniformData B)
    (hlaw : RMRROuterGraphLabelEvalLaw B data) :
    RMRROuterGraphLabelEvalLaw
      (section13RMRRReducedAlgorithm family Delta B hlt)
      (section13InheritOuterBundle family Delta B hlt data) := by
  intro tuple a σ ξ h
  exact hlaw tuple a σ ξ h

/-- The outer tree geometry of the final §9.1 outer algorithm
`section13RMRRReducedAlgorithm family Delta (switchingSidesAlgorithm A dat hlt) hlt2`: the
switching-sides geometry `switchBundle` transferred through `section13InheritOuterBundle`.  The
arguments are those of `switchBundle`: a constant-message map, an injective value extractor
`valueAt`, the value identification `valueEquiv`, and the ancestor points `pointSpecData`
(equal to the input RM-LR's `leftProjPoints` by `hpoint`). -/
noncomputable def section91GenuineOuterBundle
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (A : RMLeftReaderConstructionAlgorithm) (dat : SwitchingSidesData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (hlt2 : rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
      (switchingSidesAlgorithm A dat hlt).quality.deltaMin < 1)
    (constMsg : dat.sigmaAFixed.Value → dat.sigmaAFixed.Decoded)
    (hconstMsg : ∀ (v : dat.sigmaAFixed.Value) (p : dat.sigmaAFixed.Point),
      (constMsg v).1 p = v)
    (valueAt : ∀ _tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point,
      A.targetDomain.Decoded → dat.sigmaAFixed.Value)
    (hvalue : ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
      (r r' : A.targetDomain.Decoded),
      valueAt tuple r = valueAt tuple r' → r = r')
    (valueEquiv : dat.sigmaAFixed.Value ≃ A.sourceDomain.Value)
    (heval : ∀ tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point,
      (switchingSidesAlgorithm A dat hlt).outerUniform.targetEvalValueEquiv tuple = valueEquiv)
    (pointSpecData :
      ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
        (_a : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.A),
        (swapTreeShape (A.instanceOf tuple).evalGraph (dat.enum tuple)).Leaf →
          Fin (switchingSidesAlgorithm A dat hlt).params.depth → dat.sigmaAFixed.Point)
    (hpoint :
      ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
        (a : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.A)
        (leaf : (swapTreeShape (A.instanceOf tuple).evalGraph (dat.enum tuple)).Leaf)
        (h0 : Fin (switchingSidesAlgorithm A dat hlt).params.depth),
        pointSpecData tuple a leaf h0 =
          (FunctionDomain.pointEquivOfEq (dat.sigmaA_uniform tuple))
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.graph.left
                ((dat.enum tuple).incomingEdge
                  (transportGraphAEquiv (switchBundleSwapReader A dat hlt tuple)
                    (dat.sigmaA_uniform tuple) a)
                  ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph
                    (dat.enum tuple)).symm leaf)))
              ((A.instanceOf tuple).evalGraph.graph.label
                ((dat.enum tuple).incomingEdge
                  (transportGraphAEquiv (switchBundleSwapReader A dat hlt tuple)
                    (dat.sigmaA_uniform tuple) a)
                  ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph
                    (dat.enum tuple)).symm leaf))))) :
    RMRROuterUniformData
      (section13RMRRReducedAlgorithm family Delta (switchingSidesAlgorithm A dat hlt) hlt2) :=
  section13InheritOuterBundle family Delta (switchingSidesAlgorithm A dat hlt) hlt2
    (switchBundle A dat hlt constMsg hconstMsg valueAt hvalue valueEquiv heval pointSpecData hpoint)

/-- The switching-sides geometry `switchBundle` satisfies the Def 7.5 graph-label evaluation
law, provided the value extractor is compatible with the projection encoding
(`hvalueAtEncode : valueAt (leftProjEncode v) = valueEquivOfEq … v`).  This is
`switchBundle_graphProj_pointSpec_eq_leafEvalOf`. -/
theorem switchBundle_graphLabelEvalLaw
    (A : RMLeftReaderConstructionAlgorithm) (dat : SwitchingSidesData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (constMsg : dat.sigmaAFixed.Value → dat.sigmaAFixed.Decoded)
    (hconstMsg : ∀ (v : dat.sigmaAFixed.Value) (p : dat.sigmaAFixed.Point),
      (constMsg v).1 p = v)
    (valueAt : ∀ _tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point,
      A.targetDomain.Decoded → dat.sigmaAFixed.Value)
    (hvalue : ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
      (r r' : A.targetDomain.Decoded),
      valueAt tuple r = valueAt tuple r' → r = r')
    (valueEquiv : dat.sigmaAFixed.Value ≃ A.sourceDomain.Value)
    (heval : ∀ tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point,
      (switchingSidesAlgorithm A dat hlt).outerUniform.targetEvalValueEquiv tuple = valueEquiv)
    (pointSpecData :
      ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
        (_a : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.A),
        (swapTreeShape (A.instanceOf tuple).evalGraph (dat.enum tuple)).Leaf →
          Fin (switchingSidesAlgorithm A dat hlt).params.depth → dat.sigmaAFixed.Point)
    (hpoint :
      ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
        (a : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.A)
        (leaf : (swapTreeShape (A.instanceOf tuple).evalGraph (dat.enum tuple)).Leaf)
        (h0 : Fin (switchingSidesAlgorithm A dat hlt).params.depth),
        pointSpecData tuple a leaf h0 =
          (FunctionDomain.pointEquivOfEq (dat.sigmaA_uniform tuple))
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.graph.left
                ((dat.enum tuple).incomingEdge
                  (transportGraphAEquiv (switchBundleSwapReader A dat hlt tuple)
                    (dat.sigmaA_uniform tuple) a)
                  ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph
                    (dat.enum tuple)).symm leaf)))
              ((A.instanceOf tuple).evalGraph.graph.label
                ((dat.enum tuple).incomingEdge
                  (transportGraphAEquiv (switchBundleSwapReader A dat hlt tuple)
                    (dat.sigmaA_uniform tuple) a)
                  ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph
                    (dat.enum tuple)).symm leaf)))))
    (hvalueAtEncode :
      ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
        (v : (A.instanceOf tuple).SigmaA.Value),
        valueAt tuple (A.leftProjEncode tuple v) =
          FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple) v) :
    RMRROuterGraphLabelEvalLaw (switchingSidesAlgorithm A dat hlt)
      (switchBundle A dat hlt constMsg hconstMsg valueAt hvalue valueEquiv heval pointSpecData
        hpoint) := by
  intro tuple a σ ξ h
  exact switchBundle_graphProj_pointSpec_eq_leafEvalOf A dat hlt constMsg hconstMsg
    valueAt hvalue valueEquiv heval pointSpecData hpoint hvalueAtEncode tuple a σ ξ h

/-- The final §9.1 outer geometry `section91GenuineOuterBundle` satisfies the Def 7.5
graph-label evaluation law, under the compatibility hypothesis `hvalueAtEncode` of
`switchBundle_graphLabelEvalLaw`. -/
theorem section91GenuineOuterBundle_graphLabelEvalLaw
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (A : RMLeftReaderConstructionAlgorithm) (dat : SwitchingSidesData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (hlt2 : rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
      (switchingSidesAlgorithm A dat hlt).quality.deltaMin < 1)
    (constMsg : dat.sigmaAFixed.Value → dat.sigmaAFixed.Decoded)
    (hconstMsg : ∀ (v : dat.sigmaAFixed.Value) (p : dat.sigmaAFixed.Point),
      (constMsg v).1 p = v)
    (valueAt : ∀ _tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point,
      A.targetDomain.Decoded → dat.sigmaAFixed.Value)
    (hvalue : ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
      (r r' : A.targetDomain.Decoded),
      valueAt tuple r = valueAt tuple r' → r = r')
    (valueEquiv : dat.sigmaAFixed.Value ≃ A.sourceDomain.Value)
    (heval : ∀ tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point,
      (switchingSidesAlgorithm A dat hlt).outerUniform.targetEvalValueEquiv tuple = valueEquiv)
    (pointSpecData :
      ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
        (_a : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.A),
        (swapTreeShape (A.instanceOf tuple).evalGraph (dat.enum tuple)).Leaf →
          Fin (switchingSidesAlgorithm A dat hlt).params.depth → dat.sigmaAFixed.Point)
    (hpoint :
      ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
        (a : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.A)
        (leaf : (swapTreeShape (A.instanceOf tuple).evalGraph (dat.enum tuple)).Leaf)
        (h0 : Fin (switchingSidesAlgorithm A dat hlt).params.depth),
        pointSpecData tuple a leaf h0 =
          (FunctionDomain.pointEquivOfEq (dat.sigmaA_uniform tuple))
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.graph.left
                ((dat.enum tuple).incomingEdge
                  (transportGraphAEquiv (switchBundleSwapReader A dat hlt tuple)
                    (dat.sigmaA_uniform tuple) a)
                  ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph
                    (dat.enum tuple)).symm leaf)))
              ((A.instanceOf tuple).evalGraph.graph.label
                ((dat.enum tuple).incomingEdge
                  (transportGraphAEquiv (switchBundleSwapReader A dat hlt tuple)
                    (dat.sigmaA_uniform tuple) a)
                  ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph
                    (dat.enum tuple)).symm leaf)))))
    (hvalueAtEncode :
      ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
        (v : (A.instanceOf tuple).SigmaA.Value),
        valueAt tuple (A.leftProjEncode tuple v) =
          FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple) v) :
    RMRROuterGraphLabelEvalLaw
      (section13RMRRReducedAlgorithm family Delta (switchingSidesAlgorithm A dat hlt) hlt2)
      (section91GenuineOuterBundle family Delta A dat hlt hlt2 constMsg hconstMsg
        valueAt hvalue valueEquiv heval pointSpecData hpoint) := by
  exact section13InheritOuterBundle_graphLabelEvalLaw family Delta
    (switchingSidesAlgorithm A dat hlt) hlt2
    (switchBundle A dat hlt constMsg hconstMsg valueAt hvalue valueEquiv heval pointSpecData hpoint)
    (switchBundle_graphLabelEvalLaw A dat hlt constMsg hconstMsg
      valueAt hvalue valueEquiv heval pointSpecData hpoint hvalueAtEncode)

end

end
end PCP.MRTwoQuery
