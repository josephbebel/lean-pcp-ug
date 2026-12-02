import PCP.MRTwoQuery.Section9.OuterTreeReader
import PCP.MRTwoQuery.SwitchingSides

/-!
# The §9.1 outer tree geometry at the switching-sides level

The outer RM-RR (Reed–Muller right-reader) of §9.1 of Moshkovitz–Raz (MR), "Two Query PCP with
Sub-Constant Error", is obtained from an RM-LR (Reed–Muller left-reader) by switching sides
(Lemma 8.6, proved in §14) and then reducing the right degree (Lemma 8.5).  This file constructs
the outer tree geometry `RMRROuterUniformData` (Definition 7.5) of the switched algorithm
`switchingSidesAlgorithm A dat hlt` (`switchBundle`), and proves its graph-label evaluation
identity `switchBundle_graphProj_pointSpec_eq_leafEvalOf`.
`PCP.MRTwoQuery.Section9.OuterRMRRBundle` transfers both through the right-degree reduction.

The fields of `switchBundle` are as follows.

* Tree: the depth-1 swap tree `swapTreeShape (A.instanceOf tuple).evalGraph (dat.enum tuple)`,
  whose branches are the labels `Ω̄ = (dat.enum tuple).OmegaBar`, with the leaf bijection
  `swapOmegaToLeafEquiv` precomposed with `(dat.omegaBarEquiv tuple).symm`.
* Satisfaction (`leafEvalOf`, `sat_iff_allLeavesAgree`): `transport_graph_sat` removes the cast of
  the switching-sides construction, the switched graph's `sat` is `swapSatPred`, and
  `swapSat_iff_allLeavesAgree_valueIn` applies with an injective value extractor
  `valueAt tuple : A.targetDomain.Decoded → dat.sigmaAFixed.Value`.  The extractor is needed
  because the projections of the swap graph land in the input target `A.targetDomain`, whereas
  `leafEvalOf` lands in the value type of the swapped left alphabet `dat.sigmaAFixed`.
* Evaluation (`valueEquiv`, `targetEvalPoints`, `eval_targetEvalPoints`): read off the
  algorithm's `outerUniform` record (`switchingSidesOuterUniform_residual`).  Its
  `targetEvalValueEquiv` depends on the tuple, so a tuple-independent `valueEquiv` is supplied
  together with the equalities `heval`.
* Fiber multiplicity (`outLabelFiberMult`): each label fiber of the swap graph is a single edge
  (`switchBundle_outLabelFiberCard`), so the multiplicity is `1`.
* Completion (`completion_nodeVal_to_sat`, Def 7.5(5)): the constant function-space assignment
  reading a given message satisfies the swap predicate and projects to that message at every
  leaf.
* Projection surjectivity (`leafProjSurj`, Def 7.5(3)): the alphabet is a function space, so every
  family of messages is the projection of the assignment that reads it.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

-- The `Fintype (dat.enum tuple).OmegaBar` instances below are bound with `letI`: they must be
-- definitionally equal to the structure field `omegaFintype`, which `haveI` does not provide.
set_option linter.style.haveILetI false

open RegularTreeShape

variable (A : RMLeftReaderConstructionAlgorithm) (dat : SwitchingSidesData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)

/-- `outer` denotes the switching-sides RM-RR algorithm `switchingSidesAlgorithm A dat hlt`. -/
local notation "outer" => switchingSidesAlgorithm A dat hlt

/-- The §14 swap right reader built from the input RM-LR at `tuple`, before the cast
`dat.sigmaA_uniform` that makes it an instance of `switchingSidesAlgorithm`.  Its graph carries
`swapSatPred` and `swapProj`. -/
@[reducible] def switchBundleSwapReader
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) :
    RightReaderLDRC A.sourceDomain (A.instanceOf tuple).SigmaA A.tupleArity A.tupleCount tuple :=
  swapReader (A.instanceOf tuple) (dat.enum tuple) (dat.sat_trivial tuple)
    (by rw [A.output_quality_eq tuple]; exact hlt)

open Classical

/-- In the switched graph, each left vertex `a` has exactly one edge whose label corresponds to a
given `xi : dat.omegaBar` under `labelEquiv`.  The fiber is equivalent to
`{e // left e = a ∧ label e = labelEquiv.symm xi}`, which has one element by
`swapReader_labelFiberCard` and `transport_labelFiberCard`. -/
theorem switchBundle_outLabelFiberCard
    (tuple : Fin (switchingSidesAlgorithm A dat hlt).tupleCount →
      Fin (switchingSidesAlgorithm A dat hlt).tupleArity →
      (switchingSidesAlgorithm A dat hlt).sourceDomain.Point)
    (a : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.A)
    (xi : dat.omegaBar) :
    Fintype.card
        {e_out : {e_out : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.Edge //
            ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.left e_out = a} //
          (switchingSidesAlgorithm A dat hlt).outerUniform.labelEquiv tuple
              (((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.label e_out.1)
            = xi}
        = 1 := by
  classical
  let : DecidableEq dat.omegaBar := dat.omegaBarDecEq
  -- `let` rather than `set`, so that the abbreviations are not folded inside the predicate.
  let G := ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph
  let le := (switchingSidesAlgorithm A dat hlt).outerUniform.labelEquiv tuple
  -- The nested fiber is equivalent to the flat one:
  -- `le (label e) = xi ↔ label e = le.symm xi`.
  have equiv :
      {e_out : {e_out : G.Edge // G.left e_out = a} // le (G.label e_out.1) = xi} ≃
        {e : G.Edge // G.left e = a ∧ G.label e = le.symm xi} :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2, by
        exact le.eq_symm_apply.mpr x.2⟩⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, by
        rw [x.2.2]; exact Equiv.apply_symm_apply le xi⟩
      left_inv := by rintro ⟨⟨e, hl⟩, hx⟩; rfl
      right_inv := by rintro ⟨e, hl, hx⟩; rfl }
  -- The flat fiber is a single edge, transported through the cast.
  have hflat :
      @Fintype.card {e : G.Edge // G.left e = a ∧ G.label e = le.symm xi}
        (@Subtype.fintype _ _ (Classical.decPred _) G.fintypeEdge) = 1 :=
    transport_labelFiberCard (switchBundleSwapReader A dat hlt tuple)
      (dat.sigmaA_uniform tuple) 1
      (fun a' ξ' => by
        rw [Subsingleton.elim (@Subtype.fintype _ _ (Classical.decPred _)
              (switchBundleSwapReader A dat hlt tuple).evalGraph.graph.fintypeEdge)
            (Fintype.ofFinite _)]
        exact swapReader_labelFiberCard (A.instanceOf tuple) (dat.enum tuple)
          (dat.sat_trivial tuple) _ a' ξ')
      a (le.symm xi)
  -- The cardinality does not depend on the `Fintype` instance.
  have hbridge :
      Fintype.card {e_out : {e_out : G.Edge // G.left e_out = a} // le (G.label e_out.1) = xi}
        = @Fintype.card {e : G.Edge // G.left e = a ∧ G.label e = le.symm xi}
            (@Subtype.fintype _ _ (Classical.decPred _) G.fintypeEdge) := by
    rw [Fintype.card_congr equiv]
    congr 1
    exact Subsingleton.elim _ _
  show Fintype.card {e_out : {e_out : G.Edge // G.left e_out = a} // le (G.label e_out.1) = xi} = 1
  rw [hbridge]; exact hflat

/-- The outer tree geometry `RMRROuterUniformData` of the switching-sides algorithm
`switchingSidesAlgorithm A dat hlt`, with the fields described in the module docstring.

Its parameters are:
* `valueAt tuple : A.targetDomain.Decoded → dat.sigmaAFixed.Value`, injective by `hvalue`, which
  turns depth-1 swap satisfaction into consistency of a value table (Def 7.5(1));
* `valueEquiv : dat.sigmaAFixed.Value ≃ A.sourceDomain.Value`, equal by `heval` to the
  algorithm's `targetEvalValueEquiv` at every tuple (the Def 7.5(4) value identification);
* `pointSpecData`, the ancestor points, equal by `hpoint` to the input RM-LR's `leftProjPoints`;
* `constMsg`, with `hconstMsg`, the constant message of each value in the target domain. -/
noncomputable def switchBundle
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
      (switchingSidesAlgorithm A dat hlt).outerUniform.targetEvalValueEquiv tuple
      = valueEquiv)
    (pointSpecData :
      ∀ (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
        (_a : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.A),
        (swapTreeShape (A.instanceOf tuple).evalGraph (dat.enum tuple)).Leaf →
          Fin (switchingSidesAlgorithm A dat hlt).params.depth → dat.sigmaAFixed.Point)
    -- `hpoint`: the ancestor point of a leaf (the incoming-edge index
    -- `i = swapOmegaToLeafEquiv.symm leaf`) is the point `leftProjPoints (left e) (label e)` of the
    -- `i`-th incoming edge `e` read by the input RM-LR, cast from `Σ_A` to `dat.sigmaAFixed`.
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
    RMRROuterUniformData (switchingSidesAlgorithm A dat hlt) where
  Omega := dat.omegaBar
  omegaFintype := dat.omegaBarFintype
  omegaDecEq := dat.omegaBarDecEq
  omega_card_le_degLeft := by
    rw [dat.omegaBar_card_eq]
    rfl
  readerOmega := fun tuple ξ =>
    (switchingSidesAlgorithm A dat hlt).outerUniform.labelEquiv tuple ξ
  readerOmega_injective := fun tuple =>
    ((switchingSidesAlgorithm A dat hlt).outerUniform.labelEquiv tuple).injective
  readerOmega_surjective := fun tuple =>
    ((switchingSidesAlgorithm A dat hlt).outerUniform.labelEquiv tuple).surjective
  treeShape := fun tuple _a => swapTreeShape (A.instanceOf tuple).evalGraph (dat.enum tuple)
  treeShape_depth_eq := fun _tuple _a => rfl
  omegaToLeafEquiv := fun tuple _a =>
    (dat.omegaBarEquiv tuple).symm.trans
      (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple))
  -- Fiber multiplicity.  For a left vertex `a` of the swap graph and a label `ξ ∈ Ω̄`, the unique
  -- edge is `enum.incomingEdge a ξ`, so the multiplicity is `1`.  Right-degree reduction
  -- multiplies it by `T(Δ)` (`section13InheritOuterBundle`).
  outLabelFiberMult := 1
  outLabelFiberMult_pos := Nat.one_pos
  outLabelFiber_card_eq_mult := by
    -- The Def 7.5(2) count law, by `switchBundle_outLabelFiberCard`.
    intro tuple a xi
    convert switchBundle_outLabelFiberCard A dat hlt tuple a xi using 1
    congr 1
    exact Subsingleton.elim _ _
  pointSpec := pointSpecData
  valueEquiv := valueEquiv
  targetEvalPoints := fun tuple b j =>
    (switchingSidesAlgorithm A dat hlt).outerUniform.targetEvalPoints tuple b j
  eval_targetEvalPoints := by
    intro tuple b σ j
    rw [(switchingSidesAlgorithm A dat hlt).outerUniform.eval_targetEvalPoints tuple b σ j,
      heval tuple]
  leafEvalOf := fun tuple a σ leaf h =>
    swapLeafEvalOfIn (A.instanceOf tuple).evalGraph (dat.enum tuple) (valueAt tuple)
      (transportGraphAEquiv (switchBundleSwapReader A dat hlt tuple) (dat.sigmaA_uniform tuple) a)
      (transportSigmaAEquiv (switchBundleSwapReader A dat hlt tuple) (dat.sigmaA_uniform tuple) σ)
      leaf h
  sat_iff_allLeavesAgree := by
    intro tuple a σ
    exact Iff.trans
      (transport_graph_sat (switchBundleSwapReader A dat hlt tuple) (dat.sigmaA_uniform tuple) a σ)
      (swapSat_iff_allLeavesAgree_valueIn (A.instanceOf tuple).evalGraph (dat.enum tuple)
        (valueAt tuple) (hvalue tuple) _ _)
  -- Def 7.5(5) completion: the constant assignment built below satisfies the swap predicate and
  -- recovers the given message under each leaf projection.
  completion_nodeVal_to_sat := by
    intro tuple a msg nodeVal _hpin
    letI : Fintype (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaFintype
    letI : DecidableEq (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaDecEq
    -- The constant function-space assignment, each of whose leaf restrictions reads `msg`
    -- (transported into the swap left alphabet `Ω̄ → Σ_A`).
    refine ⟨(transportSigmaAEquiv (switchBundleSwapReader A dat hlt tuple)
        (dat.sigmaA_uniform tuple)).symm
        ⟨fun p => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) msg).1 p.2,
          fun w => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) msg).2⟩,
        ?_, ?_⟩
    · -- Satisfaction.  After removing the cast (`transport_graph_sat`), `swapSatPred` is
      -- agreement of the input-graph projections at all leaves.  By `proj_leftProjValue` each
      -- projection is `leftProjEncode` of the assignment at the edge's `leftProjPoints`, which by
      -- `hpoint` and the depth-0 hypothesis `_hpin` is the common root value `nodeVal`.
      refine (transport_graph_sat (switchBundleSwapReader A dat hlt tuple)
          (dat.sigmaA_uniform tuple) a _).2 ?_
      rw [Equiv.apply_symm_apply]
      show swapSatPred (A.instanceOf tuple).evalGraph (dat.enum tuple) _ _
      refine (swapSatPred_iff_allLeavesAgree _ _ _ _).mpr ?_
      intro i i'
      set a' := (transportGraphAEquiv (switchBundleSwapReader A dat hlt tuple)
          (dat.sigmaA_uniform tuple)) a with ha'
      rw [A.proj_leftProjValue tuple
            ((A.instanceOf tuple).evalGraph.graph.left ((dat.enum tuple).incomingEdge a' i)) _
            ((A.instanceOf tuple).evalGraph.graph.label ((dat.enum tuple).incomingEdge a' i)),
          A.proj_leftProjValue tuple
            ((A.instanceOf tuple).evalGraph.graph.left ((dat.enum tuple).incomingEdge a' i')) _
            ((A.instanceOf tuple).evalGraph.graph.label ((dat.enum tuple).incomingEdge a' i'))]
      congr 1
      -- Depth `1`, so index `0` is the root.
      have hd0 : (0 : ℕ) < (switchingSidesAlgorithm A dat hlt).params.depth := by
        rw [show (switchingSidesAlgorithm A dat hlt).params.depth = 1 from rfl]; norm_num
      -- The value read at each edge is `msg` at the ancestor point of its leaf.
      have hval : ∀ j : (dat.enum tuple).OmegaBar,
          (fnRestrict
              (⟨fun p => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) msg).1 p.2,
                fun w => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) msg).2⟩ :
                (swapSigmaA (A.instanceOf tuple).evalGraph (dat.enum tuple)).Decoded) j).1
              (A.leftProjPoints tuple
                ((A.instanceOf tuple).evalGraph.graph.left ((dat.enum tuple).incomingEdge a' j))
                ((A.instanceOf tuple).evalGraph.graph.label ((dat.enum tuple).incomingEdge a' j)))
            = (FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple).symm)
                (msg.1 (pointSpecData tuple a
                  ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)) j)
                  ⟨0, hd0⟩)) := by
        intro j
        show ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) msg).1
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.graph.left ((dat.enum tuple).incomingEdge a' j))
              ((A.instanceOf tuple).evalGraph.graph.label ((dat.enum tuple).incomingEdge a' j))) = _
        refine (FunctionDomain.decodedEquivOfEq_apply (dat.sigmaA_uniform tuple).symm msg _).trans ?_
        congr 1
        rw [hpoint tuple a ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)) j)
            ⟨0, hd0⟩, FunctionDomain.pointEquivOfEq_symm_symm, Equiv.symm_apply_apply]
      -- By `_hpin` at depth 0, `msg` takes the same value at the ancestor points of all leaves
      -- (the root node has prefix domain `Fin 0`, so it does not depend on the leaf).
      have hpinAgree : ∀ ξ ξ' : (swapTreeShape (A.instanceOf tuple).evalGraph (dat.enum tuple)).Leaf,
          msg.1 (pointSpecData tuple a ξ ⟨0, hd0⟩) = msg.1 (pointSpecData tuple a ξ' ⟨0, hd0⟩) := by
        intro ξ ξ'
        rw [_hpin ξ ⟨0, hd0⟩, _hpin ξ' ⟨0, hd0⟩]
        congr 1
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext jj
        exact absurd jj.2 (Nat.not_lt_zero jj.1)
      exact (hval i).trans
        (((congrArg (FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple).symm)
            (hpinAgree ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)) i)
              ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)) i'))).trans
          (hval i').symm))
    · -- Projection recovery: every leaf restriction of the constant assignment is `msg`.
      intro ξ
      change ((dat.sigmaA_uniform tuple) ▸ switchBundleSwapReader A dat hlt tuple).evalGraph.graph.proj
        a _ ξ = msg
      rw [transport_graph_proj (switchBundleSwapReader A dat hlt tuple)
            (dat.sigmaA_uniform tuple) a _ ξ]
      rw [Equiv.apply_symm_apply]
      show (FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple))
          (fnRestrict
            (⟨fun p => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) msg).1 p.2,
              fun w => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) msg).2⟩ :
              (switchBundleSwapReader A dat hlt tuple).SigmaA.Decoded)
            (transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
              (dat.sigmaA_uniform tuple) ξ)) = msg
      have hfn :
          fnRestrict
            (⟨fun p => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) msg).1 p.2,
              fun w => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) msg).2⟩ :
              (switchBundleSwapReader A dat hlt tuple).SigmaA.Decoded)
            (transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
              (dat.sigmaA_uniform tuple) ξ)
            = (FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) msg := by
        apply Subtype.ext; funext p; rfl
      rw [hfn]
      -- `decodedEquivOfEq h ∘ decodedEquivOfEq h.symm = id`.
      have hid : ∀ {D E : FunctionDomain} (h : D = E) (x : E.Decoded),
          (FunctionDomain.decodedEquivOfEq h) ((FunctionDomain.decodedEquivOfEq h.symm) x) = x := by
        intro D E h x; subst h; rfl
      exact hid (dat.sigmaA_uniform tuple) msg
  -- Def 7.5(3) projection surjectivity.  The swap alphabet `Ω̄ → Σ_A` is a function space
  -- (Def 7.5): for a family `g : Ω → 𝒟̃_dec`, the assignment whose restriction to leaf `ξ` reads
  -- `g ξ` projects to `g`.
  leafProjSurj := by
    intro tuple a g
    letI : Fintype (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaFintype
    letI : DecidableEq (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaDecEq
    -- At the function-space point `p = (i, q)`, read `g` at the label corresponding to `i` and
    -- evaluate at `q`.
    refine ⟨(transportSigmaAEquiv (switchBundleSwapReader A dat hlt tuple)
        (dat.sigmaA_uniform tuple)).symm
        ⟨fun p => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
            (g ((transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
              (dat.sigmaA_uniform tuple)).symm p.1))).1 p.2,
          fun w => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
            (g ((transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
              (dat.sigmaA_uniform tuple)).symm w))).2⟩,
        ?_⟩
    intro ξ
    -- Remove the cast on `proj` (`transport_graph_proj`).
    change ((dat.sigmaA_uniform tuple) ▸ switchBundleSwapReader A dat hlt tuple).evalGraph.graph.proj
      a _ ξ = g ξ
    rw [transport_graph_proj (switchBundleSwapReader A dat hlt tuple)
          (dat.sigmaA_uniform tuple) a _ ξ]
    rw [Equiv.apply_symm_apply]
    show (FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple))
        (fnRestrict
          (⟨fun p => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
              (g ((transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple)).symm p.1))).1 p.2,
            fun w => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
              (g ((transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple)).symm w))).2⟩ :
            (switchBundleSwapReader A dat hlt tuple).SigmaA.Decoded)
          (transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
            (dat.sigmaA_uniform tuple) ξ)) = g ξ
    have hfn :
        fnRestrict
          (⟨fun p => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
              (g ((transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple)).symm p.1))).1 p.2,
            fun w => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
              (g ((transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple)).symm w))).2⟩ :
            (switchBundleSwapReader A dat hlt tuple).SigmaA.Decoded)
          (transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
            (dat.sigmaA_uniform tuple) ξ)
          = (FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
              (g ((transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple)).symm
                ((transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
                  (dat.sigmaA_uniform tuple)) ξ))) := by
      apply Subtype.ext; funext p; rfl
    rw [hfn]
    -- `decodedEquivOfEq h ∘ decodedEquivOfEq h.symm = id`.
    have hid : ∀ {D E : FunctionDomain} (h : D = E) (x : E.Decoded),
        (FunctionDomain.decodedEquivOfEq h) ((FunctionDomain.decodedEquivOfEq h.symm) x) = x := by
      intro D E h x; subst h; rfl
    exact (congrArg (fun w => (FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple))
        ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm) (g w)))
        (Equiv.symm_apply_apply (transportGraphOmegaEquiv (switchBundleSwapReader A dat hlt tuple)
          (dat.sigmaA_uniform tuple)) ξ)).trans (hid (dat.sigmaA_uniform tuple) (g ξ))
  -- The target domain is `dat.sigmaAFixed`; its constant messages are given by `constMsg`.
  targetConstantMsg := constMsg
  targetConstantMsg_apply := hconstMsg

/--
Graph-label evaluation identity for `switchBundle`: for every label `ξ` and depth `h`, the
projection `proj a σ ξ` of the switched graph evaluated at the ancestor point of the leaf
`omegaToLeafEquiv (readerOmega ξ)` equals `leafEvalOf` at that leaf.  It assumes
`hvalueAtEncode : valueAt (leftProjEncode v) = valueEquivOfEq … v`.

The projection is the transported leaf restriction `fnRestrict σ i`, the ancestor point is the
transported `leftProjPoints` of the input RM-LR, and the input reader's `proj_leftProjValue`
together with `hvalueAtEncode` rewrites the value recorded by `leafEvalOf` to the same point value.
-/
theorem switchBundle_graphProj_pointSpec_eq_leafEvalOf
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
      (switchingSidesAlgorithm A dat hlt).outerUniform.targetEvalValueEquiv tuple
      = valueEquiv)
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
    let data := switchBundle A dat hlt constMsg hconstMsg valueAt hvalue valueEquiv heval
      pointSpecData hpoint
    ∀ (tuple : Fin (switchingSidesAlgorithm A dat hlt).tupleCount →
          Fin (switchingSidesAlgorithm A dat hlt).tupleArity →
            (switchingSidesAlgorithm A dat hlt).sourceDomain.Point)
      (a : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.A)
      (σ : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).SigmaA.Decoded)
      (ξ : ((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.Omega)
      (h : Fin (switchingSidesAlgorithm A dat hlt).params.depth),
      (((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.proj a σ ξ).1
          (data.pointSpec tuple a
            ((data.omegaToLeafEquiv tuple a) (data.readerOmega tuple ξ)) h) =
        data.leafEvalOf tuple a σ
          ((data.omegaToLeafEquiv tuple a) (data.readerOmega tuple ξ))
          ⟨h.1, by
            rw [data.treeShape_depth_eq tuple a]
            exact h.2⟩ := by
  classical
  dsimp
  intro tuple a σ ξ h
  letI : Fintype (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaFintype
  letI : DecidableEq (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaDecEq
  let R := switchBundleSwapReader A dat hlt tuple
  let hσ := dat.sigmaA_uniform tuple
  let i := transportGraphOmegaEquiv R hσ ξ
  let leaf := (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)) i
  let b := transportGraphAEquiv R hσ a
  let e := (dat.enum tuple).incomingEdge b i
  have hleaf :
      (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)).symm
          ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)) i) = i := by
    exact Equiv.symm_apply_apply
      (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)) i
  have hpoint_i :
      pointSpecData tuple a leaf h =
        FunctionDomain.pointEquivOfEq hσ
          (A.leftProjPoints tuple
            ((A.instanceOf tuple).evalGraph.graph.left e)
            ((A.instanceOf tuple).evalGraph.graph.label e)) := by
    simpa [R, hσ, i, leaf, b, e, hleaf] using hpoint tuple a leaf h
  have hproj_input :
      (A.instanceOf tuple).evalGraph.graph.proj
          ((A.instanceOf tuple).evalGraph.graph.left e)
          (fnRestrict (transportSigmaAEquiv R hσ σ) i)
          ((A.instanceOf tuple).evalGraph.graph.label e) =
        A.leftProjEncode tuple
          ((fnRestrict (transportSigmaAEquiv R hσ σ) i).1
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.graph.left e)
              ((A.instanceOf tuple).evalGraph.graph.label e))) := by
    exact A.proj_leftProjValue tuple
      ((A.instanceOf tuple).evalGraph.graph.left e)
      (fnRestrict (transportSigmaAEquiv R hσ σ) i)
      ((A.instanceOf tuple).evalGraph.graph.label e)
  have hleft :
      (((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.proj
          a σ ξ).1 (pointSpecData tuple a leaf h) =
        FunctionDomain.valueEquivOfEq hσ
          ((fnRestrict (transportSigmaAEquiv R hσ σ) i).1
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.graph.left e)
              ((A.instanceOf tuple).evalGraph.graph.label e))) := by
    change ((hσ ▸ R).evalGraph.graph.proj a σ ξ).1 (pointSpecData tuple a leaf h) = _
    rw [transport_graph_proj R hσ a σ ξ]
    rw [FunctionDomain.decodedEquivOfEq_apply]
    change FunctionDomain.valueEquivOfEq hσ
        ((fnRestrict (transportSigmaAEquiv R hσ σ) i).1
          ((FunctionDomain.pointEquivOfEq hσ).symm (pointSpecData tuple a leaf h))) = _
    rw [hpoint_i, Equiv.symm_apply_apply]
  have hright :
      swapLeafEvalOfIn (A.instanceOf tuple).evalGraph (dat.enum tuple) (valueAt tuple)
          b (transportSigmaAEquiv R hσ σ) leaf
          ⟨h.1, by exact h.2⟩ =
        FunctionDomain.valueEquivOfEq hσ
          ((fnRestrict (transportSigmaAEquiv R hσ σ) i).1
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.graph.left e)
              ((A.instanceOf tuple).evalGraph.graph.label e))) := by
    unfold swapLeafEvalOfIn
    rw [hleaf]
    change valueAt tuple
        ((A.instanceOf tuple).evalGraph.graph.proj
          ((A.instanceOf tuple).evalGraph.graph.left e)
          (fnRestrict (transportSigmaAEquiv R hσ σ) i)
          ((A.instanceOf tuple).evalGraph.graph.label e)) =
      FunctionDomain.valueEquivOfEq hσ
        ((fnRestrict (transportSigmaAEquiv R hσ σ) i).1
          (A.leftProjPoints tuple
            ((A.instanceOf tuple).evalGraph.graph.left e)
            ((A.instanceOf tuple).evalGraph.graph.label e)))
    rw [hproj_input, hvalueAtEncode tuple]
  change
    (((switchingSidesAlgorithm A dat hlt).instanceOf tuple).evalGraph.graph.proj a σ ξ).1
        (pointSpecData tuple a
          (((dat.omegaBarEquiv tuple).symm.trans
            (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)))
            (((switchingSidesAlgorithm A dat hlt).outerUniform.labelEquiv tuple) ξ)) h) =
      swapLeafEvalOfIn (A.instanceOf tuple).evalGraph (dat.enum tuple) (valueAt tuple)
        (transportGraphAEquiv (switchBundleSwapReader A dat hlt tuple)
          (dat.sigmaA_uniform tuple) a)
        (transportSigmaAEquiv (switchBundleSwapReader A dat hlt tuple)
          (dat.sigmaA_uniform tuple) σ)
        (((dat.omegaBarEquiv tuple).symm.trans
          (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)))
          (((switchingSidesAlgorithm A dat hlt).outerUniform.labelEquiv tuple) ξ))
        ⟨h.1, by exact h.2⟩
  have hreader :
      ((dat.omegaBarEquiv tuple).symm
          (((switchingSidesAlgorithm A dat hlt).outerUniform.labelEquiv tuple) ξ)) = i := by
    change (dat.omegaBarEquiv tuple).symm ((dat.omegaBarEquiv tuple)
        ((transportGraphOmegaEquiv R hσ) ξ)) = i
    exact Equiv.symm_apply_apply _ _
  have hL : leaf = ((dat.omegaBarEquiv tuple).symm.trans
      (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)))
      (((switchingSidesAlgorithm A dat hlt).outerUniform.labelEquiv tuple) ξ) :=
    (congrArg (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph (dat.enum tuple)) hreader).symm
  exact hL ▸ (hleft.trans hright.symm)

end

end
end PCP.MRTwoQuery
