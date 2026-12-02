import PCP.MRTwoQuery.Section9.InnerTreeReader
import PCP.MRTwoQuery.SwitchingSides
import PCP.MRTwoQuery.RightDegreeReduction

/-!
# The §9.2 inner tree geometry at the switching-sides level

This file constructs the inner tree geometry `RMRPRInnerUniformData` (Definitions 7.5(1) and
7.6(1) of Moshkovitz–Raz (MR), "Two Query PCP with Sub-Constant Error") for the RM-RPR
(Reed–Muller right+point-reader) `switchingSidesLPRAlgorithm A dat hlt` that the switching-sides
step (Lemma 8.6, proved in §14) produces from an RM-LPR (Reed–Muller left+point-reader).  It then
transfers the geometry through the right-degree reduction (Lemma 8.5, proved in §13) to
`section13RMRPRReducedAlgorithm`, the final algorithm of the §9.2 inner construction.

## Main definitions and results

* `switchBundleLPR`: the inner geometry of the switched algorithm.  The satisfiability tree of a
  left vertex is the depth-1 swap tree `swapTreeShape`, whose leaves are the labels `Ω̄`
  (`swapOmegaToLeafEquiv`); the value table is `swapLeafEvalOfIn` with the injective value
  extractor `switchBundleLPRValueAt`.  Satisfaction is agreement of all leaves
  (`transportP_sat`, then `swapSat_iff_allLeavesAgree_valueIn`), and the point-root law follows
  from `swapEvalPoint_of_sat`.
* `section13InheritInnerBundle`: right-degree reduction replaces each right vertex `b` by cloud
  vertices `⟨b, i⟩` that read `b`, so every field of the geometry carries over unchanged.
* `section92GenuineInnerBundle`: the composite of the two, on the final §9.2 inner algorithm.
* `switchBundleLPR_graphLabelEvalLaw`, `section92GenuineInnerBundle_graphLabelEvalLaw`: the
  Def 7.5(1) graph-label evaluation law for these geometries.
* `switchBundleLPR_pointSpec_ne_targetEvalPoints`,
  `section13Reduced_targetEvalPoints_ne_pointSpec`: the ancestor point of a leaf differs from a
  tuple-evaluation point whenever the corresponding points of the input RM-LPR differ.

The outer counterparts are in `PCP.MRTwoQuery.Section9.OuterSwitchBundle` and
`PCP.MRTwoQuery.Section9.OuterRMRRBundle`.  The inner geometry has no fiber-multiplicity or
completion fields, so the right-degree reduction needs no recount.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

-- The `Fintype (dat.enum tuple).OmegaBar` instances below are bound with `letI`: they must be
-- definitionally equal to the structure field `omegaFintype`, which `haveI` does not provide.
set_option linter.style.haveILetI false

open RegularTreeShape

variable (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)

/-- The §8.6 swap point reader built from the input RM-LPR at `tuple`, before the cast
`dat.sigmaA_uniform` that makes it an instance of `switchingSidesLPRAlgorithm`.  Its graph carries
`swapSatPred` and `swapEvalPoint`. -/
@[reducible] def switchBundleLPRSwapReader
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) :
    RightPointReaderLDRC A.sourceDomain (A.instanceOf tuple).SigmaA A.tupleArity A.tupleCount tuple :=
  swapPointReader (A.instanceOf tuple) (dat.enum tuple) (dat.sat_trivial tuple)
    (by rw [A.output_quality_eq tuple]; exact hlt)

/-- The value extractor of the switched algorithm: the RM-LPR's point-evaluation value map
`A.pointEvalValueExtract` (Def 7.6(2)), transported through the cast `dat.sigmaA_uniform` to the
value type `(switchingSidesLPRAlgorithm A dat hlt).targetDomain.Value`.  Since it is injective
(`switchBundleLPRValueAt_inj`), depth-1 swap satisfaction becomes consistency of a value table
(Def 7.5(1)). -/
noncomputable def switchBundleLPRValueAt
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point) :
    A.targetDomain.Decoded → (switchingSidesLPRAlgorithm A dat hlt).targetDomain.Value :=
  fun X => (FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple)) (A.pointEvalValueExtract tuple X)

/-- The §8.6 value extractor is injective (the cast is an equivalence, and the underlying
`A.pointEvalValueExtract` is injective per `A.pointEvalValueExtract_inj`). -/
theorem switchBundleLPRValueAt_inj
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
    (r r' : A.targetDomain.Decoded)
    (h : switchBundleLPRValueAt A dat hlt tuple r = switchBundleLPRValueAt A dat hlt tuple r') :
    r = r' :=
  A.pointEvalValueExtract_inj tuple r r'
    ((FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple)).injective h)

/-- The inner tree geometry of the switching-sides algorithm `switchingSidesLPRAlgorithm A dat hlt`:
the depth-1 swap tree with leaves indexed by the labels, the value table built from
`switchBundleLPRValueAt`, the satisfaction and Def 7.6(1) point-root laws, the ancestor points
(the input RM-LPR's `leftProjPoints`), the algorithm's own tuple-evaluation points, and
surjectivity of the function-space projection. -/
noncomputable def switchBundleLPR :
    RMRPRInnerUniformData (switchingSidesLPRAlgorithm A dat hlt) where
  treeShape := fun tuple _a =>
    swapTreeShape (A.instanceOf tuple).evalGraph.base (dat.enum tuple)
  treeShape_depth_eq := fun _tuple _a => rfl
  omegaToLeafEquiv := fun tuple _a =>
    (transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple) (dat.sigmaA_uniform tuple)).trans
      (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base (dat.enum tuple))
  leafEvalOf := fun tuple a σ leaf h =>
    swapLeafEvalOfIn (A.instanceOf tuple).evalGraph.base (dat.enum tuple)
      (switchBundleLPRValueAt A dat hlt tuple)
      (transportP_AEquiv (switchBundleLPRSwapReader A dat hlt tuple) (dat.sigmaA_uniform tuple) a)
      (transportP_SigmaAEquiv (switchBundleLPRSwapReader A dat hlt tuple) (dat.sigmaA_uniform tuple) σ)
      leaf h
  sat_iff_allLeavesAgree := by
    intro tuple a σ
    exact Iff.trans
      (transportP_sat (switchBundleLPRSwapReader A dat hlt tuple) (dat.sigmaA_uniform tuple) a σ)
      (swapSat_iff_allLeavesAgree_valueIn (A.instanceOf tuple).evalGraph.base (dat.enum tuple)
        (switchBundleLPRValueAt A dat hlt tuple) (switchBundleLPRValueAt_inj A dat hlt tuple) _ _)
  -- Def 7.6(1) point-root law: reduce the cast evaluator to `swapEvalPoint`, identify the common
  -- root under leaf agreement (`swapEvalPoint_of_sat`), and match the value table with the input
  -- RM-LPR's field law `A.evalPoint_pointEvalValue`.
  leafEval_root_eq_evalPoint := by
    intro tuple a σ hagree leaf h
    classical
    letI : Fintype (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaFintype
    letI : DecidableEq (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaDecEq
    -- (A) Remove the `▸`-cast on the evaluator (`transportP_evalPoint`).
    rw [show ((switchingSidesLPRAlgorithm A dat hlt).instanceOf tuple).evalGraph.evalPoint a σ
          = ((dat.sigmaA_uniform tuple) ▸ switchingSidesLPRRaw A dat hlt tuple).evalGraph.evalPoint a σ
        from rfl,
        transportP_evalPoint (switchingSidesLPRRaw A dat hlt tuple) (dat.sigmaA_uniform tuple) a σ]
    set R := switchingSidesLPRRaw A dat hlt tuple with hR
    set a' := (transportP_AEquiv R (dat.sigmaA_uniform tuple)) a with ha'
    set σ' := (transportP_SigmaAEquiv R (dat.sigmaA_uniform tuple)) σ with hσ'
    set i := (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base (dat.enum tuple)).symm leaf
      with hi
    -- (B) Under leaf agreement, every leaf projects to the common root selected by leaf `i`.
    have hroot : ∀ j : (dat.enum tuple).OmegaBar,
        (A.instanceOf tuple).evalGraph.base.graph.proj
            ((A.instanceOf tuple).evalGraph.base.graph.left ((dat.enum tuple).incomingEdge a' j))
            (fnRestrict σ' j)
            ((A.instanceOf tuple).evalGraph.base.graph.label ((dat.enum tuple).incomingEdge a' j))
          = (A.instanceOf tuple).evalGraph.base.graph.proj
            ((A.instanceOf tuple).evalGraph.base.graph.left ((dat.enum tuple).incomingEdge a' i))
            (fnRestrict σ' i)
            ((A.instanceOf tuple).evalGraph.base.graph.label ((dat.enum tuple).incomingEdge a' i)) := by
      intro j
      have h0 := hagree ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base
        (dat.enum tuple)) j) leaf ⟨0, by simp [swapTreeShape]⟩
      simp only [swapLeafEvalOfIn, Equiv.symm_apply_apply, ← hi] at h0
      exact switchBundleLPRValueAt_inj A dat hlt tuple _ _ h0
    -- (C) `swapEvalPoint_of_sat` turns the right side into the input point evaluator at that root.
    rw [show R.evalGraph.evalPoint a' σ'
          = (A.instanceOf tuple).evalGraph.evalPoint a'
              ((A.instanceOf tuple).evalGraph.base.graph.proj
                ((A.instanceOf tuple).evalGraph.base.graph.left
                  ((dat.enum tuple).incomingEdge a' i))
                (fnRestrict σ' i)
                ((A.instanceOf tuple).evalGraph.base.graph.label
                  ((dat.enum tuple).incomingEdge a' i)))
        from swapEvalPoint_of_sat (A.instanceOf tuple).evalGraph (dat.enum tuple) a' σ' _ hroot]
    -- (D) Once the `valueEquivOfEq` casts cancel, the left side is the input field law
    -- `A.evalPoint_pointEvalValue`.
    show ((FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple)).symm.trans
            (A.leftEvalValueEquiv tuple))
          ((FunctionDomain.valueEquivOfEq (dat.sigmaA_uniform tuple))
            (A.pointEvalValueExtract tuple
              ((A.instanceOf tuple).evalGraph.base.graph.proj
                ((A.instanceOf tuple).evalGraph.base.graph.left ((dat.enum tuple).incomingEdge a' i))
                (fnRestrict σ' i)
                ((A.instanceOf tuple).evalGraph.base.graph.label
                  ((dat.enum tuple).incomingEdge a' i)))))
        = (A.instanceOf tuple).evalGraph.evalPoint a'
            ((A.instanceOf tuple).evalGraph.base.graph.proj
              ((A.instanceOf tuple).evalGraph.base.graph.left ((dat.enum tuple).incomingEdge a' i))
              (fnRestrict σ' i)
              ((A.instanceOf tuple).evalGraph.base.graph.label
                ((dat.enum tuple).incomingEdge a' i)))
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (A.evalPoint_pointEvalValue tuple a'
      ((A.instanceOf tuple).evalGraph.base.graph.proj
        ((A.instanceOf tuple).evalGraph.base.graph.left ((dat.enum tuple).incomingEdge a' i))
        (fnRestrict σ' i)
        ((A.instanceOf tuple).evalGraph.base.graph.label
          ((dat.enum tuple).incomingEdge a' i)))).symm
  -- Def 7.5(3) ancestor point of a leaf: the input RM-LPR's `leftProjPoints (left e) (label e)` for
  -- the incoming edge `e` named by the leaf, transported across the cast `dat.sigmaA_uniform`.
  pointSpec := fun tuple a leaf _h =>
    FunctionDomain.pointEquivOfEq (dat.sigmaA_uniform tuple)
      (A.leftProjPoints tuple
        ((A.instanceOf tuple).evalGraph.base.graph.left
          ((dat.enum tuple).incomingEdge
            (transportP_AEquiv (switchBundleLPRSwapReader A dat hlt tuple)
              (dat.sigmaA_uniform tuple) a)
            ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base (dat.enum tuple)).symm leaf)))
        ((A.instanceOf tuple).evalGraph.base.graph.label
          ((dat.enum tuple).incomingEdge
            (transportP_AEquiv (switchBundleLPRSwapReader A dat hlt tuple)
              (dat.sigmaA_uniform tuple) a)
            ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base (dat.enum tuple)).symm leaf))))
  -- Def 7.5(4) tuple-evaluation points and their law: those of the switched algorithm itself.
  targetEvalPoints := fun tuple b j =>
    (switchingSidesLPRAlgorithm A dat hlt).targetEvalPoints tuple b j
  eval_targetEvalPoints := fun tuple b σ j =>
    (switchingSidesLPRAlgorithm A dat hlt).eval_targetEvalPoints tuple b σ j
  -- Def 7.5(3) projection surjectivity: the alphabet `Ω̄ → Σ_A` is a function space, and the
  -- assignment whose restriction to leaf `ξ` reads `g ξ` projects to `g` (`swapProj = fnRestrict`).
  leafProjSurj := by
    intro tuple a g
    letI : Fintype (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaFintype
    letI : DecidableEq (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaDecEq
    refine ⟨(transportP_SigmaAEquiv (switchBundleLPRSwapReader A dat hlt tuple)
        (dat.sigmaA_uniform tuple)).symm
        ⟨fun p => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
            (g ((transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
              (dat.sigmaA_uniform tuple)).symm p.1))).1 p.2,
          fun w => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
            (g ((transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
              (dat.sigmaA_uniform tuple)).symm w))).2⟩,
        ?_⟩
    intro ξ
    -- Remove the `▸`-cast on `proj` (`transportP_proj`).
    change ((dat.sigmaA_uniform tuple) ▸ switchBundleLPRSwapReader A dat hlt tuple).evalGraph.base.graph.proj
      a _ ξ = g ξ
    rw [transportP_proj (switchBundleLPRSwapReader A dat hlt tuple)
          (dat.sigmaA_uniform tuple) a _ ξ]
    rw [Equiv.apply_symm_apply]
    show (FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple))
        (fnRestrict
          (⟨fun p => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
              (g ((transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple)).symm p.1))).1 p.2,
            fun w => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
              (g ((transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple)).symm w))).2⟩ :
            (switchBundleLPRSwapReader A dat hlt tuple).SigmaA.Decoded)
          (transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
            (dat.sigmaA_uniform tuple) ξ)) = g ξ
    have hfn :
        fnRestrict
          (⟨fun p => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
              (g ((transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple)).symm p.1))).1 p.2,
            fun w => ((FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
              (g ((transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple)).symm w))).2⟩ :
            (switchBundleLPRSwapReader A dat hlt tuple).SigmaA.Decoded)
          (transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
            (dat.sigmaA_uniform tuple) ξ)
          = (FunctionDomain.decodedEquivOfEq (dat.sigmaA_uniform tuple).symm)
              (g ((transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple)).symm
                ((transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
                  (dat.sigmaA_uniform tuple)) ξ))) := by
      apply Subtype.ext; funext p; rfl
    rw [hfn, Equiv.symm_apply_apply (transportP_OmegaEquiv (switchBundleLPRSwapReader A dat hlt tuple)
      (dat.sigmaA_uniform tuple)) ξ]
    have hid : ∀ {D E : FunctionDomain} (h : D = E) (x : E.Decoded),
        (FunctionDomain.decodedEquivOfEq h) ((FunctionDomain.decodedEquivOfEq h.symm) x) = x := by
      intro D E h x; subst h; rfl
    exact hid (dat.sigmaA_uniform tuple) (g ξ)

/-- Right-degree reduction (§13) preserves the inner tree geometry: from
`data : RMRPRInnerUniformData B` this builds the geometry of
`section13RMRPRReducedAlgorithm family Delta B hlt`.  The reduction keeps the left side, the labels,
the satisfaction predicate, the projection, the point evaluator and `targetEvalValueEquiv` of `B`,
and its right vertices are cloud vertices `⟨b, i⟩` that read `b`.  So every field is copied, the
tuple-evaluation points at `⟨b, i⟩` being those at `b`. -/
noncomputable def section13InheritInnerBundle
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (B : RMRPRConstructionAlgorithm)
    (hlt : rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
      B.quality.deltaMin < 1)
    (data : RMRPRInnerUniformData B) :
    RMRPRInnerUniformData (section13RMRPRReducedAlgorithm family Delta B hlt) where
  treeShape := fun tuple a => data.treeShape tuple a
  treeShape_depth_eq := fun tuple a => data.treeShape_depth_eq tuple a
  omegaToLeafEquiv := fun tuple a => data.omegaToLeafEquiv tuple a
  leafEvalOf := fun tuple a σ leaf h => data.leafEvalOf tuple a σ leaf h
  sat_iff_allLeavesAgree := by
    intro tuple a σ
    exact data.sat_iff_allLeavesAgree tuple a σ
  leafEval_root_eq_evalPoint := by
    intro tuple a σ hagree leaf h
    exact data.leafEval_root_eq_evalPoint tuple a σ hagree leaf h
  -- The left side is unchanged by the reduction.
  pointSpec := fun tuple a leaf h => data.pointSpec tuple a leaf h
  -- A cloud vertex `⟨b, i⟩` reads the original right vertex `b`.
  targetEvalPoints := fun tuple b j => data.targetEvalPoints tuple b.1 j
  eval_targetEvalPoints := by
    intro tuple b σ j
    exact data.eval_targetEvalPoints tuple b.1 σ j
  leafProjSurj := by
    intro tuple a g
    exact data.leafProjSurj tuple a g

/-- The inner tree geometry of the final §9.2 inner algorithm
`section13RMRPRReducedAlgorithm family Delta (switchingSidesLPRAlgorithm A dat hlt) hlt2`:
`switchBundleLPR` transferred through `section13InheritInnerBundle`. -/
noncomputable def section92GenuineInnerBundle
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (hlt2 : rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
      (switchingSidesLPRAlgorithm A dat hlt).quality.deltaMin < 1) :
    RMRPRInnerUniformData
      (section13RMRPRReducedAlgorithm family Delta (switchingSidesLPRAlgorithm A dat hlt) hlt2) :=
  section13InheritInnerBundle family Delta (switchingSidesLPRAlgorithm A dat hlt) hlt2
    (switchBundleLPR A dat hlt)

/-- The switched geometry `switchBundleLPR` satisfies the Def 7.5(1) graph-label evaluation law
`RMRPRInnerGraphLabelEvalLaw`.  The projection of a swap assignment `σ` at leaf `i` is
`fnRestrict σ i` and the ancestor point is the input RM-LPR's `leftProjPoints`; the input reader's
`proj_leftProjValue` rewrites the projection as `leftProjEncode (σ.1 leftProjPoints)`, and
`pointEvalValueExtract_leftProjEncode` matches it with the value table.  This is the inner analogue
of `switchBundle_graphLabelEvalLaw`. -/
theorem switchBundleLPR_graphLabelEvalLaw :
    RMRPRInnerGraphLabelEvalLaw (switchingSidesLPRAlgorithm A dat hlt)
      (switchBundleLPR A dat hlt) := by
  classical
  intro tuple a σ ξ h
  letI : Fintype (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaFintype
  letI : DecidableEq (dat.enum tuple).OmegaBar := (dat.enum tuple).omegaDecEq
  set R := switchBundleLPRSwapReader A dat hlt tuple with hR
  set hσ := dat.sigmaA_uniform tuple with hσdef
  set i := transportP_OmegaEquiv R hσ ξ with hidef
  set leaf := (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base (dat.enum tuple)) i
    with hleafdef
  set a' := transportP_AEquiv R hσ a with ha'def
  set e := (dat.enum tuple).incomingEdge a' i with hedef
  have hleaf_symm :
      (swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base (dat.enum tuple)).symm leaf = i :=
    Equiv.symm_apply_apply _ i
  have hotl :
      (switchBundleLPR A dat hlt).omegaToLeafEquiv tuple a ξ = leaf := rfl
  rw [hotl]
  -- (A) Left side: remove the `▸`-cast on `proj` (`transportP_proj`).
  have hleft :
      (((switchingSidesLPRAlgorithm A dat hlt).instanceOf tuple).evalGraph.base.graph.proj
          a σ ξ).1 ((switchBundleLPR A dat hlt).pointSpec tuple a leaf h) =
        FunctionDomain.valueEquivOfEq hσ
          ((fnRestrict (transportP_SigmaAEquiv R hσ σ) i).1
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.base.graph.left e)
              ((A.instanceOf tuple).evalGraph.base.graph.label e))) := by
    change ((hσ ▸ R).evalGraph.base.graph.proj a σ ξ).1
        ((switchBundleLPR A dat hlt).pointSpec tuple a leaf h) = _
    rw [transportP_proj R hσ a σ ξ]
    refine (FunctionDomain.decodedEquivOfEq_apply hσ _ _).trans ?_
    show FunctionDomain.valueEquivOfEq hσ
        ((fnRestrict (transportP_SigmaAEquiv R hσ σ) i).1
          ((FunctionDomain.pointEquivOfEq hσ).symm
            ((switchBundleLPR A dat hlt).pointSpec tuple a leaf h))) = _
    have hpt :
        (switchBundleLPR A dat hlt).pointSpec tuple a leaf h =
          FunctionDomain.pointEquivOfEq hσ
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.base.graph.left e)
              ((A.instanceOf tuple).evalGraph.base.graph.label e)) := by
      show FunctionDomain.pointEquivOfEq hσ
          (A.leftProjPoints tuple
            ((A.instanceOf tuple).evalGraph.base.graph.left
              ((dat.enum tuple).incomingEdge a'
                ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base (dat.enum tuple)).symm leaf)))
            ((A.instanceOf tuple).evalGraph.base.graph.label
              ((dat.enum tuple).incomingEdge a'
                ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base (dat.enum tuple)).symm leaf))))
        = _
      rw [hleaf_symm]
    rw [hpt, Equiv.symm_apply_apply]
  -- (B) Right side: `proj_leftProjValue`, then `pointEvalValueExtract_leftProjEncode`.
  have hproj_input :
      (A.instanceOf tuple).evalGraph.base.graph.proj
          ((A.instanceOf tuple).evalGraph.base.graph.left e)
          (fnRestrict (transportP_SigmaAEquiv R hσ σ) i)
          ((A.instanceOf tuple).evalGraph.base.graph.label e) =
        A.leftProjEncode tuple
          ((fnRestrict (transportP_SigmaAEquiv R hσ σ) i).1
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.base.graph.left e)
              ((A.instanceOf tuple).evalGraph.base.graph.label e))) :=
    A.proj_leftProjValue tuple
      ((A.instanceOf tuple).evalGraph.base.graph.left e)
      (fnRestrict (transportP_SigmaAEquiv R hσ σ) i)
      ((A.instanceOf tuple).evalGraph.base.graph.label e)
  have hright :
      (switchBundleLPR A dat hlt).leafEvalOf tuple a σ leaf
          ⟨h.1, by
            rw [(switchBundleLPR A dat hlt).treeShape_depth_eq tuple a]
            exact h.2⟩ =
        FunctionDomain.valueEquivOfEq hσ
          ((fnRestrict (transportP_SigmaAEquiv R hσ σ) i).1
            (A.leftProjPoints tuple
              ((A.instanceOf tuple).evalGraph.base.graph.left e)
              ((A.instanceOf tuple).evalGraph.base.graph.label e))) := by
    show swapLeafEvalOfIn (A.instanceOf tuple).evalGraph.base (dat.enum tuple)
        (switchBundleLPRValueAt A dat hlt tuple) a' (transportP_SigmaAEquiv R hσ σ) leaf
        ⟨h.1, by exact h.2⟩ =
      FunctionDomain.valueEquivOfEq hσ
        ((fnRestrict (transportP_SigmaAEquiv R hσ σ) i).1
          (A.leftProjPoints tuple
            ((A.instanceOf tuple).evalGraph.base.graph.left e)
            ((A.instanceOf tuple).evalGraph.base.graph.label e)))
    unfold swapLeafEvalOfIn
    rw [hleaf_symm]
    show switchBundleLPRValueAt A dat hlt tuple
        ((A.instanceOf tuple).evalGraph.base.graph.proj
          ((A.instanceOf tuple).evalGraph.base.graph.left e)
          (fnRestrict (transportP_SigmaAEquiv R hσ σ) i)
          ((A.instanceOf tuple).evalGraph.base.graph.label e)) =
      FunctionDomain.valueEquivOfEq hσ
        ((fnRestrict (transportP_SigmaAEquiv R hσ σ) i).1
          (A.leftProjPoints tuple
            ((A.instanceOf tuple).evalGraph.base.graph.left e)
            ((A.instanceOf tuple).evalGraph.base.graph.label e)))
    rw [hproj_input]
    show FunctionDomain.valueEquivOfEq hσ
        (A.pointEvalValueExtract tuple
          (A.leftProjEncode tuple
            ((fnRestrict (transportP_SigmaAEquiv R hσ σ) i).1
              (A.leftProjPoints tuple
                ((A.instanceOf tuple).evalGraph.base.graph.left e)
                ((A.instanceOf tuple).evalGraph.base.graph.label e))))) = _
    rw [A.pointEvalValueExtract_leftProjEncode tuple]
  rw [hleft, hright]

/-- Right-degree reduction preserves the inner graph-label evaluation law: if `data` satisfies
`RMRPRInnerGraphLabelEvalLaw B data`, then `section13InheritInnerBundle family Delta B hlt2 data`
satisfies it for the reduced algorithm.  The reduction keeps the left side and the projection, and
the geometry copies `pointSpec`, `omegaToLeafEquiv` and `leafEvalOf`. -/
theorem section13InheritInnerBundle_graphLabelEvalLaw
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (B : RMRPRConstructionAlgorithm)
    (hlt2 : rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
      B.quality.deltaMin < 1)
    (data : RMRPRInnerUniformData B)
    (hlaw : RMRPRInnerGraphLabelEvalLaw B data) :
    RMRPRInnerGraphLabelEvalLaw
      (section13RMRPRReducedAlgorithm family Delta B hlt2)
      (section13InheritInnerBundle family Delta B hlt2 data) := by
  intro tuple a σ ξ h
  exact hlaw tuple a σ ξ h

/-- The final §9.2 inner geometry `section92GenuineInnerBundle` satisfies the Def 7.5(1)
graph-label evaluation law. -/
theorem section92GenuineInnerBundle_graphLabelEvalLaw
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (hlt2 : rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
      (switchingSidesLPRAlgorithm A dat hlt).quality.deltaMin < 1) :
    RMRPRInnerGraphLabelEvalLaw
      (section13RMRPRReducedAlgorithm family Delta (switchingSidesLPRAlgorithm A dat hlt) hlt2)
      (section92GenuineInnerBundle family Delta A dat hlt hlt2) :=
  section13InheritInnerBundle_graphLabelEvalLaw family Delta
    (switchingSidesLPRAlgorithm A dat hlt) hlt2
    (switchBundleLPR A dat hlt)
    (switchBundleLPR_graphLabelEvalLaw A dat hlt)

/-- In the switched geometry, the ancestor point `pointSpec tuple a leaf h` differs from the
tuple-evaluation point `targetEvalPoints tuple b j`, provided the corresponding points of the input
RM-LPR differ (`hAne`): the input `leftProjPoints (left e) (label e)` at the incoming edge `e` named
by the leaf, and the input `leftEvalPoints` at `b`.  Both points are images of these under the
equivalence `FunctionDomain.pointEquivOfEq (dat.sigmaA_uniform tuple)`.  In the §9.2 construction
`hAne` is the §10 fact that a curve node differs from a constrained label.  The inequality is not a
field of `RMRPRInnerUniformData`, since it fails for readers whose point type is `Unit`. -/
theorem switchBundleLPR_pointSpec_ne_targetEvalPoints
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (tuple : Fin A.tupleCount → Fin A.tupleArity → A.sourceDomain.Point)
    (a : ((switchingSidesLPRAlgorithm A dat hlt).instanceOf tuple).evalGraph.base.graph.A)
    (leaf : ((switchBundleLPR A dat hlt).treeShape tuple a).Leaf)
    (h : Fin (switchingSidesLPRAlgorithm A dat hlt).params.depth)
    (b : ((switchingSidesLPRAlgorithm A dat hlt).instanceOf tuple).evalGraph.base.graph.B)
    (j : Fin A.tupleArity)
    (hAne :
      A.leftProjPoints tuple
          ((A.instanceOf tuple).evalGraph.base.graph.left
            ((dat.enum tuple).incomingEdge
              (transportP_AEquiv (switchBundleLPRSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple) a)
              ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base
                (dat.enum tuple)).symm leaf)))
          ((A.instanceOf tuple).evalGraph.base.graph.label
            ((dat.enum tuple).incomingEdge
              (transportP_AEquiv (switchBundleLPRSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple) a)
              ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base
                (dat.enum tuple)).symm leaf))) ≠
        A.leftEvalPoints tuple
          (transportP_BEquiv (switchingSidesLPRRaw A dat hlt tuple)
            (dat.sigmaA_uniform tuple) b) j) :
    (switchBundleLPR A dat hlt).pointSpec tuple a leaf h ≠
      (switchingSidesLPRAlgorithm A dat hlt).targetEvalPoints tuple b j := by
  -- Both points are images under the injective `pointEquivOfEq (dat.sigmaA_uniform tuple)`.
  intro hcontra
  apply hAne
  exact (FunctionDomain.pointEquivOfEq (dat.sigmaA_uniform tuple)).injective hcontra

/-- For the final §9.2 inner algorithm, the tuple-evaluation point `targetEvalPoints tuple b j`
differs from the ancestor point `pointSpec tuple a leaf hpt` of the tree reader
`lemma92InnerTreeReader … (section92GenuineInnerBundle …)`, provided the corresponding points of
the input RM-LPR differ (`hAne`, at the right vertex `b.1` underlying the cloud vertex `b`).  Both
points are definitionally those of the switched algorithm, so this is
`switchBundleLPR_pointSpec_ne_targetEvalPoints` with the sides exchanged, in the orientation used
in §16. -/
theorem section13Reduced_targetEvalPoints_ne_pointSpec
    (family : BipartiteExpanderFamily) (Delta : ℕ)
    (A : RMLeftPointReaderConstructionAlgorithm) (dat : SwitchingSidesLPRData A)
    (hlt : switchingSidesDeltaMin A.quality.deltaMin < 1)
    (hlt2 : rightDegreeReductionDeltaMin family.toRightDegreeReductionProfile Delta
      (switchingSidesLPRAlgorithm A dat hlt).quality.deltaMin < 1)
    (tuple : Fin (section13RMRPRReducedAlgorithm family Delta
        (switchingSidesLPRAlgorithm A dat hlt) hlt2).tupleCount →
      Fin (section13RMRPRReducedAlgorithm family Delta
        (switchingSidesLPRAlgorithm A dat hlt) hlt2).tupleArity →
      (section13RMRPRReducedAlgorithm family Delta
        (switchingSidesLPRAlgorithm A dat hlt) hlt2).sourceDomain.Point)
    (a : ((section13RMRPRReducedAlgorithm family Delta
        (switchingSidesLPRAlgorithm A dat hlt) hlt2).instanceOf tuple).evalGraph.base.graph.A)
    (leaf : ((section92GenuineInnerBundle family Delta A dat hlt hlt2).treeShape tuple a).Leaf)
    (hpt : Fin (section13RMRPRReducedAlgorithm family Delta
        (switchingSidesLPRAlgorithm A dat hlt) hlt2).params.depth)
    (b : ((section13RMRPRReducedAlgorithm family Delta
        (switchingSidesLPRAlgorithm A dat hlt) hlt2).instanceOf tuple).evalGraph.base.graph.B)
    (j : Fin A.tupleArity)
    (hAne :
      A.leftProjPoints tuple
          ((A.instanceOf tuple).evalGraph.base.graph.left
            ((dat.enum tuple).incomingEdge
              (transportP_AEquiv (switchBundleLPRSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple) a)
              ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base
                (dat.enum tuple)).symm leaf)))
          ((A.instanceOf tuple).evalGraph.base.graph.label
            ((dat.enum tuple).incomingEdge
              (transportP_AEquiv (switchBundleLPRSwapReader A dat hlt tuple)
                (dat.sigmaA_uniform tuple) a)
              ((swapOmegaToLeafEquiv (A.instanceOf tuple).evalGraph.base
                (dat.enum tuple)).symm leaf))) ≠
        A.leftEvalPoints tuple
          (transportP_BEquiv (switchingSidesLPRRaw A dat hlt tuple)
            (dat.sigmaA_uniform tuple) b.1) j) :
    (section13RMRPRReducedAlgorithm family Delta
        (switchingSidesLPRAlgorithm A dat hlt) hlt2).targetEvalPoints tuple b j ≠
      (lemma92InnerTreeReader (section13RMRPRReducedAlgorithm family Delta
          (switchingSidesLPRAlgorithm A dat hlt) hlt2)
          (section92GenuineInnerBundle family Delta A dat hlt hlt2)).pointSpec tuple a leaf hpt := by
  -- Both points reduce definitionally to the switching-sides level.
  exact (switchBundleLPR_pointSpec_ne_targetEvalPoints A dat hlt tuple a leaf hpt b.1 j hAne).symm

end

end
end PCP.MRTwoQuery
