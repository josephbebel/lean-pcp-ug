import PCP.MRTwoQuery.Statements.Section96Realization

/-!
# Lemma 9.3 at the parameters selected in §9.6

This file builds the data from which Lemma 9.3 of Moshkovitz–Raz (MR), "Two Query PCP with
Sub-Constant Error", is assembled:

* the §9.6 geometry extraction and composition data over the balanced §9.1 outer construction
  (driven by `Lemma82BalancedMaxDegreeMR21Data`);
* the §9.3 composition realization at the §9.6-selected parameters
  (`section96Lemma93Realization_concrete`);
* the structure `Lemma93SelectedProducerRealizationData`, its external inputs
  `Lemma93Section96Externals`, and its size, block, `δ_min` and target-dimension bounds;
* the direct form `Lemma93ProducerRealizationData`, in which both constructions start from the
  Lemma 9.3 input.

"MR21" refers to the low-degree test of MR (Theorem 21, used through Theorem 18), which supplies
the list-decoding data of the §9.1 and §9.2 constructions. This file is re-exported by
`PCP.MRTwoQuery.Statements.Core`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### §9.6 extraction and composition data over the balanced outer construction

The `_balanced` versions of the §9.6 geometry extraction and composition constructions
(`section96GeometryExtractionData_of`, `section96GeometryData_of`,
`section96CompositionData_fromProducer`), built on the balanced §9.1 construction
(`section96RunOuterProducer_balanced`) and its outer geometry (`section96GeometryOuter_balanced`,
`section96GeometryOuterTree_balanced`, and their `valueEquiv_apply_heq` / `graphLabelEvalLaw` /
`{source,target}Domain_eq_rmCode` lemmas), combined with the exact inner geometry. Each follows
the exact version, with only the outer references replaced; the inner references
(`section96GeometryInner`, `ldDataInner`, the inner equivalences, and the §16 lemmas that are
generic in `outer`, such as `outerChosenCB` and `section96OuterCompletion_generic`) are the same.

`section96Lemma93RealizationInputs_of` needs no balanced version: it takes
`outerOutput`/`innerOutput`/`data` as explicit parameters and never refers to the exact
`section96RunOuterProducer`, so it applies to the balanced outputs as it is. -/

/-- Version of `section96RunOuterProducer_same_field` for the balanced §9.1 outer construction. -/
theorem section96RunOuterProducer_same_field_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    (section96RunOuterProducer_balanced family sel balancedData).algorithm.source.fieldCard =
      (section96RunOuterProducer_balanced family sel balancedData).algorithm.target.fieldCard := by
  rw [(section96RunOuterProducer_balanced family sel balancedData).source_eq,
    (section96RunOuterProducer_balanced family sel balancedData).target_fieldCard_eq]

/-- Version of `section96RunInnerProducer_target_same_field` for the exact inner construction
and the balanced §9.1 outer construction. -/
theorem section96RunInnerProducer_target_same_field_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96RunInnerProducer family sel ldDataInner).algorithm.target.fieldCard =
      (section96RunOuterProducer_balanced family sel balancedData).algorithm.target.fieldCard := by
  rw [(section96RunInnerProducer family sel ldDataInner).target_fieldCard_eq,
    (section96RunOuterProducer_balanced family sel balancedData).target_fieldCard_eq]
  rfl

/-- Version of `section96RunOuterProducer_depth_le_decoding` for the balanced §9.1 outer
construction. -/
theorem section96RunOuterProducer_depth_le_decoding_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    (section96RunOuterProducer_balanced family sel balancedData).algorithm.params.depth ≤
      (section96RunOuterProducer_balanced family sel balancedData).algorithm.target.decodingDegree := by
  rw [(section96RunOuterProducer_balanced family sel balancedData).depth_eq]
  exact (Nat.succ_le_of_lt
    (section96RunOuterProducer_balanced family sel balancedData).algorithm.target.encodingDegree_pos).trans
      (section96RunOuterProducer_balanced family sel balancedData).algorithm.target.encodingDegree_le_decodingDegree

/-- Version of `section96GeometryInner_sourceDomain_eq_outer_targetDomain` for the balanced
§9.1 outer construction: the source domain of the §9.2 inner construction equals the target
domain of the balanced outer construction (both are the same RM code domain of dimension `4b`).
The inner side is as in the exact version (`…_eq_rmCode`), the outer side is
`section96GeometryOuter_targetDomain_eq_rmCode_balanced`. -/
theorem section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96GeometryInner family sel ldDataInner).sourceDomain =
      (section96GeometryOuter_balanced family sel balancedData).targetDomain := by
  rw [section96GeometryInner_sourceDomain_eq_rmCode family sel ldDataInner,
    section96GeometryOuter_targetDomain_eq_rmCode_balanced family sel balancedData]
  rfl

/-- Version of `section96GeometryInnerSourceEquiv` for the balanced §9.1 outer construction. -/
noncomputable def section96GeometryInnerSourceEquiv_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96GeometryInner family sel ldDataInner).sourceDomain.Point ≃
      (section96GeometryOuter_balanced family sel balancedData).targetDomain.Point :=
  FunctionDomain.pointEquivOfEq
    (section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced family sel balancedData ldDataInner)

/-- Version of `section96GeometryInnerValueEquiv` for the balanced §9.1 outer construction. -/
noncomputable def section96GeometryInnerValueEquiv_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    (section96GeometryInner family sel ldDataInner).sourceDomain.Value ≃
      (section96GeometryOuter_balanced family sel balancedData).targetDomain.Value :=
  FunctionDomain.valueEquivOfEq
    (section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced family sel balancedData ldDataInner)

/-- Version of `section96OuterIncomingEnum` for the balanced §9.1 outer construction. -/
noncomputable def section96OuterIncomingEnum_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (tuple : Fin (section96GeometryOuter_balanced family sel balancedData).tupleCount →
      Fin (section96GeometryOuter_balanced family sel balancedData).tupleArity →
      (section96GeometryOuter_balanced family sel balancedData).sourceDomain.Point)
    (b : ((section96GeometryOuter_balanced family sel balancedData).instanceOf tuple).evalGraph.graph.B) :
    Fin (section96GeometryOuter_balanced family sel balancedData).params.degRight ≃
      {e : ((section96GeometryOuter_balanced family sel balancedData).instanceOf tuple).evalGraph.graph.Edge //
        ((section96GeometryOuter_balanced family sel balancedData).instanceOf tuple).evalGraph.graph.right e = b} :=
  (Fintype.equivFinOfCardEq
    ((section96GeometryOuter_balanced family sel balancedData).output_rightDegree_eq tuple b)).symm

/-- Version of `section96OuterSlotEquiv` for the balanced §9.1 outer construction. -/
noncomputable def section96OuterSlotEquiv_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd)) :
    Fin ((section96GeometryOuter_balanced family sel balancedData).params.degRight *
        (section96GeometryOuter_balanced family sel balancedData).params.depth) ≃
      Fin (section96GeometryOuter_balanced family sel balancedData).params.degRight :=
  finCongr (by rw [(section96RunOuterProducer_balanced family sel balancedData).depth_eq, Nat.mul_one])

/-- Version of `section96GeometryExtractionData_of` for the balanced §9.1 outer construction:
the §16 geometry-extraction datum over the balanced outer construction and the exact §9.2 inner
geometry. It follows the exact construction, with only the outer references replaced; the inner
references (`section96GeometryInner`, the inner equivalences built from the balanced source-domain
equality, and the §16 lemmas generic in `outer`: `outerChosenCB`/`outerChosenCA_sat`/
`innerCodewordTransport_eval`/`outerChosenCB_*`/`section96OuterCompletion_generic`) are the same.
The composite `targetValueEquiv` is the balanced outer `valueEquiv` ∘ the exact inner
`innerValueEquiv` ∘ the exact inner `targetEvalValueEquiv`. -/
noncomputable def section96GeometryExtractionData_of_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd)) :
    Lemma93GeometryExtractionData
      (section96GeometryOuter_balanced family sel balancedData)
      (section96GeometryOuterTree_balanced family sel balancedData)
      (section96GeometryInner family sel ldDataInner) where
  innerSourceEquiv := section96GeometryInnerSourceEquiv_balanced family sel balancedData ldDataInner
  innerValueEquiv := section96GeometryInnerValueEquiv_balanced family sel balancedData ldDataInner
  -- Since `inner.targetEvalValueEquiv` does not depend on the tuple (the field
  -- `targetEvalValueEquiv_tupleIndep`, the inner counterpart of the outer
  -- `lemma91_step3_targetEvalValueEquiv_eq`), pick any tuple (`sourcePointNonempty`) and compose
  -- `inner.targetEvalValueEquiv tuple0 ≫ innerValueEquiv ≫ outerTree.valueEquiv`.
  targetValueEquiv :=
    ((section96GeometryInner family sel ldDataInner).targetEvalValueEquiv
        (fun _ _ => Classical.choice (section96GeometryInner family sel ldDataInner).sourcePointNonempty)).trans
      ((section96GeometryInnerValueEquiv_balanced family sel balancedData ldDataInner).trans
        (section96GeometryOuterTree_balanced family sel balancedData).valueEquiv)
  targetPointNonempty := by
    rw [← Fintype.card_pos_iff,
      (section96GeometryInner family sel ldDataInner).targetDomain_card_coherent]
    exact pow_pos (lt_trans one_pos
      (section96GeometryInner family sel ldDataInner).target.one_lt_fieldCard) _
  omegaNonempty := section96GeometryInner_omegaNonempty family sel ldDataInner
  innerMsgToOuterTarget :=
    FunctionDomain.decodedEquivOfEq
      (section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced family sel balancedData ldDataInner)
  -- `edgeQueriedPoint tuple b slot`: take the `slot`-th incoming edge `e`
  -- of `b` (depth-1 slot↔degRight via `section96OuterSlotEquiv`, edge via
  -- `section96OuterIncomingEnum`), then `innerSourceEquiv.symm` of the outer ancestor point at
  -- `(left e, omegaToLeaf (readerOmega (label e)), 0)` (depth 1, so `h = 0`).
  edgeQueriedPoint := fun tuple b slot =>
    let e := (section96OuterIncomingEnum_balanced family sel balancedData tuple b
      (section96OuterSlotEquiv_balanced family sel balancedData slot)).1
    (section96GeometryInnerSourceEquiv_balanced family sel balancedData ldDataInner).symm
      ((section96GeometryOuterTree_balanced family sel balancedData).pointSpec tuple
        (((section96GeometryOuter_balanced family sel balancedData).instanceOf tuple).evalGraph.graph.left e)
        ((section96GeometryOuterTree_balanced family sel balancedData).omegaToLeaf tuple
          (((section96GeometryOuter_balanced family sel balancedData).instanceOf tuple).evalGraph.graph.left e)
          ((section96GeometryOuterTree_balanced family sel balancedData).readerOmega tuple
            (((section96GeometryOuter_balanced family sel balancedData).instanceOf tuple).evalGraph.graph.label e)))
        ⟨0, by rw [(section96RunOuterProducer_balanced family sel balancedData).depth_eq]; norm_num⟩)
  -- `edgePathSlot tuple e_out h`: the incoming-fiber index of `e_out` at
  -- `right e_out` (via `section96OuterIncomingEnum`), lifted back to `Fin (degRight*depth)` (depth 1).
  edgePathSlot := fun tuple e_out _h =>
    (section96OuterSlotEquiv_balanced family sel balancedData).symm
      ((section96OuterIncomingEnum_balanced family sel balancedData tuple
        (((section96GeometryOuter_balanced family sel balancedData).instanceOf tuple).evalGraph.graph.right e_out)).symm
        ⟨e_out, rfl⟩)
  -- Pick a fixed inner B-vertex `b₀ tuple` (from `uniformBNonempty` via
  -- `bEquiv.symm`); the inner eval slot is `inner.eval (b₀ tuple) σ j`.  b-independence
  -- (`targetEvalPoints_bIndep`, via `eval_targetEvalPoints`) makes this equal `inner.eval b σ j`
  -- for all `b`, as shown in `innerEvalAtSlot_eq`.
  innerEvalAtSlot := fun tuple σ j =>
    ((section96GeometryInner family sel ldDataInner).instanceOf tuple).evalGraph.base.eval
      (((section96GeometryInner family sel ldDataInner).uniform.bEquiv tuple).symm
        (Classical.choice (section96GeometryInner family sel ldDataInner).uniformBNonempty)) σ j
  -- Reading: the inner codeword
  -- `innerCodeword f tupleD' b_out` is the outer B-vertex codeword `C_{B_out}(b_out)` transported
  -- into `inner.sourceDomain` (which is `outer.targetDomain` by the equality
  -- `section96GeometryInner_sourceDomain_eq_outer_targetDomain`), via `encodedEquivOfEq`.  The
  -- outer codeword is `outerChosenCB` (chosen from the encoding property of the §9.1 construction).
  innerCodeword := fun f tupleD' b_out =>
    FunctionDomain.encodedEquivOfEq
      (section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced
        family sel balancedData ldDataInner).symm
      (outerChosenCB (section96GeometryOuter_balanced family sel balancedData) tupleD' f b_out)
  innerEvalAtSlot_eq := by
    -- Both `innerEvalAtSlot tuple σ j` (= `inner.eval (b₀ tuple) σ j`) and
    -- `inner.eval b σ j` reduce via `eval_targetEvalPoints` to `targetEvalValueEquiv tuple (σ.1
    -- (targetEvalPoints tuple · j))`; `targetEvalPoints_bIndep` equates the two query points.
    intro tuple b σ j
    rw [(section96GeometryInner family sel ldDataInner).eval_targetEvalPoints tuple
        (((section96GeometryInner family sel ldDataInner).uniform.bEquiv tuple).symm
          (Classical.choice (section96GeometryInner family sel ldDataInner).uniformBNonempty)) σ j,
      (section96GeometryInner family sel ldDataInner).eval_targetEvalPoints tuple b σ j,
      (section96GeometryInner family sel ldDataInner).targetEvalPoints_bIndep tuple
        (((section96GeometryInner family sel ldDataInner).uniform.bEquiv tuple).symm
          (Classical.choice (section96GeometryInner family sel ldDataInner).uniformBNonempty)) b j]
  innerMsgToOuterTarget_value := by
    intro fin p
    -- With `hdom` the domain equality
    -- `section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced`,
    -- `innerMsgToOuterTarget = decodedEquivOfEq hdom`, and
    -- `innerSourceEquiv = pointEquivOfEq hdom`, `innerValueEquiv = valueEquivOfEq hdom`,
    -- so the law is exactly `FunctionDomain.decodedEquivOfEq_apply`.
    simp only [section96GeometryInnerSourceEquiv_balanced, section96GeometryInnerValueEquiv_balanced]
    exact FunctionDomain.decodedEquivOfEq_apply _ fin p
  -- `edgeQueriedPoint` at `(right e_out, edgePathSlot e_out h)` recovers
  -- `e_out` (the slot/incoming-enum roundtrip cancels), and depth 1 forces the recovered `h = 0`
  -- to equal the given `h`, matching the outer `pointSpec` on the RHS.
  edgeQueriedPoint_spec := by
    intro tuple e_out h
    -- Cancel the slot roundtrip, then the incoming-enum roundtrip, recovering `e_out`; the only
    -- remaining point is the ancestor depth `0` vs the given `h` (depth 1, so `Fin 1` is a
    -- subsingleton).
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    congr 2
  -- By definition `targetValueEquiv = inner.targetEvalValueEquiv tuple0 ≫
  -- innerValueEquiv ≫ outerTree.valueEquiv`; tuple-independence rewrites `tuple0 ↦ tupleIn`.
  targetValueEquiv_factors := by
    intro tupleIn x
    show (section96GeometryOuterTree_balanced family sel balancedData).valueEquiv
        ((section96GeometryInnerValueEquiv_balanced family sel balancedData ldDataInner)
          ((section96GeometryInner family sel ldDataInner).targetEvalValueEquiv
            (fun _ _ => Classical.choice
              (section96GeometryInner family sel ldDataInner).sourcePointNonempty) x)) = _
    rw [(section96GeometryInner family sel ldDataInner).targetEvalValueEquiv_tupleIndep
      (fun _ _ => Classical.choice (section96GeometryInner family sel ldDataInner).sourcePointNonempty)
      tupleIn]
  -- Reading law:
  -- `valueEquiv (innerValueEquiv (C_in.1 (innerSourceEquiv.symm (targetEvalPoints b q)))) = f (tuple q)`.
  -- `innerCodeword` is `encodedEquivOfEq hdom.symm (outerChosenCB)` (with `hdom` the domain
  -- equality above), so by the encoded/decoded
  -- transport (`encodedEquivOfEq_decoded`, `decodedEquivOfEq_apply`) the point/value transports
  -- through `hdom.symm` cancel against `innerSourceEquiv`/`innerValueEquiv` (= the forward
  -- `pointEquivOfEq`/`valueEquivOfEq` of `hdom`), reducing the LHS to
  -- `valueEquiv (C_{B_out}(b).1 (targetEvalPoints b q))` = `f (tuple q)` by `outerChosenCB_reads`.
  innerCodeword_reads := by
    intro f tupleD' b_out q
    classical
    -- An incoming edge of `b_out` (right-regular: `degRight > 0`).
    have hedge := (section96OuterIncomingEnum_balanced family sel balancedData tupleD' b_out
      ⟨0, (section96GeometryOuter_balanced family sel balancedData).params.degRight_pos⟩).2
    -- Cancel the domain-equality transports against `innerValueEquiv`/`innerSourceEquiv`,
    -- reducing the inner codeword's evaluation to the outer codeword's; then apply the outer
    -- reads law.
    show (section96GeometryOuterTree_balanced family sel balancedData).valueEquiv
        ((FunctionDomain.valueEquivOfEq _)
          ((FunctionDomain.encodedToDecoded _
              (FunctionDomain.encodedEquivOfEq _
                (outerChosenCB (section96GeometryOuter_balanced family sel balancedData) tupleD' f b_out))).1
            ((FunctionDomain.pointEquivOfEq _).symm _))) = _
    rw [innerCodewordTransport_eval
      (section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced
        family sel balancedData ldDataInner)
      (outerChosenCB (section96GeometryOuter_balanced family sel balancedData) tupleD' f b_out)
      ((section96GeometryOuterTree_balanced family sel balancedData).targetEvalPoints tupleD' b_out q)]
    exact outerChosenCB_reads (section96GeometryOuter_balanced family sel balancedData)
      (section96GeometryOuterTree_balanced family sel balancedData) tupleD' f b_out q
      _ hedge
  -- Tree consistency. Build the node values `σ : U_a → 𝔽` as in the paper: prefix nodes carry the
  -- outer node values (the `leafEvalOf` tree-consistency of the chosen A-codeword, from
  -- `sat_treeSat_iff`), and the final level carries `Q_{ξout}(pnt_in(a_in))`, the chosen B-codeword
  -- at the inner point. Condition 1 reduces to the `leafEvalOf` table; condition 2 is the
  -- final-level value, well-defined per leaf by `outerChosenCB_leaf_welldef`.
  innerCodeword_treeConsistent := by
    intro f tupleD' a_out a_in
    classical
    have hlaw : RMRRTreeReaderGraphLabelEvalLaw
        (section96GeometryOuter_balanced family sel balancedData)
        (section96GeometryOuterTree_balanced family sel balancedData) :=
      section96GeometryOuterTree_graphLabelEvalLaw_balanced family sel balancedData
    -- An outgoing edge of `a_out` (left-regular: `degLeft > 0`) to witness `sat a_out (CA a_out)`.
    have he0left :
        ((section96GeometryOuter_balanced family sel balancedData).instanceOf tupleD').evalGraph.graph.left
          ((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out
            ⟨0, (section96GeometryOuter_balanced family sel balancedData).params.degLeft_pos⟩).1 = a_out :=
      ((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out
        ⟨0, (section96GeometryOuter_balanced family sel balancedData).params.degLeft_pos⟩).2
    -- Outer sat of the chosen A-codeword ⟹ tree-consistency of its `leafEvalOf` table.
    have hsat := outerChosenCA_sat (section96GeometryOuter_balanced family sel balancedData) tupleD' f
      ((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out
        ⟨0, (section96GeometryOuter_balanced family sel balancedData).params.degLeft_pos⟩).1
    rw [he0left] at hsat
    have hconsistent :
        TreeConsistent ((section96GeometryOuterTree_balanced family sel balancedData).treeShape tupleD' a_out)
          ((section96GeometryOuterTree_balanced family sel balancedData).leafEvalOf tupleD' a_out
            (FunctionDomain.encodedToDecoded
              ((section96GeometryOuter_balanced family sel balancedData).instanceOf tupleD').SigmaA
              (outerChosenCA (section96GeometryOuter_balanced family sel balancedData) tupleD' f a_out))) :=
      ((section96GeometryOuterTree_balanced family sel balancedData).sat_treeSat_iff tupleD' a_out _).mp hsat
    -- `nv₀` covers depths `0 .. depth-1`; override the depth-`depth` (leaf) nodes for condition 2.
    set nv₀ := hconsistent.nodeVal with hnv0
    -- The value carrier `𝔽 = outer.targetDomain.Value` is nonempty (a decoded inner message
    -- evaluated at a source point, transported through `innerValueEquiv`).
    have : Nonempty (section96GeometryOuter_balanced family sel balancedData).targetDomain.Value :=
      ⟨(section96GeometryInnerValueEquiv_balanced family sel balancedData ldDataInner)
        ((Classical.choice
            (section96GeometryInner family sel ldDataInner).sourceDecodedNonempty).1
          (Classical.choice (section96GeometryInner family sel ldDataInner).sourcePointNonempty))⟩
    -- The per-leaf final value (paper `σ₂(ξ_out)`): pick any outgoing edge of `a_out` whose reader
    -- leaf is `ξ`; value = `innerValueEquiv (C_in(right e).1 (pointAssoc a_in))`.  Well-defined by
    -- `outerChosenCB_leaf_welldef`.
    set leafVal : ((section96GeometryOuterTree_balanced family sel balancedData).treeShape tupleD' a_out).Leaf →
        (section96GeometryOuter_balanced family sel balancedData).targetDomain.Value :=
      fun ξ =>
        if hex : ∃ e, ((section96GeometryOuter_balanced family sel balancedData).instanceOf
              tupleD').evalGraph.graph.left e = a_out ∧
            (section96GeometryOuterTree_balanced family sel balancedData).omegaToLeaf tupleD' a_out
              ((section96GeometryOuterTree_balanced family sel balancedData).readerOmega tupleD'
                (((section96GeometryOuter_balanced family sel balancedData).instanceOf
                  tupleD').evalGraph.graph.label e)) = ξ then
          (section96GeometryInnerValueEquiv_balanced family sel balancedData ldDataInner)
            ((FunctionDomain.encodedToDecoded
                (section96GeometryInner family sel ldDataInner).sourceDomain
                (FunctionDomain.encodedEquivOfEq
                  (section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced
                    family sel balancedData ldDataInner).symm
                  (outerChosenCB (section96GeometryOuter_balanced family sel balancedData) tupleD' f
                    (((section96GeometryOuter_balanced family sel balancedData).instanceOf
                      tupleD').evalGraph.graph.right hex.choose)))).1
              ((section96GeometryInner family sel ldDataInner).uniform.pointAssoc a_in))
        else Classical.arbitrary _ with hleafVal
    -- Combined node value: leaf nodes (depth = treeShape.depth) carry `leafVal`, prefixes `nv₀`.
    refine ⟨fun node =>
      if hd : node.1.1 = ((section96GeometryOuterTree_balanced family sel balancedData).treeShape
          tupleD' a_out).depth then
        leafVal (fun j => node.2 ⟨j.1, by rw [hd]; exact j.2⟩)
      else nv₀ node, ?_, ?_⟩
    · -- Condition 1 (prefix levels).
      intro i_out _xi_in h
      simp only
      -- `e_out = (outEdges a_out i_out).1`; its left endpoint is `a_out`.
      have hleft :
          ((section96GeometryOuter_balanced family sel balancedData).instanceOf tupleD').evalGraph.graph.left
            ((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out i_out).1
              = a_out :=
        ((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out i_out).2
      -- Outer depth is `1`, so `h.1 = 0` and the prefix node sits strictly above the leaf level.
      have hdepth1 : (section96GeometryOuter_balanced family sel balancedData).params.depth = 1 :=
        (section96RunOuterProducer_balanced family sel balancedData).depth_eq
      have hh0 : h.1 = 0 := by have hb := h.2; omega
      -- Reduce the edge-query expression: `edgeQueriedPoint b_out (edgePathSlot e_out h)` cancels to
      -- `innerSourceEquiv.symm (pointSpec a_out (omegaToLeaf (readerOmega (label e_out))) ⟨0⟩)`.
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      -- Expose the transports underlying `innerValueEquiv`/`innerSourceEquiv`.
      simp only [section96GeometryInnerValueEquiv_balanced, section96GeometryInnerSourceEquiv_balanced]
      -- RHS: the prefix node sits at depth `h.1 < depth`, so the combined nodeVal picks `nv₀`.
      have hnodeDepth :
          ¬ (((section96GeometryOuterTree_balanced family sel balancedData).treeShape tupleD' a_out).nodeAt
                ((section96GeometryOuterTree_balanced family sel balancedData).omegaToLeaf tupleD' a_out
                  ((section96GeometryOuterTree_balanced family sel balancedData).readerOmega tupleD'
                    (((section96GeometryOuter_balanced family sel balancedData).instanceOf
                      tupleD').evalGraph.graph.label
                      (((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out)
                        i_out).1)))
                ⟨h.1, by rw [(section96GeometryOuterTree_balanced family sel balancedData).treeShape_depth_eq
                  tupleD' a_out]; exact Nat.lt_succ_of_lt h.2⟩).1.1 =
            ((section96GeometryOuterTree_balanced family sel balancedData).treeShape tupleD' a_out).depth := by
        simp only [RegularTreeShape.nodeAt]
        rw [(section96GeometryOuterTree_balanced family sel balancedData).treeShape_depth_eq tupleD' a_out]
        omega
      rw [dite_eq_right hnodeDepth]
      -- LHS: replace `left e_out` with `a_out`, then cancel the transport.
      rw [show
          ((section96GeometryOuter_balanced family sel balancedData).instanceOf tupleD').evalGraph.graph.left
              (((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out) i_out).1
            = a_out from hleft,
        innerCodewordTransport_eval
          (section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced
            family sel balancedData ldDataInner)
          (outerChosenCB (section96GeometryOuter_balanced family sel balancedData) tupleD' f
            (((section96GeometryOuter_balanced family sel balancedData).instanceOf tupleD').evalGraph.graph.right
              (((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out) i_out).1))
          _,
        outerChosenCB_pointSpec_eq_leafEvalOf (section96GeometryOuter_balanced family sel balancedData)
          (section96GeometryOuterTree_balanced family sel balancedData) hlaw tupleD' f a_out
          (((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out) i_out).1
          hleft ⟨0, by rw [hdepth1]; norm_num⟩,
        hnv0, hconsistent.nodeVal_spec]
      -- The `nodeAt` indices agree (both at depth `h.1 = 0`).
      congr 2
      · ext1; simp only; omega
    · -- Condition 2 (final level).
      intro i_out
      simp only
      -- `e_out`'s left endpoint is `a_out`.
      have hleft :
          ((section96GeometryOuter_balanced family sel balancedData).instanceOf tupleD').evalGraph.graph.left
            ((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out i_out).1
              = a_out :=
        ((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out i_out).2
      set ξleaf := (section96GeometryOuterTree_balanced family sel balancedData).omegaToLeaf tupleD' a_out
        ((section96GeometryOuterTree_balanced family sel balancedData).readerOmega tupleD'
          (((section96GeometryOuter_balanced family sel balancedData).instanceOf tupleD').evalGraph.graph.label
            (((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out) i_out).1))
        with hξleaf
      -- RHS: the leaf node sits at depth `= depth`, so the combined nodeVal picks `leafVal`, and the
      -- reconstructed leaf argument is `ξleaf` (the depth-`depth` node's prefix is the leaf).
      rw [dite_eq_left (by simp only [RegularTreeShape.nodeAt])]
      -- Replace the reconstructed leaf by `ξleaf` (proof-irrelevant `Fin` bound, prefix is the leaf).
      conv_rhs => rw [show
        (leafVal fun j => (((section96GeometryOuterTree_balanced family sel balancedData).treeShape
              tupleD' a_out).nodeAt ξleaf
              ⟨((section96GeometryOuterTree_balanced family sel balancedData).treeShape tupleD' a_out).depth,
                Nat.lt_succ_self _⟩).2 ⟨j.1, j.2⟩) = leafVal ξleaf from by
        congr 1]
      -- Unfold `leafVal` at `ξleaf`: the witness exists (`e_out`), and by label-leaf
      -- well-definedness the chosen B-codeword matches `C_{B_out}(right e_out)`.
      have hex : ∃ e, ((section96GeometryOuter_balanced family sel balancedData).instanceOf
            tupleD').evalGraph.graph.left e = a_out ∧
          (section96GeometryOuterTree_balanced family sel balancedData).omegaToLeaf tupleD' a_out
            ((section96GeometryOuterTree_balanced family sel balancedData).readerOmega tupleD'
              (((section96GeometryOuter_balanced family sel balancedData).instanceOf
                tupleD').evalGraph.graph.label e)) = ξleaf :=
        ⟨((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out i_out).1,
          hleft, hξleaf.symm⟩
      simp only [hleafVal, dite_eq_left hex]
      -- The well-definedness: `outerChosenCB (right hex.choose) = outerChosenCB (right e_out)`.
      have hwd :
          outerChosenCB (section96GeometryOuter_balanced family sel balancedData) tupleD' f
              (((section96GeometryOuter_balanced family sel balancedData).instanceOf tupleD').evalGraph.graph.right
                hex.choose) =
            outerChosenCB (section96GeometryOuter_balanced family sel balancedData) tupleD' f
              (((section96GeometryOuter_balanced family sel balancedData).instanceOf tupleD').evalGraph.graph.right
                ((section96GeometryOuterTree_balanced family sel balancedData).outEdges tupleD' a_out i_out).1) :=
        outerChosenCB_leaf_welldef (section96GeometryOuter_balanced family sel balancedData)
          (section96GeometryOuterTree_balanced family sel balancedData) tupleD' f a_out _ _
          hex.choose_spec.1 hleft (by rw [hex.choose_spec.2, hξleaf])
      rw [hwd]
  -- The satisfaction step (Prop 16.4). `σ` is the per-label
  -- function-space realizer of the committed family `g` (`leafProjSurj`, from the §10
  -- RM-LPR function-space `Σ_A = Ω̄ → SigmaA` through the §8.6/§13 reshapes), with the uncovered
  -- labels filled by the constant message `targetConstantMsg (nodeVal root)` (the RM
  -- completion step). The projection is per label, `proj a σ ξ = g ξ =
  -- innerMsgToOuterTarget f` on selected `ξ`, not a single default. `sat` holds because at depth 1
  -- every leaf's root value equals the common `nodeVal(root)` — by `hnode` on selected leaves and
  -- by `hconstMsg` on the rest. This is `section96OuterCompletion_generic`.
  outerCompletion :=
    section96OuterCompletion_generic
      (section96GeometryOuter_balanced family sel balancedData)
      (section96GeometryOuterTree_balanced family sel balancedData)
      (section96GeometryInner family sel ldDataInner).sourceDomain
      (section96GeometryInnerSourceEquiv_balanced family sel balancedData ldDataInner)
      (section96GeometryInnerValueEquiv_balanced family sel balancedData ldDataInner)
      (FunctionDomain.decodedEquivOfEq
        (section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced family sel balancedData ldDataInner))
      (by
        intro fin p
        simp only [section96GeometryInnerSourceEquiv_balanced, section96GeometryInnerValueEquiv_balanced]
        exact FunctionDomain.decodedEquivOfEq_apply _ fin p)
      ((section96OuterData_of_balanced family sel balancedData).targetConstantMsg)
      ((section96OuterData_of_balanced family sel balancedData).targetConstantMsg_apply)
      (lemma91OuterTreeReader_leafProjSurj
        (section96GeometryOuter_balanced family sel balancedData)
        (section96RunOuterProducer_balanced family sel balancedData).depth_eq
        (section96OuterData_of_balanced family sel balancedData))
      (section96GeometryOuterTree_graphLabelEvalLaw_balanced family sel balancedData)
      (fun tuple => (section96OuterData_of_balanced family sel balancedData).readerOmega_surjective tuple)
      (fun tuple a => ((section96OuterData_of_balanced family sel balancedData).omegaToLeafEquiv tuple a).surjective)
      ⟨(section96GeometryInnerValueEquiv_balanced family sel balancedData ldDataInner)
        ((Classical.choice
            (section96GeometryInner family sel ldDataInner).sourceDecodedNonempty).1
          (Classical.choice (section96GeometryInner family sel ldDataInner).sourcePointNonempty))⟩
      (section96RunOuterProducer_balanced family sel balancedData).depth_eq

/-- Version of `section96GeometryData_of` for the balanced §9.1 outer construction. It adds the
canonical leaf-labelling surjectivity of the balanced outer reader
(`section96OuterData_of_balanced`) to the balanced geometry-extraction datum, giving the full
`Lemma93GeometryData` over the balanced outer and the exact inner geometry. -/
noncomputable def section96GeometryData_of_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    (geom :
      Lemma93GeometryExtractionData
        (section96GeometryOuter_balanced family sel balancedData)
        (section96GeometryOuterTree_balanced family sel balancedData)
        (section96GeometryInner family sel ldDataInner)) :
    Lemma93GeometryData
      (section96GeometryOuter_balanced family sel balancedData)
      (section96GeometryOuterTree_balanced family sel balancedData)
      (section96GeometryInner family sel ldDataInner) where
  innerSourceEquiv := geom.innerSourceEquiv
  innerValueEquiv := geom.innerValueEquiv
  targetValueEquiv := geom.targetValueEquiv
  targetPointNonempty := geom.targetPointNonempty
  omegaNonempty := geom.omegaNonempty
  innerMsgToOuterTarget := geom.innerMsgToOuterTarget
  edgeQueriedPoint := geom.edgeQueriedPoint
  edgePathSlot := geom.edgePathSlot
  innerEvalAtSlot := geom.innerEvalAtSlot
  innerCodeword := geom.innerCodeword
  innerEvalAtSlot_eq := geom.innerEvalAtSlot_eq
  innerMsgToOuterTarget_value := geom.innerMsgToOuterTarget_value
  edgeQueriedPoint_spec := geom.edgeQueriedPoint_spec
  targetValueEquiv_factors := geom.targetValueEquiv_factors
  outerOmegaToLeaf_surjective := by
    intro tuple a_out
    exact ((section96OuterData_of_balanced family sel balancedData).omegaToLeafEquiv tuple a_out).surjective
  innerCodeword_reads := geom.innerCodeword_reads
  innerCodeword_treeConsistent := geom.innerCodeword_treeConsistent
  outerCompletion := geom.outerCompletion

/-- Version of `section96CompositionData_fromProducer` for the balanced §9.1 outer
construction: the `Section96CompositionData` over `section96RunOuterProducer_balanced` (with
`section96OuterData_of_balanced`) and the exact §9.2 inner construction
(`section96RunInnerProducer`, `section96InnerData_of`). The matching side conditions use the
balanced lemmas `section96RunOuterProducer_same_field_balanced`,
`section96RunInnerProducer_target_same_field_balanced` and
`section96RunOuterProducer_depth_le_decoding_balanced`; the inner list bound is the exact one. -/
noncomputable def section96CompositionData_fromProducer_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    (geometryData :
      Lemma93GeometryData (section96RunOuterProducer_balanced family sel balancedData).algorithm
        (lemma91OuterTreeReader (section96RunOuterProducer_balanced family sel balancedData).algorithm
          (section96RunOuterProducer_balanced family sel balancedData).depth_eq
          (section96OuterData_of_balanced family sel balancedData))
        (section96RunInnerProducer family sel ldDataInner).algorithm)
    (inner_source_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.source =
        (section96RunOuterProducer_balanced family sel balancedData).algorithm.target)
    (inner_tupleArity_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.tupleArity =
        (section96RunOuterProducer_balanced family sel balancedData).algorithm.tupleArity +
          (section96RunOuterProducer_balanced family sel balancedData).algorithm.params.degRight *
            (section96RunOuterProducer_balanced family sel balancedData).algorithm.params.depth)
    (inner_tupleCount_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.tupleCount = 1)
    (composed_deltaMin_lt_one :
      lemma161DeltaMin (2 : ℝ) (15 : ℝ)
        (section96RunOuterProducer_balanced family sel balancedData).algorithm.quality.deltaMin
        (section96RunInnerProducer family sel ldDataInner).algorithm.quality.deltaMin
        (section96RunOuterProducer_balanced family sel balancedData).algorithm.target.decodingDegree
        (section96RunOuterProducer_balanced family sel balancedData).algorithm.target.fieldCard < 1) :
    Section96CompositionData (section96RunOuterProducer_balanced family sel balancedData).algorithm
      (section96RunInnerProducer family sel ldDataInner).algorithm where
  outer_depth_eq_one := (section96RunOuterProducer_balanced family sel balancedData).depth_eq
  outerData := section96OuterData_of_balanced family sel balancedData
  innerData := section96InnerData_of family sel ldDataInner
  geometryData := geometryData
  inner_source_eq := inner_source_eq
  outer_same_field := section96RunOuterProducer_same_field_balanced family sel balancedData
  inner_target_same_field :=
    section96RunInnerProducer_target_same_field_balanced family sel balancedData ldDataInner
  inner_tupleArity_eq := inner_tupleArity_eq
  inner_tupleCount_eq := inner_tupleCount_eq
  outer_depth_le_decoding := section96RunOuterProducer_depth_le_decoding_balanced family sel balancedData
  b₁ := 2
  b₂ := 15
  b₁_ge_one := by norm_num
  b₂_ge_one := by norm_num
  inner_list_bound := section96RunInnerProducer_listMax_bound family sel ldDataInner
  composed_deltaMin_lt_one := composed_deltaMin_lt_one

/-- **The balanced composition data gives a §16 composition input.** `section96CompositionInput_of`
(generic in `outer`/`inner`/`data`) accepts the balanced composition data, so the balanced outer
and exact inner combine into a `Lemma161CompositionInput`. Likewise
`section96Lemma93RealizationInputs_of` takes the construction outputs and the composition `data`
explicitly and never refers to the exact `section96RunOuterProducer`, so it applies to
`section96RunOuterProducer_balanced`/`section96CompositionData_fromProducer_balanced` directly. -/
example
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    (geometryData :
      Lemma93GeometryData (section96RunOuterProducer_balanced family sel balancedData).algorithm
        (lemma91OuterTreeReader (section96RunOuterProducer_balanced family sel balancedData).algorithm
          (section96RunOuterProducer_balanced family sel balancedData).depth_eq
          (section96OuterData_of_balanced family sel balancedData))
        (section96RunInnerProducer family sel ldDataInner).algorithm)
    (inner_source_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.source =
        (section96RunOuterProducer_balanced family sel balancedData).algorithm.target)
    (inner_tupleArity_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.tupleArity =
        (section96RunOuterProducer_balanced family sel balancedData).algorithm.tupleArity +
          (section96RunOuterProducer_balanced family sel balancedData).algorithm.params.degRight *
            (section96RunOuterProducer_balanced family sel balancedData).algorithm.params.depth)
    (inner_tupleCount_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.tupleCount = 1)
    (composed_deltaMin_lt_one :
      lemma161DeltaMin (2 : ℝ) (15 : ℝ)
        (section96RunOuterProducer_balanced family sel balancedData).algorithm.quality.deltaMin
        (section96RunInnerProducer family sel ldDataInner).algorithm.quality.deltaMin
        (section96RunOuterProducer_balanced family sel balancedData).algorithm.target.decodingDegree
        (section96RunOuterProducer_balanced family sel balancedData).algorithm.target.fieldCard < 1) :
    Lemma161CompositionInput :=
  section96CompositionInput_of
    (section96CompositionData_fromProducer_balanced family sel balancedData ldDataInner
      geometryData inner_source_eq inner_tupleArity_eq inner_tupleCount_eq composed_deltaMin_lt_one)

/-- Version of `section96GeometryExtractionData_of_targetValueEquiv_apply_heq` for the
balanced §9.1 outer construction; it chains the balanced versions of the three component `HEq`
identities. -/
theorem section96GeometryExtractionData_of_targetValueEquiv_apply_heq_balanced
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (balancedData : Lemma82BalancedMaxDegreeMR21Data
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    (x : (section96GeometryInner family sel ldDataInner).targetDomain.Value) :
    HEq ((section96GeometryExtractionData_of_balanced family sel balancedData ldDataInner).targetValueEquiv x) x := by
  -- Unfold the 3-fold composite and chain the three component `HEq` identities.
  show HEq
    ((section96GeometryOuterTree_balanced family sel balancedData).valueEquiv
      ((section96GeometryInnerValueEquiv_balanced family sel balancedData ldDataInner)
        ((section96GeometryInner family sel ldDataInner).targetEvalValueEquiv
          (fun _ _ => Classical.choice
            (section96GeometryInner family sel ldDataInner).sourcePointNonempty) x))) x
  refine HEq.trans
    (section96GeometryOuterTree_valueEquiv_apply_heq_balanced family sel balancedData _) ?_
  refine HEq.trans
    (valueEquivOfEq_apply_heq
      (section96GeometryInner_sourceDomain_eq_outer_targetDomain_balanced family sel balancedData ldDataInner) _) ?_
  exact section96GeometryInner_targetEvalValueEquiv_apply_heq family sel ldDataInner _ x


/--
**The §9.3 realization at §9.6-selected parameters, from given composition data.**

Runs the §9.1/§9.2 constructions at the §9.6-selected parameters
(`section96RunOuter/InnerProducer`, with the MR21 `ldData`), assembles
`Section96Lemma93RealizationInputs` over their outputs via `section96Lemma93RealizationInputs_of`,
and passes it to the §16 assembly `section96Lemma93Realization` to obtain a
`Lemma93CompositionRealization` at the selected `input`. The remaining inputs are explicit
arguments:
* `ldDataOuter`/`ldDataInner`, the MR21 list-decoding data, used inside the constructions;
* `data`, the §16 composition geometry over the constructed algorithms (the structural facts
  from §10/§13/§18 carried through the reshapes, and `outerCompletion`, which cannot be read off
  the algorithm obtained by `Classical.choice` by `rfl`);
* the 16 matching facts from the Corollary 17 analysis, the numeric witnesses of the final RM-RR.
No soundness statement is an input of the constructions. -/
noncomputable def section96Lemma93Realization_concrete
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    (data :
      Section96CompositionData
        (section96RunOuterProducer family sel ldDataOuter).algorithm
        (section96RunInnerProducer family sel ldDataInner).algorithm)
    (algorithm_sourceDomain_eq :
      (lemma161_rmRightReader_composition (section96CompositionInput_of data)).some.algorithm.sourceDomain =
        input.sourceDomain)
    (sourceProfile_eq :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.source = input.source)
    (target_fieldCard_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.target.fieldCard =
        input.source.fieldCard)
    (target_dimension_eq_encodingDegree :
      (section96RunInnerProducer family sel ldDataInner).algorithm.target.dimension =
        (section96RunInnerProducer family sel ldDataInner).algorithm.target.encodingDegree)
    (target_dimension_bound :
      ∃ C : ℝ, 0 < C ∧
        ((section96RunInnerProducer family sel ldDataInner).algorithm.target.dimension : ℝ) ≤
          C *
            (PCP.logNatSize (input.tupleArity + input.Delta + 2) +
              PCP.logNatSize
                (Nat.clog 2 (input.source.encodingDegree + 2) + 2)))
    (tupleArity_eq :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.tupleArity = input.tupleArity)
    (tupleCount_eq :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.tupleCount = input.tupleCount)
    (outer_degLeft_eq :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.params.degLeft =
        family.toRightDegreeReductionProfile.T input.Delta ^ (2 : ℕ))
    (outer_degRight_eq :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.params.degRight =
        family.toRightDegreeReductionProfile.T input.Delta)
    (inner_degLeft_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.params.degLeft =
        family.toRightDegreeReductionProfile.T input.Delta ^ (2 : ℕ))
    (inner_degRight_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.params.degRight =
        family.toRightDegreeReductionProfile.T input.Delta)
    (size_bound :
      ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
        (((section96RunOuterProducer family sel ldDataOuter).algorithm.params.size *
            (section96RunInnerProducer family sel ldDataInner).algorithm.params.size : ℕ) : ℝ) ≤
          C *
            (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
            Real.rpow (input.source.fieldCard : ℝ) η *
            Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
            (input.Delta : ℝ) ^ (4 : ℕ))
    (block_bound :
      ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
        (((section96RunOuterProducer family sel ldDataOuter).algorithm.params.degLeft *
            (section96RunInnerProducer family sel ldDataInner).algorithm.params.block : ℕ) : ℝ) ≤
          C *
            Real.rpow
              ((1 + input.tupleArity + Nat.clog 2 (input.source.encodingDegree + 2) +
                input.Delta : ℕ) : ℝ) c *
            PCP.logNatSize input.source.fieldCard)
    (deltaMin_bound :
      FinalRMRRDeltaBoundWitness
        (lemma161DeltaMin data.b₁ data.b₂
          (section96RunOuterProducer family sel ldDataOuter).algorithm.quality.deltaMin
          (section96RunInnerProducer family sel ldDataInner).algorithm.quality.deltaMin
          (section96RunOuterProducer family sel ldDataOuter).algorithm.target.decodingDegree
          (section96RunOuterProducer family sel ldDataOuter).algorithm.target.fieldCard)
        input.source.decodingDegree input.tupleArity input.source.fieldCard
        input.subfieldCard input.source.dimension input.Delta)
    (listMax_polynomial :
      PolynomialListBoundWitness
        (fun δ => lemma161ListMax data.b₁ data.b₂
          (section96RunOuterProducer family sel ldDataOuter).algorithm.quality.listMax.bound δ)) :
    Lemma93CompositionRealization family.toRightDegreeReductionProfile lemma93PolyQ input :=
  section96Lemma93Realization family sel input
    (section96Lemma93RealizationInputs_of family sel input
      (section96RunOuterProducer family sel ldDataOuter)
      (section96RunInnerProducer family sel ldDataInner)
      data algorithm_sourceDomain_eq sourceProfile_eq target_fieldCard_eq
      target_dimension_eq_encodingDegree target_dimension_bound tupleArity_eq tupleCount_eq
      outer_degLeft_eq outer_degRight_eq inner_degLeft_eq inner_degRight_eq
      size_bound block_bound deltaMin_bound listMax_polynomial)

/--
**The §9.3 realization at §9.6-selected parameters, with the composition data built from the
geometry extraction datum.**

As `section96Lemma93Realization_concrete`, except that the §16 composition
`data : Section96CompositionData …` is built here by `section96CompositionData_fromProducer`,
with the geometry data from `section96GeometryData_of`. The outer tree-reader geometry
(`section96OuterData_of`) and the inner tree-reader geometry (`section96InnerData_of`) come from
the constructions (they are `section91GenuineOuterBundle` / `section92GenuineInnerBundle`), while
the §16 geometry extraction datum `geom` and the §16 matching side conditions are explicit
hypotheses, as are the Corollary 17 matching facts (the same ones
`section96Lemma93Realization_concrete` takes) and the MR21 data `ldData` used by the
constructions. The `geom` parameter contains the evaluation-point identification and the §16
greedy `outerCompletion`. No soundness law is an input of the constructions. -/
noncomputable def section96Lemma93Realization_concrete_genuine
    (family : BipartiteExpanderFamily)
    (sel : Section96SelectedParameters 12 family.toRightDegreeReductionProfile)
    (input : Lemma93FinalRMRRConstructionInput family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input sel.toOuterRealization.fst)
      (lemma91ToLemma82Realization sel.toOuterRealization.snd))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input sel.toInnerRealization.fst)
      (lemma92ToLemma81Realization sel.toInnerRealization.snd))
    -- The §16 composition geometry extraction data:
    (geom :
      Lemma93GeometryExtractionData
        (section96GeometryOuter family sel ldDataOuter)
        (section96GeometryOuterTree family sel ldDataOuter)
        (section96GeometryInner family sel ldDataInner))
    -- The §16 matching side conditions:
    (inner_source_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.source =
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target)
    (inner_tupleArity_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.tupleArity =
        (section96RunOuterProducer family sel ldDataOuter).algorithm.tupleArity +
          (section96RunOuterProducer family sel ldDataOuter).algorithm.params.degRight *
            (section96RunOuterProducer family sel ldDataOuter).algorithm.params.depth)
    (inner_tupleCount_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.tupleCount = 1)
    (composed_deltaMin_lt_one :
      lemma161DeltaMin (2 : ℝ) (15 : ℝ)
        (section96RunOuterProducer family sel ldDataOuter).algorithm.quality.deltaMin
        (section96RunInnerProducer family sel ldDataInner).algorithm.quality.deltaMin
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target.decodingDegree
        (section96RunOuterProducer family sel ldDataOuter).algorithm.target.fieldCard < 1)
    -- The Corollary 17 and structural matching facts (as in
    -- `section96Lemma93Realization_concrete`):
    (algorithm_sourceDomain_eq :
      (lemma161_rmRightReader_composition
          (section96CompositionInput_of
            (section96CompositionData_fromProducer family sel ldDataOuter ldDataInner
              (section96GeometryData_of family sel ldDataOuter ldDataInner geom)
              inner_source_eq inner_tupleArity_eq inner_tupleCount_eq
              composed_deltaMin_lt_one))).some.algorithm.sourceDomain =
        input.sourceDomain)
    (sourceProfile_eq :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.source = input.source)
    (target_fieldCard_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.target.fieldCard =
        input.source.fieldCard)
    (target_dimension_eq_encodingDegree :
      (section96RunInnerProducer family sel ldDataInner).algorithm.target.dimension =
        (section96RunInnerProducer family sel ldDataInner).algorithm.target.encodingDegree)
    (target_dimension_bound :
      ∃ C : ℝ, 0 < C ∧
        ((section96RunInnerProducer family sel ldDataInner).algorithm.target.dimension : ℝ) ≤
          C *
            (PCP.logNatSize (input.tupleArity + input.Delta + 2) +
              PCP.logNatSize
                (Nat.clog 2 (input.source.encodingDegree + 2) + 2)))
    (tupleArity_eq :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.tupleArity = input.tupleArity)
    (tupleCount_eq :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.tupleCount = input.tupleCount)
    (outer_degLeft_eq :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.params.degLeft =
        family.toRightDegreeReductionProfile.T input.Delta ^ (2 : ℕ))
    (outer_degRight_eq :
      (section96RunOuterProducer family sel ldDataOuter).algorithm.params.degRight =
        family.toRightDegreeReductionProfile.T input.Delta)
    (inner_degLeft_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.params.degLeft =
        family.toRightDegreeReductionProfile.T input.Delta ^ (2 : ℕ))
    (inner_degRight_eq :
      (section96RunInnerProducer family sel ldDataInner).algorithm.params.degRight =
        family.toRightDegreeReductionProfile.T input.Delta)
    (size_bound :
      ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
        (((section96RunOuterProducer family sel ldDataOuter).algorithm.params.size *
            (section96RunInnerProducer family sel ldDataInner).algorithm.params.size : ℕ) : ℝ) ≤
          C *
            (((input.tupleCount + input.source.fieldCard ^ input.source.dimension : ℕ) : ℝ)) *
            Real.rpow (input.source.fieldCard : ℝ) η *
            Real.rpow (input.subfieldCard : ℝ) (2 * (input.source.dimension : ℝ)) *
            (input.Delta : ℝ) ^ (4 : ℕ))
    (block_bound :
      ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
        (((section96RunOuterProducer family sel ldDataOuter).algorithm.params.degLeft *
            (section96RunInnerProducer family sel ldDataInner).algorithm.params.block : ℕ) : ℝ) ≤
          C *
            Real.rpow
              ((1 + input.tupleArity + Nat.clog 2 (input.source.encodingDegree + 2) +
                input.Delta : ℕ) : ℝ) c *
            PCP.logNatSize input.source.fieldCard)
    (deltaMin_bound :
      FinalRMRRDeltaBoundWitness
        (lemma161DeltaMin (2 : ℝ) (15 : ℝ)
          (section96RunOuterProducer family sel ldDataOuter).algorithm.quality.deltaMin
          (section96RunInnerProducer family sel ldDataInner).algorithm.quality.deltaMin
          (section96RunOuterProducer family sel ldDataOuter).algorithm.target.decodingDegree
          (section96RunOuterProducer family sel ldDataOuter).algorithm.target.fieldCard)
        input.source.decodingDegree input.tupleArity input.source.fieldCard
        input.subfieldCard input.source.dimension input.Delta)
    (listMax_polynomial :
      PolynomialListBoundWitness
        (fun δ => lemma161ListMax (2 : ℝ) (15 : ℝ)
          (section96RunOuterProducer family sel ldDataOuter).algorithm.quality.listMax.bound δ)) :
    Lemma93CompositionRealization family.toRightDegreeReductionProfile lemma93PolyQ input :=
  section96Lemma93Realization_concrete family sel input ldDataOuter ldDataInner
    (section96CompositionData_fromProducer family sel ldDataOuter ldDataInner
      (section96GeometryData_of family sel ldDataOuter ldDataInner geom)
      inner_source_eq inner_tupleArity_eq inner_tupleCount_eq composed_deltaMin_lt_one)
    algorithm_sourceDomain_eq sourceProfile_eq target_fieldCard_eq
    target_dimension_eq_encodingDegree target_dimension_bound tupleArity_eq tupleCount_eq
    outer_degLeft_eq outer_degRight_eq inner_degLeft_eq inner_degRight_eq
    size_bound block_bound deltaMin_bound listMax_polynomial

/--
The data realizing Lemma 9.3 through the §9.6 parameter selection.

This is the datum used by `lemma93_compositionRealization`. The inner construction is the
§9.6-selected §9.2 output, and the §16 composition records the paper's condition `D_in = D_1` as
`composition.inner_source_eq`. The `realizationInputs` datum ties the selected §9.1/§9.2 outputs
to the realized Lemma 9.3 input and carries the §16 composition data over those outputs.
-/
structure Lemma93SelectedProducerRealizationData
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ) where
  selected : Section96SelectedParameters 12 family.toRightDegreeReductionProfile
  realizationInputs : Section96Lemma93RealizationInputs family selected input.input

namespace Lemma93SelectedProducerRealizationData

/-- The paper's §9.3 condition (2): the inner §9.2 source is the §9.1 outer target. -/
theorem inner_source_eq_outer_target
    {family : BipartiteExpanderFamily}
    {input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma93SelectedProducerRealizationData family input) :
    data.realizationInputs.composition.inner.source =
      data.realizationInputs.composition.outer.target :=
  data.realizationInputs.composition.inner_source_eq

/-- The selected §9.2 inner construction has the §16 arity `k + degRight_out * depth_out`. -/
theorem inner_tupleArity_eq_outer
    {family : BipartiteExpanderFamily}
    {input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma93SelectedProducerRealizationData family input) :
    data.realizationInputs.composition.inner.tupleArity =
      data.realizationInputs.composition.outer.tupleArity +
        data.realizationInputs.composition.outer.params.degRight *
          data.realizationInputs.composition.outer.params.depth :=
  data.realizationInputs.composition.inner_tupleArity_eq

/-- In Lemma 9.3's final parameters, the selected inner arity is `k + T(Delta)`. -/
theorem inner_tupleArity_eq_input_add_T
    {family : BipartiteExpanderFamily}
    {input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma93SelectedProducerRealizationData family input) :
    data.realizationInputs.composition.inner.tupleArity =
      input.input.tupleArity + family.toRightDegreeReductionProfile.T input.input.Delta := by
  calc
    data.realizationInputs.composition.inner.tupleArity =
        data.realizationInputs.composition.outer.tupleArity +
          data.realizationInputs.composition.outer.params.degRight *
            data.realizationInputs.composition.outer.params.depth :=
      data.realizationInputs.composition.inner_tupleArity_eq
    _ =
        input.input.tupleArity +
          family.toRightDegreeReductionProfile.T input.input.Delta * 1 := by
      rw [data.realizationInputs.tupleArity_eq, data.realizationInputs.outer_degRight_eq,
        data.realizationInputs.outer_depth_eq]
    _ = input.input.tupleArity + family.toRightDegreeReductionProfile.T input.input.Delta := by
      rw [Nat.mul_one]

/-- The selected inner §9.2 construction is the one-tuple construction required by §16. -/
theorem inner_tupleCount_eq_one
    {family : BipartiteExpanderFamily}
    {input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ}
    (data : Lemma93SelectedProducerRealizationData family input) :
    data.realizationInputs.composition.inner.tupleCount = 1 :=
  data.realizationInputs.composition.inner_tupleCount_eq

end Lemma93SelectedProducerRealizationData

/--
**The external inputs of §9.3.**

The two data that `lemma93SelectedProducerRealizationData_of_realized` takes as input, passed
in the same way as `ldData` throughout §8/§10:
* **`selected`**: a `Section96SelectedParameters` whose Reed-Muller `source` (and tuple
  arity/count and `Δ`) match the realized §9.3 `input`. Its analytic fields
  (`outerDeltaMin_lt_one` / `innerDeltaMin_lt_one` and their reduced forms) are the field-size
  conditions `δ_min < 1`. The §9.1/§9.2/§9.3 constructions work over an arbitrary field and only
  produce some `δ_min`; the condition `δ_min < 1` is required by the list-decoding lemmas they
  use (Lemmas 8.1/8.2/8.3/8.5/8.6 and the Theorem 18 analysis, e.g. in `Lemma83Assembly` and
  `SwitchingSides`), and it comes from the Corollary 17 parameter choice (`|𝔽|, |𝕂|, |𝕃|, Δ`
  large enough that `δ_min ≤ ε < 1`). It therefore appears as a hypothesis of
  `lemma93_finalRMRR_construction`.
* **`ldDataOuter` / `ldDataInner`**: the MR21 low-degree-test list-decoding data
  (`Lemma82RMLRListDecodingData` outer and `Lemma81RMLPRListDecodingData` inner), i.e. the input
  from Theorem 18 (Appendix B of the paper).
-/
structure Lemma93Section96Externals
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ) where
  /-- The §9.6 Corollary 17 selected parameters over the realized §9.3 source. Its `δ_min < 1`
  fields are the field-size conditions of the Corollary 17 parameter choice. -/
  selected : Section96SelectedParameters 12 family.toRightDegreeReductionProfile
  /-- The selected source profile is exactly the realized §9.3 source profile. -/
  selected_source_eq : selected.source = input.input.source
  /-- The selected tuple arity is the realized §9.3 arity `k`. -/
  selected_tupleArity_eq : selected.tupleArity = input.input.tupleArity
  /-- The selected tuple count is the realized §9.3 count `N`. -/
  selected_tupleCount_eq : selected.tupleCount = input.input.tupleCount
  /-- The selected right-degree-reduction parameter is the realized §9.3 `Δ`. -/
  selected_Delta_eq : selected.Delta = input.input.Delta
  /-- **Subfield coherence of the §9.6 selection.** The Corollary 17 selector picks the subfield
  `𝕂 = 𝔽_{p^{g₁}}` (with `|𝕂| ≤ 2^{O(loglog n)}`) to match the subfield size of the realized
  §9.3 input. Like `selected_source_eq`/`selected_tupleCount_eq`/`selected_Delta_eq`, it is a
  parameter-matching equality established by the selector, not an assumption about the size of
  the construction's output. -/
  selected_subfieldCard_eq :
    selected.fieldPrime ^ selected.subfieldDegree = input.input.subfieldCard
  /-- MR21 outer low-degree-test list-decoding data (Theorem 18). -/
  ldDataOuter : Lemma82RMLRListDecodingData
    (lemma91ToLemma82Input selected.toOuterRealization.fst)
    (lemma91ToLemma82Realization selected.toOuterRealization.snd)
  /-- MR21 inner low-degree-test list-decoding data (Theorem 18). -/
  ldDataInner : Lemma81RMLPRListDecodingData
    (lemma92ToLemma81Input selected.toInnerRealization.fst)
    (lemma92ToLemma81Realization selected.toInnerRealization.snd)
  /-- **Source-domain coherence of the §9.6 selection.** The §9.1 outer construction, run at the
  selected parameters, starts from the source domain of the realized §9.3 input: its
  `algorithm.sourceDomain` is `input.input.sourceDomain`. The §16 composition reduces `D ↦ D₂`
  without splitting the domain, so the composed source domain is `outer.sourceDomain`
  (`Lemma161CompositionOutput.sourceDomain_eq`), and this field gives the §9.3 identity
  `algorithm_sourceDomain_eq`. It states that the §9.6 selector picks the input's domain; it is
  not an assumption about the composed output. -/
  selected_sourceDomain_eq :
    (section96RunOuterProducer family selected ldDataOuter).algorithm.sourceDomain =
      input.input.sourceDomain
  /-- **§9.6 Corollary 17 field-size condition: outer absorption.** The composed threshold term
  `(2·b₁²·δ_min,out)^{1/(2b₂+3)}` of Lemma 16.1 (with `b₁ = 2`) is `< 1` iff `8·δ_min,out < 1`,
  i.e. the §9.1 outer error is `< 1/8`. This is the same field-size condition as the `δ_min < 1`
  thresholds of `selected`: the §9.1 construction works over an arbitrary field and produces some
  `δ_min,out`; the bound `< 1/8` comes from the Corollary 17 parameter choice (`|𝔽|`, `|𝕂|`, `Δ`
  large enough that the composed `δ_min ≤ ε`), not from the §9.3 construction. -/
  composed_outerDeltaMin_budget :
    8 * (section96RunOuterProducer family selected ldDataOuter).algorithm.quality.deltaMin < 1
  /-- **§9.6 Corollary 17 field-size condition: inner-code distance.** The §16 composed threshold
  term `(2·b₁·√(d'/|𝔽|))^{1/(b₂+1)}` (with `b₁ = 2`) is `< 1` iff `4·√(d'/|𝔽|) < 1`, i.e.
  `16·d' < |𝔽|`. This is a condition on the selected parameters (`d'` the decoding degree of the
  outer target, `|𝔽|` the field size): the Corollary 17 choice of `|𝔽|` large enough that
  `(d'·…/|𝔽|)^{Ω(1)} ≤ ε`. -/
  composed_distance_budget :
    2 * (2 : ℝ) *
      Real.sqrt
        (((section96RunOuterProducer family selected ldDataOuter).algorithm.target.decodingDegree : ℝ) /
          ((section96RunOuterProducer family selected ldDataOuter).algorithm.target.fieldCard : ℝ)) < 1

/-- Assemble the final Lemma 9.3 realization from the §9.6-selected realization datum. -/
noncomputable def lemma93CompositionRealization_ofSelectedProducerData
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (data : Lemma93SelectedProducerRealizationData family input) :
    Lemma93CompositionRealization family.toRightDegreeReductionProfile lemma93PolyQ input.input :=
  section96Lemma93Realization family data.selected input.input data.realizationInputs

/-- The target dimension of the selected §9.2 inner construction is at most
`C · (logNatSize (k + Δ + 2) + logNatSize (clog₂ (d + 2) + 2))` for some `C > 0`, i.e. double
logarithmic in the §9.3 input parameters. This is the `target_dimension_bound` field of
`lemma93SelectedProducerRealizationData_of_realized`. -/
theorem lemma93SelectedProducer_target_dimension_bound
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals family input) :
    ∃ C : ℝ, 0 < C ∧
      ((section96RunInnerProducer family externals.selected
          externals.ldDataInner).algorithm.target.dimension : ℝ) ≤
        C *
          (PCP.logNatSize (input.input.tupleArity + input.input.Delta + 2) +
            PCP.logNatSize
              (Nat.clog 2 (input.input.source.encodingDegree + 2) + 2)) := by
    -- `T(Δ) ≤ Ct·Δ` from the profile's Θ-linear bound (`Δ ≥ 1`).
    obtain ⟨ct, Ct, hct, hCt, hlin⟩ := family.toRightDegreeReductionProfile.T_theta_linear
    have hDelta1 : 1 ≤ externals.selected.Delta := externals.selected.Delta_pos
    have hT : (family.toRightDegreeReductionProfile.T externals.selected.Delta : ℝ) ≤
        Ct * (externals.selected.Delta : ℝ) := (hlin externals.selected.Delta hDelta1).2
    -- The inner construction's target-dimension bound: dim ≤ 12·logNatSize((k_in+1)·d_in).
    have hdimle :
        ((section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.target.dimension : ℝ) ≤
          (12 : ℝ) *
            PCP.logNatSize
              ((externals.selected.tupleArity +
                  family.toRightDegreeReductionProfile.T externals.selected.Delta + 1) *
                (4 * Nat.clog 2
                  ((externals.selected.tupleArity + 1) *
                    externals.selected.source.encodingDegree + 1))) := by
      have h := (section96RunInnerProducer family externals.selected
        externals.ldDataInner).target_dimension_le
      simpa using h
    -- The product-arg bound: (k_in+1)·d_in ≤ 4(Ct+1)·P²·Q.
    have hCf1 : (1 : ℝ) ≤ 4 * (Ct + 1) := by nlinarith [hCt]
    have hP2 : 2 ≤ externals.selected.tupleArity + externals.selected.Delta + 2 := by omega
    have hQ2 :
        2 ≤ Nat.clog 2 (externals.selected.source.encodingDegree + 2) + 2 := by omega
    have harg := section96_target_dimension_arg_le externals.selected.tupleArity
      externals.selected.source.encodingDegree externals.selected.Delta
      (family.toRightDegreeReductionProfile.T externals.selected.Delta) Ct hCt hT hDelta1
    -- Fold the log of the product-arg into the §9.3 double-log form.
    have habsorb := logNatSize_prod_absorb
      ((externals.selected.tupleArity +
          family.toRightDegreeReductionProfile.T externals.selected.Delta + 1) *
        (4 * Nat.clog 2
          ((externals.selected.tupleArity + 1) *
            externals.selected.source.encodingDegree + 1)))
      (externals.selected.tupleArity + externals.selected.Delta + 2)
      (Nat.clog 2 (externals.selected.source.encodingDegree + 2) + 2)
      (4 * (Ct + 1)) hCf1 hP2 hQ2 (by exact_mod_cast harg)
    rw [← externals.selected_tupleArity_eq, ← externals.selected_source_eq,
      ← externals.selected_Delta_eq]
    have hCpos : (0 : ℝ) < 12 * (Real.log (4 * (Ct + 1)) / Real.log 2 + 2) := by
      have hlogCf : (0 : ℝ) ≤ Real.log (4 * (Ct + 1)) := Real.log_nonneg hCf1
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have : (0 : ℝ) ≤ Real.log (4 * (Ct + 1)) / Real.log 2 :=
        div_nonneg hlogCf (le_of_lt hlog2)
      linarith
    refine ⟨12 * (Real.log (4 * (Ct + 1)) / Real.log 2 + 2), hCpos, ?_⟩
    -- inner.target.dim ≤ 12·logNatSize A ≤ 12·(C)·(logNatSize P + logNatSize Q).
    have hLnn : (0 : ℝ) ≤
        PCP.logNatSize
          ((externals.selected.tupleArity +
              family.toRightDegreeReductionProfile.T externals.selected.Delta + 1) *
            (4 * Nat.clog 2
              ((externals.selected.tupleArity + 1) *
                externals.selected.source.encodingDegree + 1))) :=
      le_of_lt (logNatSize_pos _)
    calc
      ((section96RunInnerProducer family externals.selected
          externals.ldDataInner).algorithm.target.dimension : ℝ)
          ≤ (12 : ℝ) *
            PCP.logNatSize
              ((externals.selected.tupleArity +
                  family.toRightDegreeReductionProfile.T externals.selected.Delta + 1) *
                (4 * Nat.clog 2
                  ((externals.selected.tupleArity + 1) *
                    externals.selected.source.encodingDegree + 1))) := hdimle
      _ ≤ (12 : ℝ) *
            ((Real.log (4 * (Ct + 1)) / Real.log 2 + 2) *
              (PCP.logNatSize
                  (externals.selected.tupleArity + externals.selected.Delta + 2) +
                PCP.logNatSize
                  (Nat.clog 2 (externals.selected.source.encodingDegree + 2) + 2))) := by
            exact mul_le_mul_of_nonneg_left habsorb (by norm_num)
      _ = 12 * (Real.log (4 * (Ct + 1)) / Real.log 2 + 2) *
            (PCP.logNatSize
                (externals.selected.tupleArity + externals.selected.Delta + 2) +
              PCP.logNatSize
                (Nat.clog 2 (externals.selected.source.encodingDegree + 2) + 2)) := by ring

/-- The product of the sizes of the selected §9.1 outer and §9.2 inner constructions is at most
`C · (N + |F|^m) · |F|^η · |K|^{2m} · Δ⁴`, the §9.3 Corollary 17 size bound. This is the
`size_bound` field of `lemma93SelectedProducerRealizationData_of_realized`. -/
theorem lemma93SelectedProducer_size_bound
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals family input) :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      (((section96RunOuterProducer family externals.selected
            externals.ldDataOuter).algorithm.params.size *
          (section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
              input.input.source.fieldCard ^ input.input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.fieldCard : ℝ) η *
          Real.rpow (input.input.subfieldCard : ℝ) (2 * (input.input.source.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ) := by
    -- Extract the size witnesses of the §9.1 outer and §9.2 inner constructions (over `sel.*`).
    obtain ⟨C₁, c₁, hC₁, hc₁, hOut⟩ :=
      (section96RunOuterProducer family externals.selected externals.ldDataOuter).size_bound
    obtain ⟨C₂, c₂, hC₂, hc₂, hIn⟩ :=
      (section96RunInnerProducer family externals.selected externals.ldDataInner).size_bound
    rw [← externals.selected_tupleCount_eq, ← externals.selected_source_eq,
      ← externals.selected_Delta_eq]
    -- Outer size bound: the base of the `2m` exponent in the §9.1 bound is the subfield size
    -- `|𝕂| = p^{g₁}` (the balanced MR21 regime; the paper has `|𝕂| ≤ 2^{O(loglog n)}`).
    -- Keep it as `|𝕂| = input.input.subfieldCard` (via the §9.6 selector coherence
    -- `selected_subfieldCard_eq`), so the composed-size lemma keeps the
    -- factor `|𝕂|^{2m}` instead of widening it to `|𝔽|^{2m}`.
    have hOut' :
        ((section96RunOuterProducer family externals.selected
            externals.ldDataOuter).algorithm.params.size : ℝ) ≤
          C₁ * ((externals.selected.tupleCount +
              externals.selected.source.fieldCard ^ externals.selected.source.dimension : ℕ) : ℝ) *
            Real.rpow (externals.selected.source.fieldCard : ℝ) c₁ *
            Real.rpow (input.input.subfieldCard : ℝ)
              (2 * (externals.selected.source.dimension : ℝ)) *
            (externals.selected.Delta : ℝ) ^ (2 : ℕ) := by
      exact section96_outerSizeBound_retarget_subfield
        externals.selected_subfieldCard_eq (by simpa using hOut)
    -- Inner size bound: one tuple (`tupleCount = 1`), source field `|F|`, dimension `4b`.
    have hIn' :
        ((section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.params.size : ℝ) ≤
          C₂ * (1 : ℝ) *
            Real.rpow (externals.selected.source.fieldCard : ℝ)
              (c₂ *
                ((4 * Nat.clog 2
                  ((externals.selected.tupleArity + 1) *
                    externals.selected.source.encodingDegree + 1) : ℕ) : ℝ)) *
            (externals.selected.Delta : ℝ) ^ (2 : ℕ) := by
      simpa using hIn
    exact section96_composed_size_bound_subfield _ _ _ _ _ _ _ C₁ c₁ hC₁ hc₁ hOut' C₂
      (c₂ *
        ((4 * Nat.clog 2
          ((externals.selected.tupleArity + 1) *
            externals.selected.source.encodingDegree + 1) : ℕ) : ℝ))
      hC₂
      (by positivity) hIn'
      (by have := externals.selected.source.one_lt_fieldCard; omega)
      (by have := input.input.one_lt_subfieldCard; omega)

/-- The product of the outer `degLeft` and the inner block size is at most
`C · (1 + k + clog₂(d+2) + Δ)^c · logNatSize |F|`, the §9.3 Corollary 17 block bound. This is the
`block_bound` field of `lemma93SelectedProducerRealizationData_of_realized`.
The outer `degLeft` is `T(Δ)²` and the inner block is `≤ C₂·rpow(1+k_in+enc_in+Δ)c₂·logNatSize|F|`
(`k_in = k+T(Δ)`, `enc_in = 4b`); the proof folds `T(Δ)²` into the power and bounds the base
`1+k+T(Δ)+4b+Δ` by the §9.3 base `1+k+clog₂(d+2)+Δ` using `T(Δ) ≤ poly(Δ)` and the `clog`
relations. -/
theorem lemma93SelectedProducer_block_bound
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals family input) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      (((section96RunOuterProducer family externals.selected
            externals.ldDataOuter).algorithm.params.degLeft *
          (section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            ((1 + input.input.tupleArity +
              Nat.clog 2 (input.input.source.encodingDegree + 2) +
              input.input.Delta : ℕ) : ℝ) c *
          PCP.logNatSize input.input.source.fieldCard := by
    -- `T(Δ) ≤ Ct·Δ` from the profile's Θ-linear bound (`Δ ≥ 1`).
    obtain ⟨ct, Ct, hct, hCt, hlin⟩ := family.toRightDegreeReductionProfile.T_theta_linear
    have hDelta1 : 1 ≤ externals.selected.Delta := externals.selected.Delta_pos
    have hT : (family.toRightDegreeReductionProfile.T externals.selected.Delta : ℝ) ≤
        Ct * (externals.selected.Delta : ℝ) := (hlin externals.selected.Delta hDelta1).2
    -- The block witness of the §9.2 inner construction (base `1 + (k+T) + 4·clog₂((k+1)d+1) + Δ`).
    obtain ⟨C₂, c₂, hC₂, hc₂, hblock⟩ :=
      (section96RunInnerProducer family externals.selected externals.ldDataInner).block_bound
    have hblock' :
        ((section96RunInnerProducer family externals.selected
            externals.ldDataInner).algorithm.params.block : ℝ) ≤
          C₂ *
            Real.rpow
              ((1 + (externals.selected.tupleArity +
                  family.toRightDegreeReductionProfile.T externals.selected.Delta) +
                4 * Nat.clog 2
                  ((externals.selected.tupleArity + 1) *
                    externals.selected.source.encodingDegree + 1) +
                externals.selected.Delta : ℕ) : ℝ) c₂ *
            PCP.logNatSize externals.selected.source.fieldCard := by
      simpa using hblock
    -- The left degree `T(Δ)²` of the §9.1 outer construction.
    have hdegLeft :
        (section96RunOuterProducer family externals.selected
            externals.ldDataOuter).algorithm.params.degLeft =
          family.toRightDegreeReductionProfile.T externals.selected.Delta ^ (2 : ℕ) :=
      (section96RunOuterProducer family externals.selected externals.ldDataOuter).degLeft_eq
    rw [← externals.selected_tupleArity_eq, ← externals.selected_source_eq,
      ← externals.selected_Delta_eq]
    have hmain := section96_composed_block_bound
      (section96RunOuterProducer family externals.selected externals.ldDataOuter).algorithm.params.degLeft
      (section96RunInnerProducer family externals.selected externals.ldDataInner).algorithm.params.block
      externals.selected.tupleArity externals.selected.source.encodingDegree
      externals.selected.Delta externals.selected.source.fieldCard
      (family.toRightDegreeReductionProfile.T externals.selected.Delta)
      hdegLeft Ct hCt hT hDelta1 C₂ c₂ hC₂ hc₂ hblock'
    exact hmain

/-- The composed §16 `δ_min` of the selected constructions satisfies the
`FinalRMRRDeltaBoundWitness` of §9.3, for any composition datum with `b₁ = 2`, `b₂ = 15`. This is
the `deltaMin_bound` field of `lemma93SelectedProducerRealizationData_of_realized`. The composed
`δ_min = lemma161DeltaMin 2 15 δ_out δ_in d' |F|` is a `max3`; each of its terms is bounded by
the `deltaMin_bound` terms of the constructions (`OuterRMRRDeltaBoundWitness`) plus the distance
term `√(d'/|F|)`, and rearranged into the five-term `max` of `FinalRMRRDeltaBoundWitness`. -/
noncomputable def lemma93SelectedProducer_deltaMin_bound
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals family input)
    (data : Section96CompositionData
      (section96RunOuterProducer family externals.selected externals.ldDataOuter).algorithm
      (section96RunInnerProducer family externals.selected externals.ldDataInner).algorithm)
    (hb₁ : data.b₁ = (2 : ℝ)) (hb₂ : data.b₂ = (15 : ℝ)) :
    FinalRMRRDeltaBoundWitness
      (lemma161DeltaMin data.b₁ data.b₂
        (section96RunOuterProducer family externals.selected
          externals.ldDataOuter).algorithm.quality.deltaMin
        (section96RunInnerProducer family externals.selected
          externals.ldDataInner).algorithm.quality.deltaMin
        (section96RunOuterProducer family externals.selected
          externals.ldDataOuter).algorithm.target.decodingDegree
        (section96RunOuterProducer family externals.selected
          externals.ldDataOuter).algorithm.target.fieldCard)
      input.input.source.decodingDegree input.input.tupleArity input.input.source.fieldCard
      input.input.subfieldCard input.input.source.dimension input.input.Delta := by
    set outerP := section96RunOuterProducer family externals.selected externals.ldDataOuter with hOP
    set innerP := section96RunInnerProducer family externals.selected externals.ldDataInner with hIP
    -- The §9.3 input's `subfieldCard` (= `|K|`) re-expressed via the selected source equality.
    have hsubK : input.input.subfieldCard ≤ externals.selected.source.fieldCard := by
      rw [externals.selected_source_eq]; exact input.input.subfieldCard_le_fieldCard
    have hkpos : 0 < externals.selected.tupleArity := externals.selected.one_le_tupleArity
    have hFgt1 : 1 < externals.selected.source.fieldCard :=
      externals.selected.source.one_lt_fieldCard
    have hd'pos : 0 < externals.selected.source.decodingDegree :=
      Nat.lt_of_lt_of_le externals.selected.source.encodingDegree_pos
        externals.selected.source.encodingDegree_le_decodingDegree
    have hmge1 : 1 ≤ externals.selected.source.dimension :=
      le_of_lt (Nat.lt_of_lt_of_le (by norm_num) (le_of_lt externals.selected.dimension_gt_four))
    have hdc_le :
        outerP.algorithm.target.decodingDegree ≤ externals.selected.source.decodingDegree := by
      rw [outerP.target_decodingDegree_eq, Section96SelectedParameters.toOuterRealization_source]
      exact Nat.div_le_self _ _
    -- The composed-δ_min absorption witness. It is bound to a `have` so that its exponent fields
    -- (from the §9.2 inner construction, reducing by `rfl` to `1/16` etc.) become the final
    -- witness's exponents directly, outside the `Eq.mpr` cast that the goal `rw` introduces in the
    -- `bound` field below.
    have w := section96_composed_deltaMin_witness
      outerP.algorithm.quality.deltaMin innerP.algorithm.quality.deltaMin
      externals.selected.source.decodingDegree outerP.algorithm.target.decodingDegree
      externals.selected.tupleArity externals.selected.source.fieldCard input.input.subfieldCard
      externals.selected.source.dimension externals.selected.Delta
      externals.selected.source.decodingDegree externals.selected.tupleArity
      (externals.selected.fieldPrime ^ externals.selected.subfieldDegree)
      externals.selected.source.dimension
      (section96OuterTargetProfile externals.selected.source externals.selected.tupleArity
        externals.selected.encodingDegree_gap externals.selected.powerReduction_gap).decodingDegree
      (externals.selected.tupleArity +
        family.toRightDegreeReductionProfile.T externals.selected.Delta)
      (4 * Nat.clog 2
        ((externals.selected.tupleArity + 1) * externals.selected.source.encodingDegree + 1))
      (by
        -- δ_min witness of the outer construction, in `sel.*` form via the projections.
        have h := outerP.deltaMin_bound
        simp only [Section96SelectedParameters.toOuterRealization_source,
          Section96SelectedParameters.toOuterRealization_subfieldCard,
          Section96SelectedParameters.toOuterRealization_tupleArity,
          Section96SelectedParameters.toOuterRealization_Delta] at h
        exact h)
      -- δ_min witness of the inner construction (over the dim-4b inner profile), `sel.*` form.
      (by
        subst innerP
        exact section96_innerDeltaBound_selected family externals.selected externals.ldDataInner)
      outerP.algorithm.quality.deltaMin_pos.le innerP.algorithm.quality.deltaMin_pos.le
      hdc_le hd'pos hkpos hFgt1
      (le_of_lt input.input.one_lt_subfieldCard) hsubK
      hmge1 externals.selected.Delta_pos
    -- The exponent fields come from `w` and reduce; only the `bound` field passes through the goal
    -- `rw` that retargets the `input.input.*`/`b₁`/`b₂` parameters to the `sel.*` form.
    refine
      { constant := w.constant
        fieldExponent := w.fieldExponent
        deltaExponent := w.deltaExponent
        subfieldExponent := w.subfieldExponent
        degreeExponent := w.degreeExponent
        finalDeltaExponent := w.finalDeltaExponent
        dimensionExponentK := w.dimensionExponentK
        dimensionExponentF := w.dimensionExponentF
        constant_pos := w.constant_pos
        fieldExponent_pos := w.fieldExponent_pos
        deltaExponent_pos := w.deltaExponent_pos
        subfieldExponent_pos := w.subfieldExponent_pos
        degreeExponent_pos := w.degreeExponent_pos
        finalDeltaExponent_pos := w.finalDeltaExponent_pos
        dimensionExponentK_nonneg := w.dimensionExponentK_nonneg
        dimensionExponentF_nonneg := w.dimensionExponentF_nonneg
        bound := ?_ }
    rw [hb₁, hb₂,
      outerP.target_fieldCard_eq,
      ← externals.selected_source_eq, ← externals.selected_tupleArity_eq,
      ← externals.selected_Delta_eq]
    exact w.bound

/--
The §9.6-selected realization datum for a realized Lemma 9.3 input.

It chooses the Corollary 17 / §9.6 selection for the input (from `externals`), runs the §9.1 and
§9.2 constructions at the selected parameters with the MR21 list-decoding data, builds the §16
geometry over the resulting graphs, and proves the final numeric absorptions. The inner §9.2
construction is the one whose source is the §9.1 outer target, with arity `k + T(Delta)` and
tuple count `1`; see the projection lemmas of `Lemma93SelectedProducerRealizationData`.
-/
noncomputable def lemma93SelectedProducerRealizationData_of_realized
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile
      lemma93PolyQ)
    (externals : Lemma93Section96Externals family input) :
    Lemma93SelectedProducerRealizationData family input := by
  -- The two inputs come from `externals`: the §9.6 Corollary 17 selection `externals.selected`
  -- over the realized §9.3 source (whose `δ_min < 1` fields are the field-size conditions), and
  -- the MR21 Theorem 18 list-decoding data `externals.ldDataOuter` / `ldDataInner`. With them we
  -- run the §9.1/§9.2 constructions at `selected`, build the §16 composition from
  -- `section96GeometryExtractionData_of`, and assemble the §9.3 realization inputs.
  classical
  refine
    { selected := externals.selected
      realizationInputs :=
        section96Lemma93RealizationInputs_of family externals.selected input.input
          (section96RunOuterProducer family externals.selected externals.ldDataOuter)
          (section96RunInnerProducer family externals.selected externals.ldDataInner)
          (section96CompositionData_fromProducer family externals.selected externals.ldDataOuter
            externals.ldDataInner
            (section96GeometryData_of family externals.selected externals.ldDataOuter
              externals.ldDataInner
              (section96GeometryExtractionData_of family externals.selected externals.ldDataOuter
                externals.ldDataInner))
            ?inner_source_eq ?inner_tupleArity_eq ?inner_tupleCount_eq ?composed_deltaMin_lt_one)
          ?algorithm_sourceDomain_eq ?sourceProfile_eq ?target_fieldCard_eq
          ?target_dimension_eq_encodingDegree ?target_dimension_bound ?tupleArity_eq
          ?tupleCount_eq ?outer_degLeft_eq ?outer_degRight_eq ?inner_degLeft_eq ?inner_degRight_eq
          ?size_bound ?block_bound ?deltaMin_bound ?listMax_polynomial }
  -- The cases below supply the realization witnesses from the selected constructions. The inner
  -- construction has the one-tuple shape (arity `k + T(Δ)`); the numeric bounds come from the
  -- bounds of the constructions and the field-size conditions of the selection. Source-domain
  -- coherence follows from `.some.sourceDomain_eq` and `externals.selected_sourceDomain_eq`.
  case inner_source_eq =>
    -- The §9.1 output records `target_dimension_eq_powerReduction`, so
    -- `inner.source = outer.target` holds.
    exact section96RunInnerProducer_source_eq_outer_target family externals.selected
      externals.ldDataOuter externals.ldDataInner
  -- The §16 inner construction has one tuple.
  -- `toInnerRealization` runs the §9.2 inner construction at arity `k + T(Δ)` (depth_out = 1)
  -- and count `1`, so these reduce through the `tupleArity_eq`/`tupleCount_eq` fields and the
  -- `toInnerRealization_*`/`toOuterRealization_*` projection lemmas.
  case inner_tupleArity_eq =>
    rw [(section96RunInnerProducer family externals.selected externals.ldDataInner).tupleArity_eq,
      (section96RunOuterProducer family externals.selected externals.ldDataOuter).tupleArity_eq,
      (section96RunOuterProducer family externals.selected externals.ldDataOuter).degRight_eq,
      (section96RunOuterProducer family externals.selected externals.ldDataOuter).depth_eq,
      Section96SelectedParameters.toInnerRealization_tupleArity,
      Section96SelectedParameters.toOuterRealization_tupleArity,
      Section96SelectedParameters.toOuterRealization_Delta, Nat.mul_one]
  case inner_tupleCount_eq =>
    rw [(section96RunInnerProducer family externals.selected externals.ldDataInner).tupleCount_eq,
      Section96SelectedParameters.toInnerRealization_tupleCount]
  -- The composed `δ_min < 1` of §16 / Lemma 16.1, from three threshold facts via
  --   `lemma161DeltaMin_lt_one_of`: the inner threshold `δ_min,in < 1` (structural
  --   `LDRCQuality.deltaMin_lt_one`); the outer absorption `8·δ_min,out < 1` and the inner-code
  --   distance `4·√(d'/|F|) < 1` (the §9.6 Corollary 17 field-size conditions
  --   `externals.composed_outerDeltaMin_budget` / `composed_distance_budget`).
  case composed_deltaMin_lt_one =>
    apply lemma161DeltaMin_lt_one_of
    · norm_num
    · exact (section96RunInnerProducer family externals.selected externals.ldDataInner).algorithm.quality.deltaMin_lt_one
    · exact le_of_lt
        (section96RunOuterProducer family externals.selected externals.ldDataOuter).algorithm.quality.deltaMin_pos
    · -- `2·2²·δ_min,out = 8·δ_min,out < 1`
      have h := externals.composed_outerDeltaMin_budget
      have he : (2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) = 8 := by norm_num
      rw [he]
      linarith
    · -- `0 ≤ 2·2·√(d'/|F|)`
      positivity
    · -- `2·2·√(d'/|F|) < 1`
      exact externals.composed_distance_budget
  -- The §16-composed source domain is the source domain of the realized §9.3 input.
  --   `Lemma161CompositionOutput.sourceDomain_eq` (a field holding by `rfl`)
  --   gives `(…).some.algorithm.sourceDomain = composition.outer.sourceDomain`;
  --   the `outer` of the §16 input is the §9.1 algorithm
  --   (`section96CompositionInput_of_outer`), and `externals.selected_sourceDomain_eq` equates
  --   the source domain of the outer construction with the realized §9.3
  --   `input.input.sourceDomain`.
  case algorithm_sourceDomain_eq =>
    refine (lemma161_rmRightReader_composition _).some.sourceDomain_eq.trans ?_
    rw [section96CompositionInput_of_outer]
    exact externals.selected_sourceDomain_eq
  case sourceProfile_eq =>
    exact (section96RunOuterProducer family externals.selected externals.ldDataOuter).source_eq.trans
      externals.selected_source_eq
  case target_fieldCard_eq =>
    rw [(section96RunInnerProducer family externals.selected externals.ldDataInner).target_fieldCard_eq]
    -- The inner target field size is that of the selected source, which is
    -- `input.input.source.fieldCard`.
    show externals.selected.source.fieldCard = input.input.source.fieldCard
    rw [externals.selected_source_eq]
  case target_dimension_eq_encodingDegree =>
    exact (section96RunInnerProducer family externals.selected
      externals.ldDataInner).target_dimension_eq_encodingDegree
  -- Composed target-dimension absorption from the inner construction's bound. Its
  --   `target_dimension_le` gives `inner.target.dim ≤ 12·logNatSize((k_in+1)·enc_in)` with
  --   `k_in = k + T(Δ)`, `enc_in = 4b = 4·clog₂((k+1)d+1)`; the §9.3 goal needs
  --   `≤ C·(logNatSize(k+Δ+2) + logNatSize(clog₂(d+2)+2))`. The lemma uses the split of the log of
  --   a product into a sum of logs and the bounds `T(Δ) ≤ poly(Δ)` and
  --   `clog((k+1)d) ≤ poly(k, clog d)`.
  case target_dimension_bound =>
    exact lemma93SelectedProducer_target_dimension_bound family input externals
  case tupleArity_eq =>
    exact (section96RunOuterProducer family externals.selected externals.ldDataOuter).tupleArity_eq.trans
      externals.selected_tupleArity_eq
  case tupleCount_eq =>
    exact (section96RunOuterProducer family externals.selected externals.ldDataOuter).tupleCount_eq.trans
      externals.selected_tupleCount_eq
  case outer_degLeft_eq =>
    rw [(section96RunOuterProducer family externals.selected externals.ldDataOuter).degLeft_eq]
    show family.toRightDegreeReductionProfile.T externals.selected.Delta ^ (2 : ℕ) =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ)
    rw [externals.selected_Delta_eq]
  case outer_degRight_eq =>
    rw [(section96RunOuterProducer family externals.selected externals.ldDataOuter).degRight_eq]
    show family.toRightDegreeReductionProfile.T externals.selected.Delta =
      family.toRightDegreeReductionProfile.T input.input.Delta
    rw [externals.selected_Delta_eq]
  case inner_degLeft_eq =>
    rw [(section96RunInnerProducer family externals.selected externals.ldDataInner).degLeft_eq]
    show family.toRightDegreeReductionProfile.T externals.selected.Delta ^ (2 : ℕ) =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ)
    rw [externals.selected_Delta_eq]
  case inner_degRight_eq =>
    rw [(section96RunInnerProducer family externals.selected externals.ldDataInner).degRight_eq]
    show family.toRightDegreeReductionProfile.T externals.selected.Delta =
      family.toRightDegreeReductionProfile.T input.input.Delta
    rw [externals.selected_Delta_eq]
  -- Corollary 17 absorptions of the constructions' `*_bound`s into the §9.3 witnesses. The size
  -- bound multiplies the §9.1 outer size bound, which keeps the subfield factor `|𝕂|^{2m}`, by the
  -- §9.2 inner size bound; the product fits the single `(N + |F|^m)` factor of §9.3 because the
  -- inner construction has one tuple (`inner.tupleCount = 1`).
  case size_bound =>
    exact lemma93SelectedProducer_size_bound family input externals
  case block_bound =>
    exact lemma93SelectedProducer_block_bound family input externals
  case deltaMin_bound =>
    exact lemma93SelectedProducer_deltaMin_bound family input externals _ rfl rfl
  -- The composed list bound is polynomial. `data.b₁ = 2`, `data.b₂ = 15`
  --   (from `section96CompositionData_fromProducer`), and the §9.1 outer construction has
  --   `l_max,out(δ) = 2/δ^15` (`listMax_eq`), so `lemma161ListMax_polynomial_of` gives the witness.
  case listMax_polynomial =>
    exact lemma161ListMax_polynomial_of
      (section96RunOuterProducer family externals.selected externals.ldDataOuter).algorithm.quality.listMax.bound
      (section96RunOuterProducer family externals.selected externals.ldDataOuter).listMax_eq

/--
Side conditions for instantiating the §9.1 outer RM-RR and §9.2 inner RM-RPR constructions
directly from a Lemma 9.3 input.

In this direct form the inner §9.2 construction starts from the original source; Lemma 9.3
itself uses `Lemma93SelectedProducerRealizationData`, where the inner construction starts from
the §9.1 outer target. The Lemma 9.3 input carries the RM source domain, the tuple/count/`Delta`
parameters, and the displayed degree lower bound `d' ≥ d · q(k, log d, Delta)`. The §9.1 and §9.2
constructions need the more local side conditions below: the `c₀ = 12` decoding lower bound, the
two power-reduction gaps, and the original/reduced `δ_min < 1` thresholds. Recording them as a
named datum keeps these analytic conditions out of the geometry.
-/
structure Lemma93ProducerSideConditions
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma93FinalRMRRConstructionInput profile q) where
  decoding_condition :
    (input.source.decodingDegree : ℝ) ≥
      (12 : ℝ) *
        (((input.tupleArity + 1) * input.source.encodingDegree : ℕ) : ℝ) *
          PCP.logNatSize ((input.tupleArity + 1) * input.source.encodingDegree)
  encodingDegree_gap :
    (input.tupleArity + 1) * input.source.encodingDegree ≤ input.source.decodingDegree
  powerReduction_gap :
    powerReductionTargetDimension
        { fieldCard := input.source.fieldCard, dimension := 4
          encodingDegree := (input.tupleArity + 1) * input.source.encodingDegree
          decodingDegree := input.source.decodingDegree
          one_lt_fieldCard := input.source.one_lt_fieldCard
          encodingDegree_pos :=
            Nat.mul_pos (Nat.succ_pos _) input.source.encodingDegree_pos
          encodingDegree_le_decodingDegree := encodingDegree_gap
          decodingDegree_lt_fieldCard := input.source.decodingDegree_lt_fieldCard } *
      ((input.tupleArity + 1) * input.source.encodingDegree) ≤
        input.source.decodingDegree
  c0_dimension_bound :
    ((4 * Nat.clog 2
        ((input.tupleArity + 1) * input.source.encodingDegree + 1) : ℕ) : ℝ) ≤
      (12 : ℝ) *
        PCP.logNatSize ((input.tupleArity + 1) * input.source.encodingDegree)
  outer_deltaMin_lt_one :
    rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity < 1
  outer_reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile input.Delta
      (rmLeftReaderDeltaMin input.source input.subfieldCard input.tupleArity) < 1
  inner_deltaMin_lt_one :
    rmLeftPointReaderDeltaMin input.source input.tupleArity < 1
  inner_reduced_deltaMin_lt_one :
    rightDegreeReductionDeltaMin profile input.Delta
      (rmLeftPointReaderDeltaMin input.source input.tupleArity) < 1

/-- Lemma 9.3's `k + T(Delta) ≤ |F| / 2` budget implies the bound `k ≤ |F| / 2` needed by the
§9.1/§9.2 constructions. -/
theorem lemma93_tupleArity_le_half_fieldCard
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma93FinalRMRRConstructionInput profile q) :
    input.tupleArity ≤ input.source.fieldCard / 2 := by
  have h := input.tupleArity_add_T_le_half_fieldCard
  omega

/-- The input of the §9.1 outer RM-RR construction induced by a realized Lemma 9.3 input. -/
@[reducible] def lemma93OuterInput
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma93FinalRMRRConstructionInput profile q)
    (side : Lemma93ProducerSideConditions input) :
    Lemma91OuterRMRRConstructionInput 12 profile :=
  { sourceDomain := input.sourceDomain
    source := input.source
    subfieldCard := input.subfieldCard
    tupleArity := input.tupleArity
    tupleCount := input.tupleCount
    Delta := input.Delta
    one_lt_subfieldCard := input.one_lt_subfieldCard
    subfieldCard_le_fieldCard := input.subfieldCard_le_fieldCard
    dimension_gt_four := input.dimension_gt_four
    one_le_tupleArity := input.one_le_tupleArity
    Delta_pos := input.Delta_pos
    tupleArity_le_half_fieldCard := lemma93_tupleArity_le_half_fieldCard input
    decoding_condition := side.decoding_condition
    encodingDegree_gap := side.encodingDegree_gap
    powerReduction_gap := side.powerReduction_gap
    c0_dimension_bound := side.c0_dimension_bound
    deltaMin_lt_one := side.outer_deltaMin_lt_one
    reduced_deltaMin_lt_one := side.outer_reduced_deltaMin_lt_one }

/-- The finite-field realization of `lemma93OuterInput`, inherited from the final
Lemma 9.3 source-domain realization. -/
@[reducible] def lemma93OuterRealization
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma93FinalRMRRConstructionInputRealized profile q)
    (side : Lemma93ProducerSideConditions input.input) :
    Lemma91OuterRMRRDomainRealization (lemma93OuterInput input.input side) :=
  { K := input.realization.K
    F := input.realization.F
    fieldK := input.realization.fieldK
    fieldF := input.realization.fieldF
    algebraKF := input.realization.algebraKF
    fintypeK := input.realization.fintypeK
    fintypeF := input.realization.fintypeF
    decEqF := input.realization.decEqF
    subfieldCard_eq := input.realization.subfieldCard_eq
    fieldCard_eq := input.realization.fieldCard_eq
    sourceDomain_eq := input.realization.sourceDomain_eq }

/-- The input of the §9.2 inner RM-RPR construction induced by a realized Lemma 9.3 input. -/
@[reducible] def lemma93InnerInput
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma93FinalRMRRConstructionInput profile q)
    (side : Lemma93ProducerSideConditions input) :
    Lemma92InnerRMRPRConstructionInput 12 profile :=
  { sourceDomain := input.sourceDomain
    source := input.source
    tupleArity := input.tupleArity
    tupleCount := input.tupleCount
    Delta := input.Delta
    dimension_gt_four := input.dimension_gt_four
    one_le_tupleArity := input.one_le_tupleArity
    Delta_pos := input.Delta_pos
    tupleArity_le_half_fieldCard := lemma93_tupleArity_le_half_fieldCard input
    decoding_condition := side.decoding_condition
    encodingDegree_gap := side.encodingDegree_gap
    powerReduction_gap := side.powerReduction_gap
    c0_dimension_bound := side.c0_dimension_bound
    deltaMin_lt_one := side.inner_deltaMin_lt_one
    reduced_deltaMin_lt_one := side.inner_reduced_deltaMin_lt_one }

/-- The finite-field realization of `lemma93InnerInput`, inherited from the final
Lemma 9.3 source-domain realization. -/
@[reducible] def lemma93InnerRealization
    {profile : RightDegreeReductionProfile} {q : ℕ → ℕ → ℕ → ℕ}
    (input : Lemma93FinalRMRRConstructionInputRealized profile q)
    (side : Lemma93ProducerSideConditions input.input) :
    Lemma92InnerRMRPRDomainRealization (lemma93InnerInput input.input side) :=
  { F := input.realization.F
    fieldF := input.realization.fieldF
    fintypeF := input.realization.fintypeF
    decEqF := input.realization.decEqF
    fieldCard_eq := input.realization.fieldCard_eq
    sourceDomain_eq := input.realization.sourceDomain_eq }

/-- Run the §9.1 outer construction on the input induced by Lemma 9.3. -/
noncomputable def lemma93RunOuterProducer
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input (lemma93OuterInput input.input side))
      (lemma91ToLemma82Realization (lemma93OuterRealization input side))) :
    Lemma91OuterRMRRConstructionOutput 12 family.toRightDegreeReductionProfile
      (lemma93OuterInput input.input side) :=
  lemma91_outerRMRR_construction_for family (lemma93OuterInput input.input side)
    (lemma93OuterRealization input side) ldData

/-- Run the §9.2 inner construction on the input induced by Lemma 9.3. -/
noncomputable def lemma93RunInnerProducer
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input (lemma93InnerInput input.input side))
      (lemma92ToLemma81Realization (lemma93InnerRealization input side))) :
    Lemma92InnerRMRPRConstructionOutput 12 family.toRightDegreeReductionProfile
      (lemma93InnerInput input.input side) :=
  lemma92_innerRMRPR_construction_for family (lemma93InnerInput input.input side)
    (lemma93InnerRealization input side) ldData

/-- The Lemma 8.2 list-decoding datum of the direct §9.1 outer construction, built from the exact
§10/MR21 regime record. -/
def lemma93OuterLdData_of_exactMR21
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (mr21 : Lemma82RMLRExactMR21Data
      (lemma91ToLemma82Input (lemma93OuterInput input.input side))
      (lemma91ToLemma82Realization (lemma93OuterRealization input side))) :
    Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input (lemma93OuterInput input.input side))
      (lemma91ToLemma82Realization (lemma93OuterRealization input side)) :=
  lemma82RMLRListDecodingData_of_exactMR21
    (lemma91ToLemma82Input (lemma93OuterInput input.input side))
    (lemma91ToLemma82Realization (lemma93OuterRealization input side)) mr21

/-- The Lemma 8.1 list-decoding datum of the direct §9.2 inner construction, built from the exact
§10/MR21 regime record. -/
def lemma93InnerLdData_of_exactMR21
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (mr21 : Lemma81RMLPRExactMR21Data
      (lemma92ToLemma81Input (lemma93InnerInput input.input side))
      (lemma92ToLemma81Realization (lemma93InnerRealization input side))) :
    Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input (lemma93InnerInput input.input side))
      (lemma92ToLemma81Realization (lemma93InnerRealization input side)) :=
  lemma81RMLPRListDecodingData_of_exactMR21
    (lemma92ToLemma81Input (lemma93InnerInput input.input side))
    (lemma92ToLemma81Realization (lemma93InnerRealization input side)) mr21

/-- The §9.1 outer tree geometry bundle of the direct Lemma 9.3 run of the outer construction. -/
noncomputable def lemma93OuterData_of
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input (lemma93OuterInput input.input side))
      (lemma91ToLemma82Realization (lemma93OuterRealization input side))) :
    RMRROuterUniformData (lemma93RunOuterProducer family input side ldData).algorithm :=
  lemma91OuterBundle_for family (lemma93OuterInput input.input side)
    (lemma93OuterRealization input side) ldData

/-- The §9.2 inner tree geometry bundle of the direct Lemma 9.3 run of the inner construction. -/
noncomputable def lemma93InnerData_of
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input (lemma93InnerInput input.input side))
      (lemma92ToLemma81Realization (lemma93InnerRealization input side))) :
    RMRPRInnerUniformData (lemma93RunInnerProducer family input side ldData).algorithm :=
  lemma92InnerBundle_for family (lemma93InnerInput input.input side)
    (lemma93InnerRealization input side) ldData

/-- The direct §9.1 outer construction preserves the source field cardinality. -/
theorem lemma93RunOuterProducer_same_field
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input (lemma93OuterInput input.input side))
      (lemma91ToLemma82Realization (lemma93OuterRealization input side))) :
    (lemma93RunOuterProducer family input side ldData).algorithm.source.fieldCard =
      (lemma93RunOuterProducer family input side ldData).algorithm.target.fieldCard := by
  rw [(lemma93RunOuterProducer family input side ldData).source_eq,
    (lemma93RunOuterProducer family input side ldData).target_fieldCard_eq]

/-- The target field of the direct §9.2 inner construction is the target field of the outer one. -/
theorem lemma93RunInnerProducer_target_same_field
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input (lemma93OuterInput input.input side))
      (lemma91ToLemma82Realization (lemma93OuterRealization input side)))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input (lemma93InnerInput input.input side))
      (lemma92ToLemma81Realization (lemma93InnerRealization input side))) :
    (lemma93RunInnerProducer family input side ldDataInner).algorithm.target.fieldCard =
      (lemma93RunOuterProducer family input side ldDataOuter).algorithm.target.fieldCard := by
  rw [(lemma93RunInnerProducer family input side ldDataInner).target_fieldCard_eq,
    (lemma93RunOuterProducer family input side ldDataOuter).target_fieldCard_eq]

/-- The depth of the direct §9.1 outer output is at most its target decoding degree. -/
theorem lemma93RunOuterProducer_depth_le_decoding
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input (lemma93OuterInput input.input side))
      (lemma91ToLemma82Realization (lemma93OuterRealization input side))) :
    (lemma93RunOuterProducer family input side ldData).algorithm.params.depth ≤
      (lemma93RunOuterProducer family input side ldData).algorithm.target.decodingDegree := by
  rw [(lemma93RunOuterProducer family input side ldData).depth_eq]
  exact (Nat.succ_le_of_lt
    (lemma93RunOuterProducer family input side ldData).algorithm.target.encodingDegree_pos).trans
      (lemma93RunOuterProducer family input side ldData).algorithm.target.encodingDegree_le_decodingDegree

/-- The direct §9.1 outer construction does not increase the decoding degree. -/
theorem lemma93RunOuterProducer_target_decodingDegree_le_input
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldData : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input (lemma93OuterInput input.input side))
      (lemma91ToLemma82Realization (lemma93OuterRealization input side))) :
    (lemma93RunOuterProducer family input side ldData).algorithm.target.decodingDegree ≤
      input.input.source.decodingDegree := by
  rw [(lemma93RunOuterProducer family input side ldData).target_decodingDegree_eq]
  exact Nat.div_le_self _ _

/--
The target decoding degree of the direct §9.2 inner construction is at most the original decoding
degree, once its source is identified with the target of the outer construction.
-/
theorem lemma93RunInnerProducer_target_decodingDegree_le_input
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input (lemma93OuterInput input.input side))
      (lemma91ToLemma82Realization (lemma93OuterRealization input side)))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input (lemma93InnerInput input.input side))
      (lemma92ToLemma81Realization (lemma93InnerRealization input side)))
    (inner_source_eq :
      (lemma93RunInnerProducer family input side ldDataInner).algorithm.source =
        (lemma93RunOuterProducer family input side ldDataOuter).algorithm.target) :
    (lemma93RunInnerProducer family input side ldDataInner).algorithm.target.decodingDegree ≤
      input.input.source.decodingDegree := by
  have houter :=
    lemma93RunOuterProducer_target_decodingDegree_le_input family input side ldDataOuter
  calc
    (lemma93RunInnerProducer family input side ldDataInner).algorithm.target.decodingDegree
        ≤ (lemma93InnerInput input.input side).source.decodingDegree := by
          rw [(lemma93RunInnerProducer family input side ldDataInner).target_decodingDegree_eq]
          exact Nat.div_le_self _ _
    _ = (lemma93RunInnerProducer family input side ldDataInner).algorithm.source.decodingDegree := by
          rw [← (lemma93RunInnerProducer family input side ldDataInner).source_eq]
    _ = (lemma93RunOuterProducer family input side ldDataOuter).algorithm.target.decodingDegree := by
          rw [inner_source_eq]
    _ ≤ input.input.source.decodingDegree := houter

/-- The direct §9.2 inner construction has the Lemma 9.2 bound `l_max(δ) = 2 / δ^15`. -/
theorem lemma93RunInnerProducer_listMax_eq_rpow
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input (lemma93InnerInput input.input side))
      (lemma92ToLemma81Realization (lemma93InnerRealization input side)))
    (δ : ℝ) :
    (lemma93RunInnerProducer family input side ldData).algorithm.quality.listMax.bound δ =
      2 / Real.rpow δ (15 : ℝ) := by
  rw [(lemma93RunInnerProducer family input side ldData).listMax_eq δ]
  change 2 / δ ^ (15 : ℕ) = 2 / δ ^ (15 : ℝ)
  exact congrArg (fun x : ℝ => 2 / x) (Real.rpow_natCast δ 15).symm

/-- The §16 list-bound side condition for the direct §9.2 inner construction. -/
theorem lemma93RunInnerProducer_listMax_bound
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldData : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input (lemma93InnerInput input.input side))
      (lemma92ToLemma81Realization (lemma93InnerRealization input side))) :
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      (lemma93RunInnerProducer family input side ldData).algorithm.quality.listMax.bound δ ≤
        (2 : ℝ) / Real.rpow δ (15 : ℝ) := by
  intro δ _ _
  rw [lemma93RunInnerProducer_listMax_eq_rpow family input side ldData δ]

/--
Assemble `Section96CompositionData` over the direct Lemma 9.3 construction runs, with the outer
and inner tree-reader bundles taken from the constructions themselves.

The only geometry argument is the §16 composition-geometry extraction `Lemma93GeometryData` over
the construction outputs; the outer/inner Def-7.5 tree bundles are not inputs.
-/
noncomputable def lemma93CompositionData_fromProducer
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q)
    (side : Lemma93ProducerSideConditions input.input)
    (ldDataOuter : Lemma82RMLRListDecodingData
      (lemma91ToLemma82Input (lemma93OuterInput input.input side))
      (lemma91ToLemma82Realization (lemma93OuterRealization input side)))
    (ldDataInner : Lemma81RMLPRListDecodingData
      (lemma92ToLemma81Input (lemma93InnerInput input.input side))
      (lemma92ToLemma81Realization (lemma93InnerRealization input side)))
    (geometryData :
      Lemma93GeometryData (lemma93RunOuterProducer family input side ldDataOuter).algorithm
        (lemma91OuterTreeReader (lemma93RunOuterProducer family input side ldDataOuter).algorithm
          (lemma93RunOuterProducer family input side ldDataOuter).depth_eq
          (lemma93OuterData_of family input side ldDataOuter))
        (lemma93RunInnerProducer family input side ldDataInner).algorithm)
    (inner_source_eq :
      (lemma93RunInnerProducer family input side ldDataInner).algorithm.source =
        (lemma93RunOuterProducer family input side ldDataOuter).algorithm.target)
    (inner_tupleArity_eq :
      (lemma93RunInnerProducer family input side ldDataInner).algorithm.tupleArity =
        (lemma93RunOuterProducer family input side ldDataOuter).algorithm.tupleArity +
          (lemma93RunOuterProducer family input side ldDataOuter).algorithm.params.degRight *
            (lemma93RunOuterProducer family input side ldDataOuter).algorithm.params.depth)
    (inner_tupleCount_eq :
      (lemma93RunInnerProducer family input side ldDataInner).algorithm.tupleCount = 1)
    (composed_deltaMin_lt_one :
      lemma161DeltaMin (2 : ℝ) (15 : ℝ)
        (lemma93RunOuterProducer family input side ldDataOuter).algorithm.quality.deltaMin
        (lemma93RunInnerProducer family input side ldDataInner).algorithm.quality.deltaMin
        (lemma93RunOuterProducer family input side ldDataOuter).algorithm.target.decodingDegree
        (lemma93RunOuterProducer family input side ldDataOuter).algorithm.target.fieldCard < 1) :
    Section96CompositionData
      (lemma93RunOuterProducer family input side ldDataOuter).algorithm
      (lemma93RunInnerProducer family input side ldDataInner).algorithm where
  outer_depth_eq_one := (lemma93RunOuterProducer family input side ldDataOuter).depth_eq
  outerData := lemma93OuterData_of family input side ldDataOuter
  innerData := lemma93InnerData_of family input side ldDataInner
  geometryData := geometryData
  inner_source_eq := inner_source_eq
  outer_same_field := lemma93RunOuterProducer_same_field family input side ldDataOuter
  inner_target_same_field :=
    lemma93RunInnerProducer_target_same_field family input side ldDataOuter ldDataInner
  inner_tupleArity_eq := inner_tupleArity_eq
  inner_tupleCount_eq := inner_tupleCount_eq
  outer_depth_le_decoding := lemma93RunOuterProducer_depth_le_decoding family input side ldDataOuter
  b₁ := 2
  b₂ := 15
  b₁_ge_one := by norm_num
  b₂_ge_one := by norm_num
  inner_list_bound := lemma93RunInnerProducer_listMax_bound family input side ldDataInner
  composed_deltaMin_lt_one := composed_deltaMin_lt_one

section

attribute [local irreducible] section96CompositionInput_of
  lemma93RunOuterProducer lemma93RunInnerProducer

set_option genSizeOf false in
set_option genInjectivity false in
/--
The direct realization datum for Lemma 9.3, used by `lemma93CompositionRealization_ofProducerData`.

It consists of the side conditions of the constructions, the MR21 list-decoding data for the two
base constructions, the §16 composition data over the construction outputs, and the numerical
and source matching facts that turn the §16 composition into the final Lemma 9.3 realization.
It carries construction and geometry data, and no soundness statement.
-/
structure Lemma93ProducerRealizationData
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q) where
  side : Lemma93ProducerSideConditions input.input
  outerLdData : Lemma82RMLRListDecodingData
    (lemma91ToLemma82Input (lemma93OuterInput input.input side))
    (lemma91ToLemma82Realization (lemma93OuterRealization input side))
  innerLdData : Lemma81RMLPRListDecodingData
    (lemma92ToLemma81Input (lemma93InnerInput input.input side))
    (lemma92ToLemma81Realization (lemma93InnerRealization input side))
  compositionData :
    Section96CompositionData
      (lemma93RunOuterProducer family input side outerLdData).algorithm
      (lemma93RunInnerProducer family input side innerLdData).algorithm
  algorithm_sourceDomain_eq :
    (lemma161_rmRightReader_composition
      (section96CompositionInput_of compositionData)).some.algorithm.sourceDomain =
        input.input.sourceDomain
  sourceProfile_eq : (section96CompositionInput_of compositionData).outer.source = input.input.source
  target_fieldCard_eq :
    (section96CompositionInput_of compositionData).inner.target.fieldCard =
      input.input.source.fieldCard
  target_dimension_eq_encodingDegree :
    (section96CompositionInput_of compositionData).inner.target.dimension =
      (section96CompositionInput_of compositionData).inner.target.encodingDegree
  target_dimension_ge_four :
    4 ≤ (section96CompositionInput_of compositionData).inner.target.dimension
  target_dimension_bound :
    ∃ C : ℝ, 0 < C ∧
      ((section96CompositionInput_of compositionData).inner.target.dimension : ℝ) ≤
        C *
          (PCP.logNatSize (input.input.tupleArity + input.input.Delta + 2) +
            PCP.logNatSize
              (Nat.clog 2 (input.input.source.encodingDegree + 2) + 2))
  tupleArity_eq :
    (section96CompositionInput_of compositionData).outer.tupleArity = input.input.tupleArity
  tupleCount_eq :
    (section96CompositionInput_of compositionData).outer.tupleCount = input.input.tupleCount
  outer_depth_eq : (section96CompositionInput_of compositionData).outer.params.depth = 1
  outer_degLeft_eq :
    (section96CompositionInput_of compositionData).outer.params.degLeft =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ)
  outer_degRight_eq :
    (section96CompositionInput_of compositionData).outer.params.degRight =
      family.toRightDegreeReductionProfile.T input.input.Delta
  inner_degLeft_eq :
    (section96CompositionInput_of compositionData).inner.params.degLeft =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ)
  inner_degRight_eq :
    (section96CompositionInput_of compositionData).inner.params.degRight =
      family.toRightDegreeReductionProfile.T input.input.Delta
  size_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      (((section96CompositionInput_of compositionData).outer.params.size *
          (section96CompositionInput_of compositionData).inner.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
              input.input.source.fieldCard ^ input.input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.fieldCard : ℝ) η *
          Real.rpow (input.input.subfieldCard : ℝ) (2 * (input.input.source.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ)
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      (((section96CompositionInput_of compositionData).outer.params.degLeft *
          (section96CompositionInput_of compositionData).inner.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            ((1 + input.input.tupleArity +
              Nat.clog 2 (input.input.source.encodingDegree + 2) +
              input.input.Delta : ℕ) : ℝ) c *
          PCP.logNatSize input.input.source.fieldCard
  deltaMin_bound :
    FinalRMRRDeltaBoundWitness
      (lemma161DeltaMin (section96CompositionInput_of compositionData).b₁
        (section96CompositionInput_of compositionData).b₂
        (section96CompositionInput_of compositionData).outer.quality.deltaMin
        (section96CompositionInput_of compositionData).inner.quality.deltaMin
        (section96CompositionInput_of compositionData).outer.target.decodingDegree
        (section96CompositionInput_of compositionData).outer.target.fieldCard)
      input.input.source.decodingDegree input.input.tupleArity input.input.source.fieldCard
      input.input.subfieldCard input.input.source.dimension input.input.Delta
  listMax_polynomial :
    PolynomialListBoundWitness
      (fun δ => lemma161ListMax (section96CompositionInput_of compositionData).b₁
        (section96CompositionInput_of compositionData).b₂
        (section96CompositionInput_of compositionData).outer.quality.listMax.bound δ)

set_option genSizeOf false in
set_option genInjectivity false in
/--
The direct realization datum for Lemma 9.3, with the §10/MR21 input stated at the level of the
exact regime.

Unlike `Lemma93ProducerRealizationData`, this record does not contain
`Lemma82RMLRListDecodingData` / `Lemma81RMLPRListDecodingData`. It contains the exact MR21 regime
records, from which `lemma93OuterLdData_of_exactMR21` / `lemma93InnerLdData_of_exactMR21` build
the list-decoding data of the constructions. The remaining fields are the §16 geometry and the
Corollary 17 numeric and source matching facts over the outputs of these constructions.
-/
structure Lemma93ProducerExactMR21Materialization
    {q : ℕ → ℕ → ℕ → ℕ}
    (family : BipartiteExpanderFamily)
    (input : Lemma93FinalRMRRConstructionInputRealized family.toRightDegreeReductionProfile q) where
  side : Lemma93ProducerSideConditions input.input
  outerMR21Data : Lemma82RMLRExactMR21Data
    (lemma91ToLemma82Input (lemma93OuterInput input.input side))
    (lemma91ToLemma82Realization (lemma93OuterRealization input side))
  innerMR21Data : Lemma81RMLPRExactMR21Data
    (lemma92ToLemma81Input (lemma93InnerInput input.input side))
    (lemma92ToLemma81Realization (lemma93InnerRealization input side))
  compositionData :
    Section96CompositionData
      (lemma93RunOuterProducer family input side
        (lemma93OuterLdData_of_exactMR21 family input side outerMR21Data)).algorithm
      (lemma93RunInnerProducer family input side
        (lemma93InnerLdData_of_exactMR21 family input side innerMR21Data)).algorithm
  algorithm_sourceDomain_eq :
    (lemma161_rmRightReader_composition
      (section96CompositionInput_of compositionData)).some.algorithm.sourceDomain =
        input.input.sourceDomain
  sourceProfile_eq : (section96CompositionInput_of compositionData).outer.source = input.input.source
  target_fieldCard_eq :
    (section96CompositionInput_of compositionData).inner.target.fieldCard =
      input.input.source.fieldCard
  target_dimension_eq_encodingDegree :
    (section96CompositionInput_of compositionData).inner.target.dimension =
      (section96CompositionInput_of compositionData).inner.target.encodingDegree
  target_dimension_ge_four :
    4 ≤ (section96CompositionInput_of compositionData).inner.target.dimension
  target_dimension_bound :
    ∃ C : ℝ, 0 < C ∧
      ((section96CompositionInput_of compositionData).inner.target.dimension : ℝ) ≤
        C *
          (PCP.logNatSize (input.input.tupleArity + input.input.Delta + 2) +
            PCP.logNatSize
              (Nat.clog 2 (input.input.source.encodingDegree + 2) + 2))
  tupleArity_eq :
    (section96CompositionInput_of compositionData).outer.tupleArity = input.input.tupleArity
  tupleCount_eq :
    (section96CompositionInput_of compositionData).outer.tupleCount = input.input.tupleCount
  outer_depth_eq : (section96CompositionInput_of compositionData).outer.params.depth = 1
  outer_degLeft_eq :
    (section96CompositionInput_of compositionData).outer.params.degLeft =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ)
  outer_degRight_eq :
    (section96CompositionInput_of compositionData).outer.params.degRight =
      family.toRightDegreeReductionProfile.T input.input.Delta
  inner_degLeft_eq :
    (section96CompositionInput_of compositionData).inner.params.degLeft =
      family.toRightDegreeReductionProfile.T input.input.Delta ^ (2 : ℕ)
  inner_degRight_eq :
    (section96CompositionInput_of compositionData).inner.params.degRight =
      family.toRightDegreeReductionProfile.T input.input.Delta
  size_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 ≤ η ∧
      (((section96CompositionInput_of compositionData).outer.params.size *
          (section96CompositionInput_of compositionData).inner.params.size : ℕ) : ℝ) ≤
        C *
          (((input.input.tupleCount +
              input.input.source.fieldCard ^ input.input.source.dimension : ℕ) : ℝ)) *
          Real.rpow (input.input.source.fieldCard : ℝ) η *
          Real.rpow (input.input.subfieldCard : ℝ) (2 * (input.input.source.dimension : ℝ)) *
          (input.input.Delta : ℝ) ^ (4 : ℕ)
  block_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      (((section96CompositionInput_of compositionData).outer.params.degLeft *
          (section96CompositionInput_of compositionData).inner.params.block : ℕ) : ℝ) ≤
        C *
          Real.rpow
            ((1 + input.input.tupleArity +
              Nat.clog 2 (input.input.source.encodingDegree + 2) +
              input.input.Delta : ℕ) : ℝ) c *
          PCP.logNatSize input.input.source.fieldCard
  deltaMin_bound :
    FinalRMRRDeltaBoundWitness
      (lemma161DeltaMin (section96CompositionInput_of compositionData).b₁
        (section96CompositionInput_of compositionData).b₂
        (section96CompositionInput_of compositionData).outer.quality.deltaMin
        (section96CompositionInput_of compositionData).inner.quality.deltaMin
        (section96CompositionInput_of compositionData).outer.target.decodingDegree
        (section96CompositionInput_of compositionData).outer.target.fieldCard)
      input.input.source.decodingDegree input.input.tupleArity input.input.source.fieldCard
      input.input.subfieldCard input.input.source.dimension input.input.Delta
  listMax_polynomial :
    PolynomialListBoundWitness
      (fun δ => lemma161ListMax (section96CompositionInput_of compositionData).b₁
        (section96CompositionInput_of compositionData).b₂
        (section96CompositionInput_of compositionData).outer.quality.listMax.bound δ)


end

end
end
end PCP.MRTwoQuery
