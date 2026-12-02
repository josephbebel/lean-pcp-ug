import PCP.BGHSV04.General.CaseSplit
import PCP.BGHSV04.General.Edge.SoundnessReadback
import PCP.BGHSV04.General.Edge.Residuals
import PCP.BGHSV04.Structured.NeighborAffine
import PCP.BGHSV04.General.LowDegree.Branch

/-!
# The Edge-Consistency alternative over a general ambient space

Part of the proof of Lemma 8.8 (soundness of the Main Construct) of Ben-Sasson, Goldreich, Harsha,
Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*, over
`F^(n+1)`. In the Edge-Consistency alternative (`generalEdgeAlternative`), the tables of one layer
are `8ε`-close to low-degree polynomials `A`, `P` for which Equation (3) fails somewhere. This file
combines that alternative with the general-dimensional Claim 8.3 estimate: the decoded oracle is
then far, on average, from the accepting code of the Edge test
(`structuredGeneralEdgeAlternative_physicalDistance_lower`), and hence from the accepting code of
the whole field part of the local view
(`structuredGeneralEdgeAlternative_physicalFieldDistance_lower`). The residual polynomials stay
multivariate through the component shift and the Schwartz–Zippel bound; no restriction to a line
is used.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

set_option maxHeartbeats 1200000 in
/-- Composing with a cyclic component shift and the structured Edge neighbour map preserves the
probability that two functions disagree: it equals `relativeDistance r s`. Both maps are
bijections of `F^m`. -/
theorem eventProb_ne_comp_rightShift_structuredNeighborOneAt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h m : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h)
    (i k : ℕ) (r s : (Fin m → F) → F) :
    Probability.eventProb (fun x : Fin m → F =>
      r (structuredNeighborOneAt basis hhf hm hhh i (rightCyclicShiftIterate k x)) ≠
        s (structuredNeighborOneAt basis hhf hm hhh i (rightCyclicShiftIterate k x))) =
      relativeDistance r s := by
  let shiftEquiv : (Fin m → F) ≃ (Fin m → F) :=
    { toFun := rightCyclicShiftIterate k
      invFun := leftCyclicShiftIterate k
      left_inv := leftCyclicShiftIterate_rightCyclicShiftIterate k
      right_inv := rightCyclicShiftIterate_leftCyclicShiftIterate k }
  let neighborEquiv : (Fin m → F) ≃ (Fin m → F) :=
    Equiv.ofBijective (structuredNeighborOneAt basis hhf hm hhh i)
      (structuredNeighborOneAt_bijective basis hhf hm hhh i)
  let e := shiftEquiv.trans neighborEquiv
  calc
    _ = Probability.eventProb (fun x : Fin m → F => r x ≠ s x) := by
      change Probability.eventProb (fun x : Fin m → F => (fun y => r y ≠ s y) (e x)) = _
      exact eventProb_comp_equiv e (fun y : Fin m → F => r y ≠ s y)
    _ = relativeDistance r s := (relativeDistance_eq_eventProb_ne r s).symm

set_option maxHeartbeats 6000000 in
/-- **The general-`m` Edge-Consistency alternative bounds the Edge test's distance.**

Let the assignment and constraint tables be obtained from an arbitrary oracle by
`generalEdgeAssignmentOfOracle` and `generalEdgeConstraintOfOracle`, and suppose the Edge
alternative holds for low-degree polynomials `A`, `P` within the stated degree bounds, with
`degreeBound/|F| ≤ ε`. Then there is a layer `i` at which the average distance of the oracle's
Edge-test view from `bundledPhysicalGeneralEdgeComponentCode` is at least `(1 - 41ε)/5`
(the Claim 8.3 lower bound). -/
theorem structuredGeneralEdgeAlternative_physicalDistance_lower
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [Fintype Y] [Nonempty Y]
    {f h nodeCount n l c assignmentDegree constraintDegree gateDegree psiDegree degreeBound : ℕ}
    {ε : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l) (hc : 0 < c)
    (hlc : l = h * c) (hcm : c % (n + 1) = 0)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin nodeCount → F)
    (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (A : Fin l → MvPolynomial (Fin (n + 1)) F)
    (P : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F)
    (hdegreeA : ∀ j, (A j).totalDegree ≤ assignmentDegree)
    (hdegreeP : ∀ j k b, (P j k b).totalDegree ≤ constraintDegree)
    (hgate : ∀ j, (gatePolynomial j).totalDegree ≤ gateDegree)
    (hpsi : psi1.totalDegree ≤ psiDegree)
    (hedge : generalEdgeAlternative ε hl
      (generalEdgeAssignmentOfOracle h oracle)
      (generalEdgeConstraintOfOracle h oracle) A P
      (fun j x => structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
        psi1 gatePolynomial A j x))
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        degreeBound)
    (hresDegree₁ :
      max constraintDegree (psiDegree * max gateDegree assignmentDegree) ≤ degreeBound)
    (hroot : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    ∃ i : Fin l,
      (1 - 41 * ε) / 5 ≤
        Probability.avg (fun r : AlgebraicTestRandom F Y l n nodeCount pivot =>
          distanceToCode
            (bundledPhysicalGeneralEdgeComponentCode pivot h
              (structuredEdgeRule₀ basis hh4)
              (structuredEdgeRule₁ psi1 gatePolynomial) r i)
            (fun q : Fin 5 × F =>
              oracle (bundledPhysicalAlgebraicEdgePoint r.edgeFiber
                  (bundledPhysicalEdgeSlotIndex
                    (bundledPhysicalEdgeLineFlag h (wrappedDeBruijnLayerSuccessor hl))
                    (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) i q.2 q.1))
                (bundledPhysicalAlgebraicEdgeSlot
                  (wrappedDeBruijnLayerSuccessor hl) i q.1))) := by
  classical
  let assignment := generalEdgeAssignmentOfOracle h oracle
  let constraint := generalEdgeConstraintOfOracle h oracle
  let nextLayer : Fin l → Fin l := wrappedDeBruijnLayerSuccessor hl
  let edgeRule₀ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ basis hh4
  let edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₁ psi1 gatePolynomial
  let p₀ : (Fin l × (Fin (n + 1) → F)) → F := fun z =>
    MvPolynomial.eval z.2 (P z.1 0 0)
  let p₁ : (Fin l × (Fin (n + 1) → F)) → F := fun z =>
    MvPolynomial.eval z.2 (P z.1 0 1)
  let a : (Fin l × (Fin (n + 1) → F)) → F := fun z =>
    MvPolynomial.eval z.2 (A z.1)
  let b₀ : (Fin l × (Fin (n + 1) → F)) → F := fun z =>
    MvPolynomial.eval z.2 (A (nextLayer z.1))
  let b₁ : (Fin l × (Fin (n + 1) → F)) → F := fun z =>
    MvPolynomial.eval
      (structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh z.1.1 z.2)
      (A (nextLayer z.1))
  let p₀' := shiftedEdgeValue h p₀
  let p₁' := shiftedEdgeValue h p₁
  let a' := shiftedEdgeValue h a
  let b₀' := shiftedEdgeValue h b₀
  let b₁' := shiftedEdgeValue h b₁
  rcases hedge with ⟨i, hP₀, hP₁, hA, hAnext, hnot⟩
  refine ⟨i, ?_⟩
  have hnext (j : Fin l) :
      (nextLayer j).1 / h = j.1 / h ∨
        (nextLayer j).1 / h % (n + 1) = (j.1 / h + 1) % (n + 1) := by
    exact wrappedDeBruijnLayerSuccessor_blockIndex_mod hl hhh hc hlc hcm j
  let shiftEquiv : ℕ → (Fin (n + 1) → F) ≃ (Fin (n + 1) → F) := fun k =>
    { toFun := rightCyclicShiftIterate k
      invFun := leftCyclicShiftIterate k
      left_inv := leftCyclicShiftIterate_rightCyclicShiftIterate k
      right_inv := rightCyclicShiftIterate_leftCyclicShiftIterate k }
  have hshiftEvent (r s : (Fin (n + 1) → F) → F) (k : ℕ) :
      Probability.eventProb (fun x : Fin (n + 1) → F =>
        r (rightCyclicShiftIterate k x) ≠ s (rightCyclicShiftIterate k x)) =
        relativeDistance r s := by
    calc
      _ = relativeDistance
          (fun x => r (shiftEquiv k x)) (fun x => s (shiftEquiv k x)) :=
        (relativeDistance_eq_eventProb_ne _ _).symm
      _ = relativeDistance r s := relativeDistance_comp_equiv (shiftEquiv k) r s
  have hread (x : Fin (n + 1) → F) :=
    bundledPhysicalGeneralEdge_values_eq_shifted basis hhf hhh nextLayer hnext oracle i x
  have hclose₀ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      oracle x (constraintSlot i (0 : Fin (n + 2)) 0) ≠ p₀' (i, x)) ≤ 8 * ε := by
    calc
      _ = Probability.eventProb (fun x : Fin (n + 1) → F =>
          constraint i 0 0 (rightCyclicShiftIterate (i.1 / h + 1) x) ≠
            MvPolynomial.eval (rightCyclicShiftIterate (i.1 / h + 1) x) (P i 0 0)) := by
        apply congrArg Probability.eventProb
        funext x
        rw [(hread x).1]
        rfl
      _ = relativeDistance (constraint i 0 0) (fun x => MvPolynomial.eval x (P i 0 0)) :=
        hshiftEvent (constraint i 0 0) (fun x => MvPolynomial.eval x (P i 0 0)) _
      _ ≤ 8 * ε := hP₀
  have hclose₁ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      oracle x (constraintSlot i (0 : Fin (n + 2)) 1) ≠ p₁' (i, x)) ≤ 8 * ε := by
    calc
      _ = Probability.eventProb (fun x : Fin (n + 1) → F =>
          constraint i 0 1 (rightCyclicShiftIterate (i.1 / h + 1) x) ≠
            MvPolynomial.eval (rightCyclicShiftIterate (i.1 / h + 1) x) (P i 0 1)) := by
        apply congrArg Probability.eventProb
        funext x
        rw [(hread x).2.1]
        rfl
      _ = relativeDistance (constraint i 0 1) (fun x => MvPolynomial.eval x (P i 0 1)) :=
        hshiftEvent (constraint i 0 1) (fun x => MvPolynomial.eval x (P i 0 1)) _
      _ ≤ 8 * ε := hP₁
  have hclose₂ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      oracle x (assignmentSlot i) ≠ a' (i, x)) ≤ 8 * ε := by
    calc
      _ = Probability.eventProb (fun x : Fin (n + 1) → F =>
          assignment i (rightCyclicShiftIterate (i.1 / h + 1) x) ≠
            MvPolynomial.eval (rightCyclicShiftIterate (i.1 / h + 1) x) (A i)) := by
        apply congrArg Probability.eventProb
        funext x
        rw [(hread x).2.2.1]
        rfl
      _ = relativeDistance (assignment i) (fun x => MvPolynomial.eval x (A i)) :=
        hshiftEvent (assignment i) (fun x => MvPolynomial.eval x (A i)) _
      _ ≤ 8 * ε := hA
  have hclose₃ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      oracle (bundledPhysicalGeneralEdgeNeighbor
          (bundledPhysicalEdgeLineFlag h nextLayer) (fun _ => 0) i x)
          (assignmentSlot (nextLayer i)) ≠ b₀' (i, x)) ≤ 8 * ε := by
    calc
      _ = Probability.eventProb (fun x : Fin (n + 1) → F =>
          assignment (nextLayer i) (rightCyclicShiftIterate (i.1 / h + 1) x) ≠
            MvPolynomial.eval (rightCyclicShiftIterate (i.1 / h + 1) x)
              (A (nextLayer i))) := by
        apply congrArg Probability.eventProb
        funext x
        rw [(hread x).2.2.2.1]
        rfl
      _ = relativeDistance (assignment (nextLayer i))
          (fun x => MvPolynomial.eval x (A (nextLayer i))) :=
        hshiftEvent (assignment (nextLayer i))
          (fun x => MvPolynomial.eval x (A (nextLayer i))) _
      _ ≤ 8 * ε := hAnext
  have hclose₄ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      oracle (bundledPhysicalGeneralEdgeNeighbor
          (bundledPhysicalEdgeLineFlag h nextLayer)
          (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh) i x)
          (assignmentSlot (nextLayer i)) ≠ b₁' (i, x)) ≤ 8 * ε := by
    calc
      _ = Probability.eventProb (fun x : Fin (n + 1) → F =>
          assignment (nextLayer i)
              (structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh i.1
                (rightCyclicShiftIterate (i.1 / h + 1) x)) ≠
            MvPolynomial.eval
              (structuredNeighborOneAt basis hhf (Nat.succ_pos n) hhh i.1
                (rightCyclicShiftIterate (i.1 / h + 1) x))
              (A (nextLayer i))) := by
        apply congrArg Probability.eventProb
        funext x
        rw [(hread x).2.2.2.2]
        rfl
      _ = relativeDistance (assignment (nextLayer i))
          (fun x => MvPolynomial.eval x (A (nextLayer i))) :=
        eventProb_ne_comp_rightShift_structuredNeighborOneAt
          basis hhf (Nat.succ_pos n) hhh i.1 (i.1 / h + 1)
          (assignment (nextLayer i))
          (fun x => MvPolynomial.eval x (A (nextLayer i)))
      _ ≤ 8 * ε := hAnext
  obtain ⟨Q₀, Q₁, hQ₀, hQ₁, hdegreeQ₀, hdegreeQ₁, hnonzero⟩ :=
    structuredGeneralEdge_residualPolynomials basis hh4 hhf (Nat.succ_pos n) hhh hl
      psi1 gatePolynomial A P hdegreeA hdegreeP hgate hpsi i hnot
  let R₀ : Fin l → MvPolynomial (Fin (n + 1)) F := fun j =>
    MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) (j.1 / h + 1))) (Q₀ j)
  let R₁ : Fin l → MvPolynomial (Fin (n + 1)) F := fun j =>
    MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) (j.1 / h + 1))) (Q₁ j)
  have hR₀ (x : Fin (n + 1) → F) :
      MvPolynomial.eval x (R₀ i) =
        p₀' (i, x) - shiftedEdgeRule h edgeRule₀ (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) := by
    exact shiftedEdge_defect_rename h edgeRule₀ p₀ a b₀ b₁ Q₀ i (hQ₀ i) x
  have hR₁ (x : Fin (n + 1) → F) :
      MvPolynomial.eval x (R₁ i) =
        p₁' (i, x) - shiftedEdgeRule h edgeRule₁ (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) := by
    exact shiftedEdge_defect_rename h edgeRule₁ p₁ a b₀ b₁ Q₁ i (hQ₁ i) x
  have hdegreeR₀ : (R₀ i).totalDegree ≤ degreeBound :=
    (totalDegree_rename_cyclicShiftPerm_le _ _).trans ((hdegreeQ₀ i).trans hresDegree₀)
  have hdegreeR₁ : (R₁ i).totalDegree ≤ degreeBound :=
    (totalDegree_rename_cyclicShiftPerm_le _ _).trans ((hdegreeQ₁ i).trans hresDegree₁)
  have hnonzeroR : R₀ i ≠ 0 ∨ R₁ i ≠ 0 := by
    rcases hnonzero with hzero | hzero
    · exact Or.inl (rename_cyclicShiftPerm_ne_zero _ hzero)
    · exact Or.inr (rename_cyclicShiftPerm_ne_zero _ hzero)
  have hidentity : Probability.eventProb (fun x : Fin (n + 1) → F =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
        edgeConsistencyCode (shiftedEdgeRule h edgeRule₀)
          (shiftedEdgeRule h edgeRule₁) (i, x)) ≤ ε :=
    (edgeConsistency_eventProb_le_of_mvIdentity_at
      (shiftedEdgeRule h edgeRule₀) (shiftedEdgeRule h edgeRule₁)
      p₀' p₁' a' b₀' b₁' R₀ R₁ i hR₀ hR₁ hdegreeR₀ hdegreeR₁ hnonzeroR).trans hroot
  simpa [nextLayer, edgeRule₀, edgeRule₁] using
    bundledPhysicalGeneralEdgeBranch_avg_distance_ge_claim83 hl direction pivot nodes h
      nextLayer (bundledPhysicalEdgeLineFlag h nextLayer)
      (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
      edgeRule₀ edgeRule₁ oracle i p₀' p₁' a' b₀' b₁'
      hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hidentity

/-- The distance of the whole field part of the local view from its accepting code bounds the
distance of its Edge part: after averaging over the random string,
`|Fin 2 × F| · E[dist(Edge view, Edge code)] ≤ |Q| · E[dist(view, field code)]`, where `Q` is
`bundledPhysicalGeneralQuerySlot F h`. -/
theorem bundledPhysicalGeneralFieldDistance_avg_ge_edge
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (view : GeneralTestRandom F Y l n h pivot →
      bundledPhysicalGeneralQuerySlot F h → bundledProofAlphabet F l (n + 1)) :
    (Fintype.card (Fin 2 × F) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralEdgeAcceptingCode pivot shiftHeight nextLayer edgeFlag
              edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q => view R (Sum.inr (Sum.inl q)))) ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (view R)) := by
  have hpoint (R : GeneralTestRandom F Y l n h pivot) :
      (Fintype.card (Fin 2 × F) : ℝ) *
          distanceToCode
            (bundledPhysicalGeneralEdgeAcceptingCode pivot shiftHeight nextLayer edgeFlag
              edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q => view R (Sum.inr (Sum.inl q))) ≤
        (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (view R) := by
    have hCfield := bundledPhysicalGeneralFieldAcceptingCode_nonempty pivot shiftHeight
      assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
    have hCtail :
        (bundledPhysicalGeneralTailAcceptingCode pivot shiftHeight constraintDegree nodes
          nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1).Nonempty := by
      obtain ⟨w, hw⟩ := hCfield
      exact ⟨fun q => w (Sum.inr q), bundledPhysicalGeneralFieldAccepts_tailProjection pivot
        shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ R.1 w hw⟩
    have hfield := bundledPhysicalGeneralFieldDistance_ge_lowDegree_add_tail pivot shiftHeight
      assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      R.1 hCfield (view R)
    have htail := bundledPhysicalGeneralTailDistance_ge_edge_add_zero_add_identity pivot
      shiftHeight constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1
      hCtail (fun q => view R (Sum.inr q))
    have hlow : 0 ≤ (Fintype.card F : ℝ) *
        distanceToCode
          (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
          (fun t : F => view R (Sum.inl t)) :=
      mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
    have hzero : 0 ≤ (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n) constraintDegree nodes)
          (fun q => view R (Sum.inr (Sum.inr (Sum.inl q)))) :=
      mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
    have hidentity : 0 ≤ (Fintype.card F : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
          (fun t : F => view R (Sum.inr (Sum.inr (Sum.inr t)))) :=
      mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
    linarith
  have havg := Probability.avg_le_avg hpoint
  simpa only [Probability.avg_mul_left] using havg

set_option maxHeartbeats 6000000 in
/-- **The general-`m` Edge-Consistency alternative of Lemma 8.8, for the field part of the local
view.** Under the hypotheses of `structuredGeneralEdgeAlternative_physicalDistance_lower`,
`|F| · (1 - 41ε)/5 ≤ |Q| · E[dist(view, bundledPhysicalGeneralFieldAcceptingCode …)]`, where
`Q = bundledPhysicalGeneralQuerySlot F nodeCount`. -/
theorem structuredGeneralEdgeAlternative_physicalFieldDistance_lower
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [Fintype Y] [Nonempty Y]
    {f h nodeCount n l c assignmentDegree constraintDegree correctedAssignmentDegree
      correctedConstraintDegree gateDegree psiDegree degreeBound : ℕ}
    {ε : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hhh : 0 < h) (hl : 0 < l) (hc : 0 < c)
    (hlc : l = h * c) (hcm : c % (n + 1) = 0)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin (n + 1)) F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin nodeCount → F)
    (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (A : Fin l → MvPolynomial (Fin (n + 1)) F)
    (P : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F)
    (hdegreeA : ∀ j, (A j).totalDegree ≤ correctedAssignmentDegree)
    (hdegreeP : ∀ j k b, (P j k b).totalDegree ≤ correctedConstraintDegree)
    (hgate : ∀ j, (gatePolynomial j).totalDegree ≤ gateDegree)
    (hpsi : psi1.totalDegree ≤ psiDegree)
    (hedge : generalEdgeAlternative ε hl
      (generalEdgeAssignmentOfOracle h oracle)
      (generalEdgeConstraintOfOracle h oracle) A P
      (fun j x => structuredASConstraintValue basis hh4 hhf (Nat.succ_pos n) hhh hl
        psi1 gatePolynomial A j x))
    (hresDegree₀ :
      max correctedConstraintDegree
          (Fintype.card (Fin 4 → ZMod 2) * correctedAssignmentDegree) ≤
        degreeBound)
    (hresDegree₁ :
      max correctedConstraintDegree
          (psiDegree * max gateDegree correctedAssignmentDegree) ≤ degreeBound)
    (hroot : (degreeBound : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    (Fintype.card F : ℝ) * ((1 - 41 * ε) / 5) ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
          distanceToCode
            (bundledPhysicalGeneralFieldAcceptingCode pivot h assignmentDegree constraintDegree
              nodes (wrappedDeBruijnLayerSuccessor hl)
              (bundledPhysicalEdgeLineFlag h (wrappedDeBruijnLayerSuccessor hl))
              (bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh)
              (structuredEdgeRule₀ basis hh4)
              (structuredEdgeRule₁ psi1 gatePolynomial) R.1)
            (fun q => oracle
              (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q))) := by
  classical
  rcases structuredGeneralEdgeAlternative_physicalDistance_lower basis hh4 hhf hhh hl hc hlc
      hcm psi1 gatePolynomial direction pivot nodes oracle A P hdegreeA hdegreeP hgate hpsi hedge
      hresDegree₀ hresDegree₁ hroot with ⟨i, hi⟩
  let nextLayer : Fin l → Fin l := wrappedDeBruijnLayerSuccessor hl
  let edgeFlag : Fin l → Fin 2 := bundledPhysicalEdgeLineFlag h nextLayer
  let edgeNudge : Fin l → F := bundledPhysicalEdgeBasisNudge (l := l) basis hhf hhh
  let edgeRule₀ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₀ basis hh4
  let edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F :=
    structuredEdgeRule₁ psi1 gatePolynomial
  have hprojection (r : AlgebraicTestRandom F Y l n nodeCount pivot) :
      (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalGeneralEdgeComponentCode pivot h edgeRule₀ edgeRule₁ r i)
            (fun q : Fin 5 × F =>
              oracle (bundledPhysicalAlgebraicEdgePoint r.edgeFiber
                  (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i q.2 q.1))
                (bundledPhysicalAlgebraicEdgeSlot nextLayer i q.1)) ≤
        (Fintype.card (Fin 2 × F) : ℝ) *
          distanceToCode
            (bundledPhysicalGeneralEdgeAcceptingCode pivot h nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ r)
            (fun q => oracle (bundledPhysicalAlgebraicEdgePoint r.edgeFiber q)) := by
    have hCfield := bundledPhysicalGeneralFieldAcceptingCode_nonempty pivot h assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
    obtain ⟨w, hw⟩ := hCfield
    have hCtail := bundledPhysicalGeneralFieldAccepts_tailProjection pivot h assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r w hw
    exact bundledPhysicalGeneralEdgeDistance_ge_componentDistance pivot h nextLayer edgeFlag
      edgeNudge edgeRule₀ edgeRule₁ r i ⟨fun q => w (Sum.inr (Sum.inl q)), hCtail.1⟩
      (fun q => oracle (bundledPhysicalAlgebraicEdgePoint r.edgeFiber q))
  have hedgeAlgebraic : (Fintype.card F : ℝ) * ((1 - 41 * ε) / 5) ≤
      (Fintype.card (Fin 2 × F) : ℝ) *
        Probability.avg (fun r : AlgebraicTestRandom F Y l n nodeCount pivot =>
          distanceToCode
            (bundledPhysicalGeneralEdgeAcceptingCode pivot h nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ r)
            (fun q => oracle (bundledPhysicalAlgebraicEdgePoint r.edgeFiber q))) := by
    have hscaled := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (Fintype.card F))
    have havg := Probability.avg_le_avg hprojection
    rw [Probability.avg_mul_left, Probability.avg_mul_left] at havg
    exact hscaled.trans havg
  let : Nonempty (axisLineBase F (n + 1) (0 : Fin (n + 1))) :=
    ⟨⟨fun _ => 0, by simp⟩⟩
  have hedgeGeneral : (Fintype.card F : ℝ) * ((1 - 41 * ε) / 5) ≤
      (Fintype.card (Fin 2 × F) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
          distanceToCode
            (bundledPhysicalGeneralEdgeAcceptingCode pivot h nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ R.1)
            (fun q => oracle
              (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2
                (Sum.inr (Sum.inl q))))) := by
    calc
      _ ≤ _ := hedgeAlgebraic
      _ = _ := by
        congr 1
        symm
        simpa [GeneralTestRandom, bundledPhysicalGeneralPoint] using
          (Probability.avg_product_right_const
            (f := fun r : AlgebraicTestRandom F Y l n nodeCount pivot =>
              distanceToCode
                (bundledPhysicalGeneralEdgeAcceptingCode pivot h nextLayer edgeFlag edgeNudge
                  edgeRule₀ edgeRule₁ r)
                (fun q => oracle (bundledPhysicalAlgebraicEdgePoint r.edgeFiber q))))
  exact hedgeGeneral.trans
    (bundledPhysicalGeneralFieldDistance_avg_ge_edge pivot h assignmentDegree constraintDegree
      nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      (fun R q => oracle (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q)))

end

end
end PCP.BGHSV04
