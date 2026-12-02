import PCP.BGHSV04.General.CaseSplit
import PCP.BGHSV04.General.Edge.SoundnessReadback
import PCP.BGHSV04.General.Identity.Branch
import PCP.BGHSV04.General.LowDegree.Branch

/-!
# The terminal alternative of Lemma 8.8 at general ambient dimension

In the soundness proof of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity*, the terminal alternative says that the last-axis constraint table is close to a nonzero
low-degree polynomial. The constraint tables read from the proof oracle
(`generalEdgeConstraintOfOracle`) are the oracle precomposed with a cyclic shift of the
coordinates. This file precomposes the corrected terminal polynomial with the same shift, applies
Claim 8.2 to the Identity test, and bounds the distance of the whole algebraic-test view (the
"physical" field view, indexed by `bundledPhysicalGeneralQuerySlot`) from below by its Identity
part.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-- The average distance of the whole algebraic-test field view, weighted by the size of its query
set, is at least `|F|` times the average distance of its Identity part. -/
theorem bundledPhysicalGeneralFieldDistance_avg_ge_identity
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
    (Fintype.card F : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
            (fun t : F => view R (Sum.inr (Sum.inr (Sum.inr t))))) ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (view R)) := by
  have hpoint (R : GeneralTestRandom F Y l n h pivot) :
      (Fintype.card F : ℝ) *
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
            (fun t : F => view R (Sum.inr (Sum.inr (Sum.inr t)))) ≤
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
      obtain ⟨c, hc⟩ := hCfield
      exact ⟨fun q => c (Sum.inr q), bundledPhysicalGeneralFieldAccepts_tailProjection pivot
        shiftHeight assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ R.1 c hc⟩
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
    have hedge : 0 ≤ (Fintype.card (Fin 2 × F) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralEdgeAcceptingCode pivot shiftHeight nextLayer edgeFlag
            edgeNudge edgeRule₀ edgeRule₁ R.1)
          (fun q => view R (Sum.inr (Sum.inl q))) :=
      mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
    have hzero : 0 ≤ (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n) constraintDegree nodes)
          (fun q => view R (Sum.inr (Sum.inr (Sum.inl q)))) :=
      mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
    linarith
  have havg := Probability.avg_le_avg hpoint
  simpa only [Probability.avg_mul_left] using havg

set_option maxHeartbeats 2400000 in
/-- The terminal alternative of Lemma 8.8 at general ambient dimension. If the terminal constraint
table read from `oracle` is `8ε`-close to a nonzero polynomial of total degree at most
`correctedConstraintDegree ≤ ε|F|`, then `|F| (1 - 9ε)` is at most
`|bundledPhysicalGeneralQuerySlot F nodeCount|` times the average distance of the algebraic-test
field view to its accepting code. The proof applies Claim 8.2
(`bundledPhysicalGeneralIdentityBranch_avg_distance_ge_claim82`) and then
`bundledPhysicalGeneralFieldDistance_avg_ge_identity`. -/
theorem generalTerminalAlternative_physicalFieldDistance_lower
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Y] [Nonempty Y]
    {l n nodeCount shiftHeight assignmentDegree constraintDegree
      correctedConstraintDegree : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin nodeCount → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (P : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F)
    (hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ correctedConstraintDegree)
    (hterminal : generalTerminalAlternative ε
      (generalEdgeConstraintOfOracle shiftHeight oracle) P)
    (hroot : (correctedConstraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    (Fintype.card F : ℝ) * (1 - 9 * ε) ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
          distanceToCode
            (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree constraintDegree
              nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q => oracle
              (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q))) := by
  classical
  rcases hterminal with ⟨i, b, hclose, x, hx⟩
  let k := (Fin.last (n + 1)).val + i.1 / shiftHeight + 1
  let e : (Fin (n + 1) → F) ≃ (Fin (n + 1) → F) :=
    { toFun := rightCyclicShiftIterate k
      invFun := leftCyclicShiftIterate k
      left_inv := leftCyclicShiftIterate_rightCyclicShiftIterate k
      right_inv := rightCyclicShiftIterate_leftCyclicShiftIterate k }
  let P' := MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) k))
    (P i (Fin.last (n + 1)) b)
  have horacle (y : Fin (n + 1) → F) :
      oracle y (constraintSlot i (Fin.last (n + 1)) b) =
        generalEdgeConstraintOfOracle shiftHeight oracle i (Fin.last (n + 1)) b (e y) := by
    simp [generalEdgeConstraintOfOracle, e, k,
      leftCyclicShiftIterate_rightCyclicShiftIterate]
  have heval (y : Fin (n + 1) → F) :
      MvPolynomial.eval y P' =
        MvPolynomial.eval (e y) (P i (Fin.last (n + 1)) b) := by
    exact eval_rename_cyclicShiftPerm k (P i (Fin.last (n + 1)) b) y
  let rTable : (Fin (n + 1) → F) → F :=
    generalEdgeConstraintOfOracle shiftHeight oracle i (Fin.last (n + 1)) b
  let sTable : (Fin (n + 1) → F) → F := fun y =>
    MvPolynomial.eval y (P i (Fin.last (n + 1)) b)
  have hreindex : relativeDistance (fun y => rTable (e y)) (fun y => sTable (e y)) =
      relativeDistance rTable sTable :=
    relativeDistance_comp_equiv e rTable sTable
  have hclose' : relativeDistance
      (fun y : Fin (n + 1) → F => oracle y (constraintSlot i (Fin.last (n + 1)) b))
      (fun y => MvPolynomial.eval y P') ≤ 8 * ε := by
    calc
      _ = relativeDistance (fun y => rTable (e y)) (fun y => sTable (e y)) := by
            congr 1 <;> funext y
            · simpa [rTable] using horacle y
            · simpa [sTable] using heval y
      _ = relativeDistance rTable sTable := hreindex
      _ ≤ 8 * ε := by simpa [rTable, sTable] using hclose
  have hdegree' : P'.totalDegree ≤ correctedConstraintDegree :=
    (totalDegree_rename_cyclicShiftPerm_le k _).trans (hdegreeP i _ b)
  have hnonzero : P' ≠ 0 := by
    apply rename_cyclicShiftPerm_ne_zero k
    intro hzero
    simp [hzero] at hx
  have hidentity := bundledPhysicalGeneralIdentityBranch_avg_distance_ge_claim82
    (Y := Y) (h := nodeCount) hl pivot oracle i b P' hdegree' hclose' hnonzero hroot
  let : Nonempty (axisLineBase F (n + 1) (0 : Fin (n + 1))) :=
    ⟨⟨fun _ => 0, by simp⟩⟩
  have hidentityGeneral : 1 - 9 * ε ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
        distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
          (fun t : F => oracle (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2
            (Sum.inr (Sum.inr (Sum.inr t)))))) := by
    calc
      1 - 9 * ε ≤ Probability.avg (fun r : AlgebraicTestRandom F Y l n nodeCount pivot =>
          distanceToCode
            (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
            (fun t : F => oracle (lastCoordinateFiberPoint r.identityFiber t))) := hidentity
      _ = _ := by
        symm
        simpa [GeneralTestRandom, bundledPhysicalGeneralPoint] using
          (Probability.avg_product_right_const
            (f := fun r : AlgebraicTestRandom F Y l n nodeCount pivot =>
              distanceToCode
                (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
                (fun t : F => oracle (lastCoordinateFiberPoint r.identityFiber t))))
  exact (mul_le_mul_of_nonneg_left hidentityGeneral (Nat.cast_nonneg _)).trans
    (bundledPhysicalGeneralFieldDistance_avg_ge_identity pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      (fun R q => oracle (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q)))

end

end
end PCP.BGHSV04
