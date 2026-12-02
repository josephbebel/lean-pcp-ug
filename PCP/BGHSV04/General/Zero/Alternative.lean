import PCP.BGHSV04.General.Identity.Alternative
import PCP.BGHSV04.General.Zero.Branch

/-!
# The Zero-Propagation alternative of Lemma 8.8 for the general-`m` verifier

This file is part of the formalization of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust
PCPs of Proximity*.  In the general-`m` case of Lemma 8.8, the Zero-Propagation alternative is a
failure of Equation (4) for two layer-conjugated corrected polynomials on some coordinate `c`.
Rotating both polynomials by `c` moves that coordinate to coordinate `0`, as Equation (7)
prescribes (`zeroPropagation_violation_rotate_to_zero`).  Claim 8.4 then bounds the distance of the
Zero-Propagation test's view from acceptance on the two lines it reads, and
`bundledPhysicalGeneralFieldDistance_avg_ge_zero` shows that this term is part of the distance of
the verifier's whole field view.  The result is
`generalZeroAlternative_physicalFieldDistance_lower`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-- The layer-conjugated polynomial `layerConjugatedPolynomial shiftHeight i P` with its variables
cyclically shifted by `c`, so that coordinate `c` becomes coordinate `0`. -/
def zeroPhysicalStagePolynomial
    {F : Type*} [CommSemiring F] {m l : ℕ}
    (shiftHeight : ℕ) (c : Fin m) (i : Fin l)
    (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.rename (⇑(cyclicShiftPerm m c.val))
    (layerConjugatedPolynomial shiftHeight i P)

theorem eval_zeroPhysicalStagePolynomial
    {F : Type*} [CommSemiring F] {m l : ℕ}
    (shiftHeight : ℕ) (c : Fin m) (i : Fin l)
    (P : MvPolynomial (Fin m) F) (x : Fin m → F) :
    MvPolynomial.eval x (zeroPhysicalStagePolynomial shiftHeight c i P) =
      MvPolynomial.eval
        (rightCyclicShiftIterate (i.1 / shiftHeight + 1)
          (rightCyclicShiftIterate c.val x)) P := by
  rw [zeroPhysicalStagePolynomial, eval_rename_cyclicShiftPerm,
    eval_layerConjugatedPolynomial]

/-- If Equation (4) fails on coordinate `c` for `Pprev`, `Pcurr`, then it fails on coordinate `0`
for the two polynomials with variables cyclically shifted by `c` (the rotation of Equation (7)). -/
theorem zeroPropagation_violation_rotate_to_zero
    {F : Type*} [Field F] {n h : ℕ}
    (c : Fin (n + 1)) (nodes : Fin h → F)
    (Pprev Pcurr : MvPolynomial (Fin (n + 1)) F)
    (hviolate : ¬ zeroPropagationEquation nodes c
      (fun x => MvPolynomial.eval x Pprev)
      (fun x => MvPolynomial.eval x Pcurr)) :
    MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) c.val)) Pcurr ≠
      mvZeroPropagationInterpolant (0 : Fin (n + 1)) nodes
        (MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) c.val)) Pprev) := by
  classical
  intro heq
  apply hviolate
  intro y
  let x := leftCyclicShiftIterate c.val y
  have hrotate : (finRotate (n + 1))^[c.val] (0 : Fin (n + 1)) = c := by
    have h := finRotate_iterate_zero (m := n + 1) (Nat.succ_pos n) c.val
    have hzero : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (0 : Fin (n + 1)) := rfl
    rw [hzero] at h
    rw [h]
    exact Fin.ext (Nat.mod_eq_of_lt c.isLt)
  have hy : rightCyclicShiftIterate c.val x = y := by
    exact rightCyclicShiftIterate_leftCyclicShiftIterate c.val y
  have hcoord : x (0 : Fin (n + 1)) = y c := by
    have h := rightCyclicShiftIterate_eval_rotate c.val x (0 : Fin (n + 1))
    rw [hrotate, hy] at h
    exact h.symm
  have hupdate (t : F) :
      rightCyclicShiftIterate c.val (Function.update x (0 : Fin (n + 1)) t) =
        Function.update y c t := by
    rw [rightCyclicShiftIterate_update, hrotate, hy]
  have heval := congrArg (MvPolynomial.eval x) heq
  rw [eval_rename_cyclicShiftPerm, hy,
    eval_mvZeroPropagationInterpolant] at heval
  simpa only [eval_rename_cyclicShiftPerm, hupdate, hcoord] using heval

/-- The Zero-Propagation summand is part of the distance of the whole field view: after averaging
over the random tape, `|zeroPropagationQueryIndex|` times the distance of the Zero-Propagation
view to its accepting code is at most `|bundledPhysicalGeneralQuerySlot|` times the distance of
the whole view to `bundledPhysicalGeneralFieldAcceptingCode`. -/
theorem bundledPhysicalGeneralFieldDistance_avg_ge_zero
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
    (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n)
              constraintDegree nodes)
            (fun q => view R (Sum.inr (Sum.inr (Sum.inl q))))) ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (view R)) := by
  have hpoint (R : GeneralTestRandom F Y l n h pivot) :
      (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
          distanceToCode
            (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n)
              constraintDegree nodes)
            (fun q => view R (Sum.inr (Sum.inr (Sum.inl q)))) ≤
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
    have hedge : 0 ≤ (Fintype.card (Fin 2 × F) : ℝ) *
        distanceToCode
          (bundledPhysicalGeneralEdgeAcceptingCode pivot shiftHeight nextLayer edgeFlag
            edgeNudge edgeRule₀ edgeRule₁ R.1)
          (fun q => view R (Sum.inr (Sum.inl q))) :=
      mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
    have hidentity : 0 ≤ (Fintype.card F : ℝ) *
        distanceToCode
          (bundledPhysicalAlgebraicIdentityAcceptingCode (l := l) (n := n) F)
          (fun t : F => view R (Sum.inr (Sum.inr (Sum.inr t)))) :=
      mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
    linarith
  have havg := Probability.avg_le_avg hpoint
  simpa only [Probability.avg_mul_left] using havg

set_option maxHeartbeats 2400000 in
/-- **The Zero-Propagation alternative of Lemma 8.8, as a lower bound on the field view's
distance.**

If `generalZeroAlternative` holds for the corrected polynomials `P` (degree at most
`correctedConstraintDegree ≥ constraintDegree`) and `(correctedConstraintDegree + 2^h)/|F| ≤ ε`,
then `|Fin 2 × F| · (1 - 19ε)/2` is at most `|bundledPhysicalGeneralQuerySlot|` times the average
over the random tape of the distance of the oracle's view to
`bundledPhysicalGeneralFieldAcceptingCode`.

The two corrected polynomials are kept at the common layer conjugation of Equation (7) and both
rotated by the failing coordinate, which moves it to coordinate `0`. -/
theorem generalZeroAlternative_physicalFieldDistance_lower
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [Fintype Y] [Nonempty Y]
    {f h n l assignmentDegree constraintDegree correctedConstraintDegree : ℕ} {ε : ℝ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (hl : 0 < l)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1))
    (P : Fin l → Fin (n + 2) → Fin 2 → MvPolynomial (Fin (n + 1)) F)
    (hdegreeP : ∀ i j b, (P i j b).totalDegree ≤ correctedConstraintDegree)
    (hlineDegree : constraintDegree ≤ correctedConstraintDegree)
    (hzero : generalZeroAlternative basis hhf ε
      (generalEdgeConstraintOfOracle h oracle) P)
    (hroot : ((correctedConstraintDegree +
        Fintype.card (Fin h → ZMod 2) : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ ε) :
    (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) ≤
      (Fintype.card
          (bundledPhysicalGeneralQuerySlot F (Fintype.card (Fin h → ZMod 2))) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n
            (Fintype.card (Fin h → ZMod 2)) pivot =>
          distanceToCode
            (bundledPhysicalGeneralFieldAcceptingCode pivot h assignmentDegree constraintDegree
              (structuredHNodes basis hhf) nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (fun q => oracle
              (bundledPhysicalGeneralPoint direction pivot (structuredHNodes basis hhf)
                R.1 R.2 q))) := by
  classical
  rcases hzero with ⟨i, c, b, hcloseCurr, hclosePrev, hviolate⟩
  let k := c.val + i.val / h + 1
  let e : (Fin (n + 1) → F) ≃ (Fin (n + 1) → F) :=
    { toFun := rightCyclicShiftIterate k
      invFun := leftCyclicShiftIterate k
      left_inv := leftCyclicShiftIterate_rightCyclicShiftIterate k
      right_inv := rightCyclicShiftIterate_leftCyclicShiftIterate k }
  let Pprev := zeroPhysicalStagePolynomial h c i (P i c.castSucc b)
  let Pcurr := zeroPhysicalStagePolynomial h c i (P i c.succ b)
  have hevalPrev (y : Fin (n + 1) → F) :
      MvPolynomial.eval y Pprev = MvPolynomial.eval (e y) (P i c.castSucc b) := by
    change MvPolynomial.eval y
      (zeroPhysicalStagePolynomial h c i (P i c.castSucc b)) = _
    rw [eval_zeroPhysicalStagePolynomial]
    change MvPolynomial.eval _ _ =
      MvPolynomial.eval (rightCyclicShiftIterate k y) _
    congr 2
    change (rightCyclicShift (F := F))^[i.val / h + 1]
      ((rightCyclicShift (F := F))^[c.val] y) =
        (rightCyclicShift (F := F))^[k] y
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  have hevalCurr (y : Fin (n + 1) → F) :
      MvPolynomial.eval y Pcurr = MvPolynomial.eval (e y) (P i c.succ b) := by
    change MvPolynomial.eval y
      (zeroPhysicalStagePolynomial h c i (P i c.succ b)) = _
    rw [eval_zeroPhysicalStagePolynomial]
    change MvPolynomial.eval _ _ =
      MvPolynomial.eval (rightCyclicShiftIterate k y) _
    congr 2
    change (rightCyclicShift (F := F))^[i.val / h + 1]
      ((rightCyclicShift (F := F))^[c.val] y) =
        (rightCyclicShift (F := F))^[k] y
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  have horaclePrev (y : Fin (n + 1) → F) :
      oracle y (constraintSlot i c.castSucc b) =
        generalEdgeConstraintOfOracle h oracle i c.castSucc b (e y) := by
    simp [generalEdgeConstraintOfOracle, e, k,
      leftCyclicShiftIterate_rightCyclicShiftIterate]
  have hleftSucc (y : Fin (n + 1) → F) :
      leftCyclicShiftIterate (k + 1) (rightCyclicShiftIterate k y) =
        leftCyclicShift y := by
    change (leftCyclicShift (F := F))^[k + 1]
      ((rightCyclicShift (F := F))^[k] y) = leftCyclicShift y
    rw [show k + 1 = Nat.succ k by omega, Function.iterate_succ_apply']
    change leftCyclicShift
      (leftCyclicShiftIterate k (rightCyclicShiftIterate k y)) = leftCyclicShift y
    rw [leftCyclicShiftIterate_rightCyclicShiftIterate]
  have horacleCurr (y : Fin (n + 1) → F) :
      oracle (bundledPhysicalZeroLinePoint (0 : Fin 2) y)
          (constraintSlot i c.succ b) =
        generalEdgeConstraintOfOracle h oracle i c.succ b (e y) := by
    simp only [bundledPhysicalZeroLinePoint]
    unfold generalEdgeConstraintOfOracle
    change oracle (leftCyclicShift y) _ =
      oracle (leftCyclicShiftIterate (c.succ.val + i.val / h + 1)
        (rightCyclicShiftIterate k y)) _
    rw [show c.succ.val + i.val / h + 1 = k + 1 by simp [k]; omega, hleftSucc]
  let rPrev : (Fin (n + 1) → F) → F :=
    generalEdgeConstraintOfOracle h oracle i c.castSucc b
  let rCurr : (Fin (n + 1) → F) → F :=
    generalEdgeConstraintOfOracle h oracle i c.succ b
  let sPrev : (Fin (n + 1) → F) → F := fun y =>
    MvPolynomial.eval y (P i c.castSucc b)
  let sCurr : (Fin (n + 1) → F) → F := fun y =>
    MvPolynomial.eval y (P i c.succ b)
  have hclosePrev' : relativeDistance
      (fun y => oracle (bundledPhysicalZeroLinePoint (1 : Fin 2) y)
        (constraintSlot i c.castSucc b))
      (fun y => MvPolynomial.eval y Pprev) ≤ 8 * ε := by
    calc
      _ = relativeDistance (fun y => rPrev (e y)) (fun y => sPrev (e y)) := by
        congr 1 <;> funext y
        · simpa [rPrev, bundledPhysicalZeroLinePoint] using horaclePrev y
        · simpa [sPrev] using hevalPrev y
      _ = relativeDistance rPrev sPrev := relativeDistance_comp_equiv e rPrev sPrev
      _ ≤ 8 * ε := by simpa [rPrev, sPrev] using hclosePrev
  have hcloseCurr' : relativeDistance
      (fun y => oracle (bundledPhysicalZeroLinePoint (0 : Fin 2) y)
        (constraintSlot i c.succ b))
      (fun y => MvPolynomial.eval y Pcurr) ≤ 8 * ε := by
    calc
      _ = relativeDistance (fun y => rCurr (e y)) (fun y => sCurr (e y)) := by
        congr 1 <;> funext y
        · simpa [rCurr] using horacleCurr y
        · simpa [sCurr] using hevalCurr y
      _ = relativeDistance rCurr sCurr := relativeDistance_comp_equiv e rCurr sCurr
      _ ≤ 8 * ε := by simpa [rCurr, sCurr] using hcloseCurr
  have hdegreePrev : Pprev.totalDegree ≤ correctedConstraintDegree := by
    exact (totalDegree_rename_cyclicShiftPerm_le c.val _).trans
      ((MvPolynomial.totalDegree_rename_le _ _).trans (hdegreeP i c.castSucc b))
  have hdegreeCurr : Pcurr.totalDegree ≤ correctedConstraintDegree := by
    exact (totalDegree_rename_cyclicShiftPerm_le c.val _).trans
      ((MvPolynomial.totalDegree_rename_le _ _).trans (hdegreeP i c.succ b))
  have hviolate' : Pcurr ≠
      mvZeroPropagationInterpolant (0 : Fin (n + 1))
        (structuredHNodes basis hhf) Pprev := by
    exact zeroPropagation_violation_rotate_to_zero c (structuredHNodes basis hhf)
      (layerConjugatedPolynomial h i (P i c.castSucc b))
      (layerConjugatedPolynomial h i (P i c.succ b)) hviolate
  have hbranch (r : AlgebraicTestRandom F Y l n
      (Fintype.card (Fin h → ZMod 2)) pivot) :=
    bundledPhysicalGeneralZeroBranch_avg_distance_ge_claim84 direction pivot
      (structuredHNodes basis hhf) r oracle c i b Pprev Pcurr hdegreePrev hdegreeCurr
      hlineDegree hclosePrev' hcloseCurr' hviolate' hroot
  let C : ℝ := ((Fintype.card (Fin 2 × F) : ℝ) /
      (Fintype.card (zeroPropagationQueryIndex F
        (Fintype.card (Fin h → ZMod 2))) : ℝ)) * ((1 - 19 * ε) / 2)
  have hbranchGeneral : C ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n
          (Fintype.card (Fin h → ZMod 2)) pivot =>
        distanceToCode
          (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n) constraintDegree
            (structuredHNodes basis hhf))
          (fun q => oracle
            (bundledPhysicalGeneralPoint direction pivot (structuredHNodes basis hhf)
              R.1 R.2 (Sum.inr (Sum.inr (Sum.inl q)))))) := by
    let i₀ : Fin l := ⟨0, hl⟩
    let zeroSample : zeroPropagationRandom F l (n + 1) :=
      ⟨0, ⟨i₀, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
    let lowLine : canonicalLineCarrier (F := F) pivot :=
      Classical.choice (nonempty_canonicalLineCarrier pivot)
    let : Nonempty (AlgebraicTestRandom F Y l n
        (Fintype.card (Fin h → ZMod 2)) pivot) :=
      ⟨{
        lowLine := lowLine
        edgeFiber := fun _ => 0
        zeroLine := zeroSample
        identityFiber := fun _ => 0 }⟩
    let : Nonempty (axisLineBase F (n + 1) (0 : Fin (n + 1))) :=
      ⟨⟨fun _ => 0, by simp⟩⟩
    have havg : C ≤ Probability.avg (fun r : AlgebraicTestRandom F Y l n
        (Fintype.card (Fin h → ZMod 2)) pivot =>
      Probability.avg (fun zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1)) =>
        distanceToCode
          (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n) constraintDegree
            (structuredHNodes basis hhf))
          (fun q => oracle
            (bundledPhysicalGeneralPoint direction pivot (structuredHNodes basis hhf)
              r zeroBase (Sum.inr (Sum.inr (Sum.inl q))))))) := by
      rw [← Probability.avg_const (α := AlgebraicTestRandom F Y l n
        (Fintype.card (Fin h → ZMod 2)) pivot) C]
      exact Probability.avg_le_avg hbranch
    calc
      C ≤ _ := havg
      _ = _ := by
        symm
        simpa [GeneralTestRandom] using
          (Probability.avg_prod_eq_avg_avg
            (fun (r : AlgebraicTestRandom F Y l n
                (Fintype.card (Fin h → ZMod 2)) pivot)
              (zeroBase : axisLineBase F (n + 1) (0 : Fin (n + 1))) =>
                distanceToCode
                  (bundledPhysicalGeneralZeroAcceptingCode (l := l) (n := n)
                    constraintDegree (structuredHNodes basis hhf))
                  (fun q => oracle
                    (bundledPhysicalGeneralPoint direction pivot (structuredHNodes basis hhf)
                      r zeroBase (Sum.inr (Sum.inr (Sum.inl q)))))))
  have hscaled := mul_le_mul_of_nonneg_left hbranchGeneral
    (Nat.cast_nonneg (Fintype.card
      (zeroPropagationQueryIndex F (Fintype.card (Fin h → ZMod 2)))))
  have hzeroCarrier := bundledPhysicalGeneralFieldDistance_avg_ge_zero pivot h
    assignmentDegree constraintDegree (structuredHNodes basis hhf) nextLayer edgeFlag edgeNudge
    edgeRule₀ edgeRule₁
    (fun R q => oracle
      (bundledPhysicalGeneralPoint direction pivot (structuredHNodes basis hhf) R.1 R.2 q))
  calc
    (Fintype.card (Fin 2 × F) : ℝ) * ((1 - 19 * ε) / 2) =
        (Fintype.card
          (zeroPropagationQueryIndex F (Fintype.card (Fin h → ZMod 2))) : ℝ) * C := by
      simp only [C]
      have hcard : (Fintype.card
          (zeroPropagationQueryIndex F (Fintype.card (Fin h → ZMod 2))) : ℝ) ≠ 0 := by
        positivity
      field_simp
    _ ≤ _ := hscaled
    _ ≤ _ := hzeroCarrier

end

end
end PCP.BGHSV04
