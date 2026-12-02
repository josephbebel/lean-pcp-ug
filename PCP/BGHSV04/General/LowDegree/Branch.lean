import PCP.BGHSV04.General.LowDegree.BundledBranch
import PCP.BGHSV04.General.FieldDistance
import PCP.BGHSV04.Bundle.Physical.AcceptingWord

/-!
# Claim 8.1 for the whole algebraic-test view at general ambient dimension

Claim 8.1 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*, handles the
Low-Degree alternative of Lemma 8.8: some assignment or constraint table is far from low degree.
This file transfers that bound from the Low-Degree test to the whole algebraic-test field view of
the general-dimensional bundled verifier (indexed by `bundledPhysicalGeneralQuerySlot`). It shows
that the accepting code of that view is nonempty, bounds the averaged distance of the whole view
from below by its Low-Degree part, and combines this with
`exists_bundledPhysicalLowDegree_bundleDistance_avg_ge_constant`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-- The accepting code of every general-dimensional algebraic-test field view is nonempty. A witness
is zero on the Low-Degree, Zero-Propagation and Identity queries; on the Edge queries its
assignment entries are zero and its two constraint entries are the values the Edge rule forces at
those inputs. -/
theorem bundledPhysicalGeneralFieldAcceptingCode_nonempty
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (pivot : Y → Fin (n + 1))
    (shiftHeight assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r).Nonempty := by
  classical
  let edgePoint (i : Fin l) (t : F) :=
    rightCyclicShiftIterate (i.1 / shiftHeight + 1) (lastCoordinateFiberPoint r.edgeFiber t)
  let bundleView : bundledPhysicalGeneralQuerySlot F h →
      bundledProofAlphabet F l (n + 1) := fun q ↦
    match q with
    | Sum.inl _ => fun _ => 0
    | Sum.inr (Sum.inl q) => bundledPhysicalAcceptingEdgeSymbol edgePoint edgeRule₀ edgeRule₁ q
    | Sum.inr (Sum.inr (Sum.inl _)) => fun _ => 0
    | Sum.inr (Sum.inr (Sum.inr _)) => fun _ => 0
  refine ⟨bundleView, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      simpa [bundledPhysicalGeneralFieldView, bundleView] using
        lowDegreeLineAccepts_zero (F := F) assignmentDegree
    · intro i j b
      simpa [bundledPhysicalGeneralFieldView, bundleView] using
        lowDegreeLineAccepts_zero (F := F) constraintDegree
    · intro i t
      exact bundledPhysicalAcceptingEdgeSymbol_mem_edgeConsistencyCode
        edgePoint edgeRule₀ edgeRule₁ nextLayer edgeFlag edgeNudge i t
    · intro i t
      simp [bundledPhysicalGeneralFieldView, bundleView]
  · intro i c b
    simpa [bundleView] using
      zeroPropagationQueryAccepts_zero (F := F) constraintDegree nodes

/-- The average distance of the whole algebraic-test field view, weighted by the size of its query
set, is at least `|F|` times the average distance of its Low-Degree part. -/
theorem bundledPhysicalGeneralFieldDistance_avg_ge_lowDegree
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
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t : F => view R (Sum.inl t))) ≤
      (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
        Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (view R)) := by
  have hpoint (R : GeneralTestRandom F Y l n h pivot) :
      (Fintype.card F : ℝ) *
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree))
            (fun t : F => view R (Sum.inl t)) ≤
        (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
          distanceToCode
            (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight assignmentDegree
              constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
            (view R) := by
    have hsplit := bundledPhysicalGeneralFieldDistance_ge_lowDegree_add_tail pivot shiftHeight
      assignmentDegree constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      R.1 (bundledPhysicalGeneralFieldAcceptingCode_nonempty pivot shiftHeight assignmentDegree
        constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1) (view R)
    exact (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _))).trans hsplit
  have havg := Probability.avg_le_avg hpoint
  simpa only [Probability.avg_mul_left] using havg

/-- Claim 8.1 for the whole algebraic-test field view at general ambient dimension. There is
`α > 0` such that, under the degree, dimension and small-bias conditions listed and `2ε ≤ α`, if
some assignment table is `2^32 ε`-far from degree `(n + 1)·dA` or some constraint table is
`2^32 ε`-far from degree `(n + 1)·dP`, then `|F| · 2ε` is at most
`|bundledPhysicalGeneralQuerySlot F h|` times the average distance of the decoded proof's field view
to its accepting code. -/
theorem exists_bundledPhysicalGeneralLowDegree_fieldDistance_avg_ge_constant :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (l n h shiftHeight dA dP : ℕ) (lambda ε : ℝ)
        (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
        (nodes : Fin h → F)
        (nextLayer : Fin l → Fin l)
        (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
        (edgeRule₀ edgeRule₁ :
          (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
        (assignment : Fin l → (Fin (n + 1) → F) → F)
        (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
        (decodedAt : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1)),
        0 < l →
        (∀ y : Y, direction y (pivot y) ≠ 0) →
        5 * dA ≤ Fintype.card F →
        5 * dP ≤ Fintype.card F →
        ((n : ℝ) + 1) ≤ α * (Fintype.card F : ℝ) / fieldBitSize F →
        0 ≤ lambda →
        finiteFieldSmallBias (F := F) direction lambda →
        lambda ≤ α / (((n : ℝ) + 1) * fieldBitSize F) →
        (Fintype.card Y : ℝ) ≤ (Fintype.card F : ℝ) ^ (n + 1) →
        0 < ε →
        2 * ε ≤ α →
        (∀ x, bundledPhysicalFieldOracle shiftHeight assignment constraint x = decodedAt x) →
        ((∃ i : Fin l,
            (2 ^ 32 * ε : ℝ) ≤
              distanceToCode
                {v : (Fin (n + 1) → F) → F |
                  ∃ Q : MvPolynomial (Fin (n + 1)) F,
                    Q.totalDegree ≤ (n + 1) * dA ∧
                      v = fun x => MvPolynomial.eval x Q} (assignment i)) ∨
          (∃ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
            (2 ^ 32 * ε : ℝ) ≤
              distanceToCode
                {v : (Fin (n + 1) → F) → F |
                  ∃ Q : MvPolynomial (Fin (n + 1)) F,
                    Q.totalDegree ≤ (n + 1) * dP ∧
                      v = fun x => MvPolynomial.eval x Q} (constraint i j b))) →
        (Fintype.card F : ℝ) * (2 * ε) ≤
          (Fintype.card (bundledPhysicalGeneralQuerySlot F h) : ℝ) *
            Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
              distanceToCode
                (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight dA dP nodes
                  nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
                (fun q => decodedAt
                  (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q))) := by
  obtain ⟨α, hα, hclaim⟩ := exists_bundledPhysicalLowDegree_bundleDistance_avg_ge_constant
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ Y _ _ l n h shiftHeight dA dP lambda ε direction pivot nodes nextLayer
    edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint decodedAt hl hdir hdA hdP
    hdim hlambda0 hbias hlambda hcardY hε hεα hphysical hbranch
  have hlow := hclaim F Y l n h shiftHeight dA dP lambda ε direction pivot nodes assignment
    constraint decodedAt hl hdir hdA hdP hdim hlambda0 hbias hlambda hcardY hε hεα hphysical
    hbranch
  let : Nonempty (axisLineBase F (n + 1) (0 : Fin (n + 1))) :=
    ⟨⟨fun _ => 0, by simp⟩⟩
  have hlowGeneral : 2 * ε ≤
      Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
        distanceToCode
          (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
            (assignmentDegree := dA) (constraintDegree := dP))
          (fun t : F => decodedAt
            (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 (Sum.inl t)))) := by
    calc
      2 * ε ≤ Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := dA) (constraintDegree := dP))
            (fun t : F => decodedAt
              (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t)))) := hlow
      _ = Probability.avg (fun R : GeneralTestRandom F Y l n h pivot =>
          distanceToCode
            (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
              (assignmentDegree := dA) (constraintDegree := dP))
            (fun t : F => decodedAt
              (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 (Sum.inl t)))) := by
        symm
        simpa [GeneralTestRandom, bundledPhysicalGeneralPoint,
          bundledPhysicalAlgebraicPoint] using
          (Probability.avg_product_right_const
            (f := fun r : AlgebraicTestRandom F Y l n h pivot =>
              distanceToCode
                (bundledLowDegreeCode (F := F) (l := l) (m := n + 1)
                  (assignmentDegree := dA) (constraintDegree := dP))
                (fun t : F => decodedAt
                  (bundledPhysicalAlgebraicPoint direction pivot nodes r (Sum.inl t)))))
  exact (mul_le_mul_of_nonneg_left hlowGeneral (Nat.cast_nonneg _)).trans
    (bundledPhysicalGeneralFieldDistance_avg_ge_lowDegree pivot shiftHeight dA dP nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      (fun R q => decodedAt
        (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q)))

end

end
end PCP.BGHSV04
