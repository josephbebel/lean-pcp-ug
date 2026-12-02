import PCP.BGHSV04.General.LowDegree.Branch
import PCP.BGHSV04.General.Edge.SoundnessReadback

/-!
# The cyclic relabeling between the Low-Degree and Edge conventions

At general ambient dimension, reading the Edge Test along lines parallel to the last axis recovers
the component tables `generalEdgeAssignmentOfOracle` and `generalEdgeConstraintOfOracle`, which
differ by one global cyclic shift from the tables whose Equation (5) bundle (Ben-Sasson–Goldreich–
Harsha–Sudan–Vadhan, *Robust PCPs of Proximity*) is the given proof oracle. This file defines the
latter tables (`generalRawAssignmentOfOracle`, `generalRawConstraintOfOracle`), shows that they
bundle back to the oracle, and uses this to state Claim 8.1 for a component that is far in the
Edge convention.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-- The assignment table `x ↦ generalEdgeAssignmentOfOracle shiftHeight oracle i (S x)`, whose
Equation (5) bundle is `oracle` (`bundledPhysicalFieldOracle_generalRawTables`); here `S` is
`rightCyclicShift`. -/
def generalRawAssignmentOfOracle
    {F : Type*} {l m : ℕ} (shiftHeight : ℕ)
    (oracle : (Fin m → F) → bundledProofAlphabet F l m)
    (i : Fin l) (x : Fin m → F) : F :=
  generalEdgeAssignmentOfOracle shiftHeight oracle i (rightCyclicShift x)

/-- The constraint-table analogue of `generalRawAssignmentOfOracle`. -/
def generalRawConstraintOfOracle
    {F : Type*} {l m : ℕ} (shiftHeight : ℕ)
    (oracle : (Fin m → F) → bundledProofAlphabet F l m)
    (i : Fin l) (j : Fin (m + 1)) (b : Fin 2) (x : Fin m → F) : F :=
  generalEdgeConstraintOfOracle shiftHeight oracle i j b (rightCyclicShift x)

/-- The tables `generalRawAssignmentOfOracle` and `generalRawConstraintOfOracle` bundle back to
`oracle` under Equation (5): `bundledPhysicalFieldOracle` of them is `oracle`. -/
theorem bundledPhysicalFieldOracle_generalRawTables
    {F : Type*} {l m : ℕ} (shiftHeight : ℕ)
    (oracle : (Fin m → F) → bundledProofAlphabet F l m) :
    bundledPhysicalFieldOracle shiftHeight
        (generalRawAssignmentOfOracle shiftHeight oracle)
        (generalRawConstraintOfOracle shiftHeight oracle) = oracle := by
  funext x s
  cases s with
  | inl i =>
      change oracle
          (leftCyclicShiftIterate (i.val / shiftHeight + 1)
            (rightCyclicShift (rightCyclicShiftIterate (i.val / shiftHeight) x)))
          (assignmentSlot i) = oracle x (assignmentSlot i)
      have hpoint : rightCyclicShift (rightCyclicShiftIterate (i.val / shiftHeight) x) =
          rightCyclicShiftIterate (i.val / shiftHeight + 1) x := by
        change (rightCyclicShift (F := F))
            ((rightCyclicShift (F := F))^[i.val / shiftHeight] x) =
          (rightCyclicShift (F := F))^[i.val / shiftHeight + 1] x
        rw [Function.iterate_succ_apply']
      rw [hpoint]
      rw [leftCyclicShiftIterate_rightCyclicShiftIterate]
  | inr q =>
      rcases q with ⟨i, j, b⟩
      change oracle
          (leftCyclicShiftIterate (j.val + i.val / shiftHeight + 1)
            (rightCyclicShift
              (rightCyclicShiftIterate (j.val + i.val / shiftHeight) x)))
          (constraintSlot i j b) = oracle x (constraintSlot i j b)
      have hpoint :
          rightCyclicShift (rightCyclicShiftIterate (j.val + i.val / shiftHeight) x) =
            rightCyclicShiftIterate (j.val + i.val / shiftHeight + 1) x := by
        change (rightCyclicShift (F := F))
            ((rightCyclicShift (F := F))^[j.val + i.val / shiftHeight] x) =
          (rightCyclicShift (F := F))^[j.val + i.val / shiftHeight + 1] x
        rw [Function.iterate_succ_apply']
      rw [hpoint]
      rw [leftCyclicShiftIterate_rightCyclicShiftIterate]

/-- Claim 8.1 for a component that is far in the Edge convention.

There is `α > 0` such that, under the listed conditions and `2ε ≤ α`, if one of the tables
`generalEdgeAssignmentOfOracle shiftHeight oracle i` is `2³²·ε`-far from total degree `(n + 1)·dA`,
or one of the tables `generalEdgeConstraintOfOracle shiftHeight oracle i j b` is `2³²·ε`-far from
total degree `(n + 1)·dP`, then `|F| · 2ε` is at most
`|bundledPhysicalGeneralQuerySlot F nodeCount|` times the average distance of `oracle`'s field
view to its accepting code. The proof shifts the far table once
(`distanceToCode_comp_rightCyclicShift_ge`), so that it becomes a table of
`generalRawAssignmentOfOracle` or `generalRawConstraintOfOracle`, and applies
`exists_bundledPhysicalGeneralLowDegree_fieldDistance_avg_ge_constant` to those tables, which
bundle back to `oracle`. -/
theorem exists_bundledPhysicalGeneralLowDegree_edgeRelabel_fieldDistance_avg_ge_constant :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
        (Y : Type) [Fintype Y] [Nonempty Y]
        (l n nodeCount shiftHeight dA dP : ℕ) (lambda ε : ℝ)
        (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
        (nodes : Fin nodeCount → F)
        (nextLayer : Fin l → Fin l)
        (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
        (edgeRule₀ edgeRule₁ :
          (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
        (oracle : (Fin (n + 1) → F) → bundledProofAlphabet F l (n + 1)),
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
        ((∃ i : Fin l,
            (2 ^ 32 * ε : ℝ) ≤
              distanceToCode
                {v : (Fin (n + 1) → F) → F |
                  ∃ Q : MvPolynomial (Fin (n + 1)) F,
                    Q.totalDegree ≤ (n + 1) * dA ∧
                      v = fun x => MvPolynomial.eval x Q}
                (generalEdgeAssignmentOfOracle shiftHeight oracle i)) ∨
          (∃ (i : Fin l) (j : Fin (n + 2)) (b : Fin 2),
            (2 ^ 32 * ε : ℝ) ≤
              distanceToCode
                {v : (Fin (n + 1) → F) → F |
                  ∃ Q : MvPolynomial (Fin (n + 1)) F,
                    Q.totalDegree ≤ (n + 1) * dP ∧
                      v = fun x => MvPolynomial.eval x Q}
                (generalEdgeConstraintOfOracle shiftHeight oracle i j b))) →
        (Fintype.card F : ℝ) * (2 * ε) ≤
          (Fintype.card (bundledPhysicalGeneralQuerySlot F nodeCount) : ℝ) *
            Probability.avg (fun R : GeneralTestRandom F Y l n nodeCount pivot =>
              distanceToCode
                (bundledPhysicalGeneralFieldAcceptingCode pivot shiftHeight dA dP nodes
                  nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ R.1)
                (fun q => oracle
                  (bundledPhysicalGeneralPoint direction pivot nodes R.1 R.2 q))) := by
  obtain ⟨α, hα, hclaim⟩ :=
    exists_bundledPhysicalGeneralLowDegree_fieldDistance_avg_ge_constant
  refine ⟨α, hα, ?_⟩
  intro F _ _ _ Y _ _ l n nodeCount shiftHeight dA dP lambda ε direction pivot nodes nextLayer edgeFlag
    edgeNudge edgeRule₀ edgeRule₁ oracle hl hdir hdA hdP hdim hlambda0 hbias hlambda
    hcardY hε hεα hbranch
  apply hclaim F Y l n nodeCount shiftHeight dA dP lambda ε direction pivot nodes nextLayer edgeFlag
    edgeNudge edgeRule₀ edgeRule₁
    (generalRawAssignmentOfOracle shiftHeight oracle)
    (generalRawConstraintOfOracle shiftHeight oracle) oracle hl hdir hdA hdP hdim hlambda0 hbias
    hlambda hcardY hε hεα
  · intro x
    exact congrFun (bundledPhysicalFieldOracle_generalRawTables shiftHeight oracle) x
  · rcases hbranch with hA | hP
    · left
      rcases hA with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      change (2 ^ 32 * ε : ℝ) ≤
        distanceToCode
          {v : (Fin (n + 1) → F) → F |
            ∃ Q : MvPolynomial (Fin (n + 1)) F,
              Q.totalDegree ≤ (n + 1) * dA ∧
                v = fun x => MvPolynomial.eval x Q}
          (fun x => generalEdgeAssignmentOfOracle shiftHeight oracle i (rightCyclicShift x))
      exact distanceToCode_comp_rightCyclicShift_ge
        (generalEdgeAssignmentOfOracle shiftHeight oracle i) hi
    · right
      rcases hP with ⟨i, j, b, hijb⟩
      refine ⟨i, j, b, ?_⟩
      change (2 ^ 32 * ε : ℝ) ≤
        distanceToCode
          {v : (Fin (n + 1) → F) → F |
            ∃ Q : MvPolynomial (Fin (n + 1)) F,
              Q.totalDegree ≤ (n + 1) * dP ∧
                v = fun x => MvPolynomial.eval x Q}
          (fun x =>
            generalEdgeConstraintOfOracle shiftHeight oracle i j b (rightCyclicShift x))
      exact distanceToCode_comp_rightCyclicShift_ge
        (generalEdgeConstraintOfOracle shiftHeight oracle i j b) hijb

end

end
end PCP.BGHSV04
