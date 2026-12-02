import PCP.BGHSV04.Common.AllGood.ClosestPolynomial

/-!
# Choosing low-degree polynomials for all tables at once

The first alternative of Lemma 8.8 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity*, says that some assignment or constraint table is `8ε`-far from the polynomials of
bounded total degree. This file shows that otherwise one can choose, for every table index
simultaneously, a bounded-degree polynomial `8ε`-close to that table
(`lowDegreeAlternative_or_correctedTables`).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-- If every assignment table is `ε`-close to the polynomials of total degree at most `dA` and
every constraint table is `ε`-close to those of total degree at most `dP`, then there are
polynomial families `A` and `P` of these degrees with each table `ε`-close to its polynomial. -/
theorem exists_correctedTables_of_boundedCodeDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l m dA dP : ℕ}
    (actualAssignment : Fin l → (Fin m → F) → F)
    (actualConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    {ε : ℝ}
    (hA : ∀ i,
      distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ dA ∧
                v = fun x => MvPolynomial.eval x Q} (actualAssignment i) < ε)
    (hP : ∀ i j b,
      distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ dP ∧
                v = fun x => MvPolynomial.eval x Q} (actualConstraint i j b) < ε) :
    ∃ A : Fin l → MvPolynomial (Fin m) F,
      ∃ P : Fin l → Fin (m + 1) → Fin 2 → MvPolynomial (Fin m) F,
        (∀ i, (A i).totalDegree ≤ dA) ∧
        (∀ i, relativeDistance (actualAssignment i)
          (fun x => MvPolynomial.eval x (A i)) < ε) ∧
        (∀ i j b,
          (P i j b).totalDegree ≤ dP ∧
          relativeDistance (actualConstraint i j b)
            (fun x => MvPolynomial.eval x (P i j b)) < ε) := by
  let hA' : ∀ i, ∃ Q : MvPolynomial (Fin m) F,
      Q.totalDegree ≤ dA ∧
        relativeDistance (actualAssignment i)
          (fun x => MvPolynomial.eval x Q) < ε := by
    intro i
    exact exists_boundedMvPolynomial_eval_of_distanceToCode_lt
      (actualAssignment i) (hA i)
  let hP' : ∀ i j b, ∃ Q : MvPolynomial (Fin m) F,
      Q.totalDegree ≤ dP ∧
        relativeDistance (actualConstraint i j b)
          (fun x => MvPolynomial.eval x Q) < ε := by
    intro i j b
    exact exists_boundedMvPolynomial_eval_of_distanceToCode_lt
      (actualConstraint i j b) (hP i j b)
  let A : Fin l → MvPolynomial (Fin m) F := fun i => Classical.choose (hA' i)
  let P : Fin l → Fin (m + 1) → Fin 2 → MvPolynomial (Fin m) F :=
    fun i j b => Classical.choose (hP' i j b)
  refine ⟨A, P, ?_, ?_, ?_⟩
  · intro i
    exact (Classical.choose_spec (hA' i)).1
  · intro i
    exact (Classical.choose_spec (hA' i)).2
  · intro i j b
    exact Classical.choose_spec (hP' i j b)

theorem boundedCodeDistance_lt_of_not_lowDegreeAlternative
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l m dA dP : ℕ}
    (actualAssignment : Fin l → (Fin m → F) → F)
    (actualConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    {ε : ℝ}
    (hnot : ¬ (
      (∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin m → F) → F |
              ∃ Q : MvPolynomial (Fin m) F,
                Q.totalDegree ≤ dA ∧
                  v = fun x => MvPolynomial.eval x Q} (actualAssignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin m → F) → F |
              ∃ Q : MvPolynomial (Fin m) F,
                Q.totalDegree ≤ dP ∧
                  v = fun x => MvPolynomial.eval x Q} (actualConstraint i j b)))) :
    (∀ i,
      distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ dA ∧
                v = fun x => MvPolynomial.eval x Q} (actualAssignment i) < 8 * ε) ∧
    (∀ i j b,
      distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ dP ∧
                v = fun x => MvPolynomial.eval x Q} (actualConstraint i j b) < 8 * ε) := by
  constructor
  · intro i
    by_contra hfar
    apply hnot
    left
    exact ⟨i, le_of_not_gt hfar⟩
  · intro i j b
    by_contra hfar
    apply hnot
    right
    exact ⟨i, j, b, le_of_not_gt hfar⟩

/-- The low-degree case split of Lemma 8.8: either some assignment table is `8ε`-far from degree
`dA`, or some constraint table is `8ε`-far from degree `dP`, or there are polynomial families `A`
(degree `≤ dA`) and `P` (degree `≤ dP`) with every table `8ε`-close to its polynomial. -/
theorem lowDegreeAlternative_or_correctedTables
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l m dA dP : ℕ}
    (actualAssignment : Fin l → (Fin m → F) → F)
    (actualConstraint : Fin l → Fin (m + 1) → Fin 2 → (Fin m → F) → F)
    {ε : ℝ} :
    (∃ i,
      (8 * ε : ℝ) ≤
        distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ dA ∧
                v = fun x => MvPolynomial.eval x Q} (actualAssignment i)) ∨
    (∃ i j b,
      (8 * ε : ℝ) ≤
        distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ dP ∧
                v = fun x => MvPolynomial.eval x Q} (actualConstraint i j b)) ∨
    ∃ A : Fin l → MvPolynomial (Fin m) F,
      ∃ P : Fin l → Fin (m + 1) → Fin 2 → MvPolynomial (Fin m) F,
        (∀ i, (A i).totalDegree ≤ dA) ∧
        (∀ i, relativeDistance (actualAssignment i)
          (fun x => MvPolynomial.eval x (A i)) < 8 * ε) ∧
        (∀ i j b,
          (P i j b).totalDegree ≤ dP ∧
          relativeDistance (actualConstraint i j b)
            (fun x => MvPolynomial.eval x (P i j b)) < 8 * ε) := by
  by_cases hAfar : ∃ i,
      (8 * ε : ℝ) ≤
        distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ dA ∧
                v = fun x => MvPolynomial.eval x Q} (actualAssignment i)
  · exact Or.inl hAfar
  by_cases hPfar : ∃ i j b,
      (8 * ε : ℝ) ≤
        distanceToCode
          {v : (Fin m → F) → F |
            ∃ Q : MvPolynomial (Fin m) F,
              Q.totalDegree ≤ dP ∧
                v = fun x => MvPolynomial.eval x Q} (actualConstraint i j b)
  · exact Or.inr (Or.inl hPfar)
  have hnot : ¬ (
      (∃ i,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin m → F) → F |
              ∃ Q : MvPolynomial (Fin m) F,
                Q.totalDegree ≤ dA ∧
                  v = fun x => MvPolynomial.eval x Q} (actualAssignment i)) ∨
      (∃ i j b,
        (8 * ε : ℝ) ≤
          distanceToCode
            {v : (Fin m → F) → F |
              ∃ Q : MvPolynomial (Fin m) F,
                Q.totalDegree ≤ dP ∧
                  v = fun x => MvPolynomial.eval x Q} (actualConstraint i j b))) := by
    intro h
    rcases h with h | h
    · exact hAfar h
    · exact hPfar h
  have hbounds := boundedCodeDistance_lt_of_not_lowDegreeAlternative
    actualAssignment actualConstraint hnot
  exact Or.inr (Or.inr (exists_correctedTables_of_boundedCodeDistance
    (ε := 8 * ε) actualAssignment actualConstraint hbounds.1 hbounds.2))

end

end
end PCP.BGHSV04
