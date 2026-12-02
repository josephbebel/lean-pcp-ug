import PCP.BGHSV04.Common.Edge.Residuals

/-!
# The Equation (3) residual polynomials over a general ambient space

Part of the general-`m` proof of Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*. For low-degree polynomials
`A`, `P` approximating the assignment and constraint tables, this file constructs the two
multivariate residuals of Equation (3) (stage-zero constraint polynomial minus Edge rule) with
their degree bounds. Unlike the case `m = 1`, no restriction to an affine line is taken: all
ambient variables remain, for the Schwartz–Zippel step of Claim 8.3.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

set_option maxHeartbeats 2400000 in
/-- **The Equation (3) residuals over a general ambient space.**

There are polynomials `Q₀ j`, `Q₁ j` whose evaluations are `P j 0 0 - structuredEdgeRule₀ …` and
`P j 0 1 - structuredEdgeRule₁ …` at every point (the rules applied to `A j`, `A (j+1)` and
`A (j+1)` at the structured neighbour), of total degree at most
`max constraintDegree (16 · assignmentDegree)` and
`max constraintDegree (psiDegree · max gateDegree assignmentDegree)` respectively. If Equation (3)
fails somewhere at component `i`, then `Q₀ i ≠ 0` or `Q₁ i ≠ 0`. -/
theorem structuredGeneralEdge_residualPolynomials
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f h m l assignmentDegree constraintDegree gateDegree psiDegree : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (A : Fin l → MvPolynomial (Fin m) F)
    (P : Fin l → Fin (m + 1) → Fin 2 → MvPolynomial (Fin m) F)
    (hdegreeA : ∀ j, (A j).totalDegree ≤ assignmentDegree)
    (hdegreeP : ∀ j k b, (P j k b).totalDegree ≤ constraintDegree)
    (hgate : ∀ j, (gatePolynomial j).totalDegree ≤ gateDegree)
    (hpsi : psi1.totalDegree ≤ psiDegree)
    (i : Fin l)
    (hnot : ¬ ∀ x : Fin m → F,
      (MvPolynomial.eval x (P i 0 0), MvPolynomial.eval x (P i 0 1)) =
        structuredASConstraintValue basis hh4 hhf hm hhh hl
          psi1 gatePolynomial A i x) :
    ∃ Q₀ Q₁ : Fin l → MvPolynomial (Fin m) F,
      (∀ j x,
        MvPolynomial.eval x (Q₀ j) =
          MvPolynomial.eval x (P j 0 0) -
            structuredEdgeRule₀ basis hh4 (j, x)
              (MvPolynomial.eval x (A j))
              (MvPolynomial.eval x (A (wrappedDeBruijnLayerSuccessor hl j)))
              (MvPolynomial.eval
                (structuredNeighborOneAt basis hhf hm hhh j.1 x)
                (A (wrappedDeBruijnLayerSuccessor hl j)))) ∧
      (∀ j x,
        MvPolynomial.eval x (Q₁ j) =
          MvPolynomial.eval x (P j 0 1) -
            structuredEdgeRule₁ psi1 gatePolynomial (j, x)
              (MvPolynomial.eval x (A j))
              (MvPolynomial.eval x (A (wrappedDeBruijnLayerSuccessor hl j)))
              (MvPolynomial.eval
                (structuredNeighborOneAt basis hhf hm hhh j.1 x)
                (A (wrappedDeBruijnLayerSuccessor hl j)))) ∧
      (∀ j, (Q₀ j).totalDegree ≤
        max constraintDegree
          (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree)) ∧
      (∀ j, (Q₁ j).totalDegree ≤
        max constraintDegree (psiDegree * max gateDegree assignmentDegree)) ∧
      (Q₀ i ≠ 0 ∨ Q₁ i ≠ 0) := by
  classical
  let nextLayer : Fin l → Fin l := wrappedDeBruijnLayerSuccessor hl
  let neighborPolynomial : Fin l → Fin m → MvPolynomial (Fin m) F := fun j =>
    structuredNeighborOneAtPolynomial basis hhf hm hhh j.1
  let psi0 : Polynomial F := structuredAssignmentPolynomial basis hh4
  let target₀ : Fin l → MvPolynomial (Fin m) F := fun j =>
    MvPolynomial.aeval (fun _ : Fin 1 => A j)
      (Polynomial.toMvPolynomial (0 : Fin 1) psi0)
  let target₁ : Fin l → MvPolynomial (Fin m) F := fun j =>
    MvPolynomial.aeval ![
      gatePolynomial j,
      A j,
      A (nextLayer j),
      MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j))] psi1
  let Q₀ : Fin l → MvPolynomial (Fin m) F := fun j => P j 0 0 - target₀ j
  let Q₁ : Fin l → MvPolynomial (Fin m) F := fun j => P j 0 1 - target₁ j
  have hneighbor (j : Fin l) (q : Fin m) :
      (neighborPolynomial j q).totalDegree ≤ 1 := by
    by_cases hq : q = ⟨(j.1 / h) % m, Nat.mod_lt _ hm⟩
    · subst q
      simp only [neighborPolynomial, structuredNeighborOneAtPolynomial, ↓reduceIte]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    · simp [neighborPolynomial, structuredNeighborOneAtPolynomial, hq]
  have hneighborA (j : Fin l) :
      (MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j))).totalDegree ≤
        assignmentDegree := by
    have hcomp := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      (neighborPolynomial j) (hneighbor j) (A (nextLayer j))
    calc
      _ ≤ (A (nextLayer j)).totalDegree * 1 := hcomp
      _ ≤ assignmentDegree * 1 := Nat.mul_le_mul_right 1 (hdegreeA (nextLayer j))
      _ = assignmentDegree := by simp
  have htarget₀_eval (j : Fin l) (x : Fin m → F) :
      MvPolynomial.eval x (target₀ j) =
        structuredEdgeRule₀ basis hh4 (j, x)
          (MvPolynomial.eval x (A j))
          (MvPolynomial.eval x (A (nextLayer j)))
          (MvPolynomial.eval
            (structuredNeighborOneAt basis hhf hm hhh j.1 x) (A (nextLayer j))) := by
    rw [show target₀ j = MvPolynomial.aeval (fun _ : Fin 1 => A j)
      (Polynomial.toMvPolynomial (0 : Fin 1) psi0) by rfl]
    rw [eval_aeval_eq_aeval_eval, MvPolynomial.aeval_toMvPolynomial]
    simp [structuredEdgeRule₀, psi0]
  have htarget₁_eval (j : Fin l) (x : Fin m → F) :
      MvPolynomial.eval x (target₁ j) =
        structuredEdgeRule₁ psi1 gatePolynomial (j, x)
          (MvPolynomial.eval x (A j))
          (MvPolynomial.eval x (A (nextLayer j)))
          (MvPolynomial.eval
            (structuredNeighborOneAt basis hhf hm hhh j.1 x) (A (nextLayer j))) := by
    rw [show target₁ j = MvPolynomial.aeval ![
      gatePolynomial j, A j, A (nextLayer j),
      MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j))] psi1 by rfl]
    rw [eval_aeval_eq_aeval_eval]
    have hneighborEval :
        MvPolynomial.eval x
            (MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j))) =
          MvPolynomial.eval
            (structuredNeighborOneAt basis hhf hm hhh j.1 x) (A (nextLayer j)) := by
      rw [eval_aeval_eq_aeval_eval, eval_structuredNeighborOneAtPolynomial]
      rw [MvPolynomial.aeval_eq_eval]
    have hcoordinateEval :
        (fun q : Fin 4 => MvPolynomial.eval x
          (![gatePolynomial j, A j, A (nextLayer j),
            MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j))] q)) =
          ![MvPolynomial.eval x (gatePolynomial j),
            MvPolynomial.eval x (A j),
            MvPolynomial.eval x (A (nextLayer j)),
            MvPolynomial.eval
              (structuredNeighborOneAt basis hhf hm hhh j.1 x) (A (nextLayer j))] := by
      funext q
      fin_cases q
      · rfl
      · rfl
      · rfl
      · exact hneighborEval
    rw [hcoordinateEval]
    rfl
  have hpsi0 :
      (Polynomial.toMvPolynomial (0 : Fin 1) psi0).totalDegree ≤
        Fintype.card (Fin 4 → ZMod 2) := by
    calc
      _ ≤ psi0.natDegree :=
        totalDegree_polynomial_toMvPolynomial_le_natDegree (0 : Fin 1) psi0
      _ = Fintype.card (Fin 4 → ZMod 2) := by
        simpa [psi0] using (natDegree_structuredAssignmentPolynomial_eq_card basis hh4)
  have htarget₀_degree (j : Fin l) :
      (target₀ j).totalDegree ≤
        Fintype.card (Fin 4 → ZMod 2) * assignmentDegree := by
    have hcomp := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      (fun _ : Fin 1 => A j) (fun _ => hdegreeA j)
      (Polynomial.toMvPolynomial (0 : Fin 1) psi0)
    calc
      _ ≤ (Polynomial.toMvPolynomial (0 : Fin 1) psi0).totalDegree *
          assignmentDegree := by simpa [target₀] using hcomp
      _ ≤ Fintype.card (Fin 4 → ZMod 2) * assignmentDegree :=
        Nat.mul_le_mul_right assignmentDegree hpsi0
  have htarget₁_degree (j : Fin l) :
      (target₁ j).totalDegree ≤ psiDegree * max gateDegree assignmentDegree := by
    have hcoordinates : ∀ q : Fin 4,
        (![gatePolynomial j, A j, A (nextLayer j),
          MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j))] q).totalDegree ≤
          max gateDegree assignmentDegree := by
      intro q
      fin_cases q
      · exact (hgate j).trans (le_max_left _ _)
      · exact (hdegreeA j).trans (le_max_right _ _)
      · exact (hdegreeA (nextLayer j)).trans (le_max_right _ _)
      · exact (hneighborA j).trans (le_max_right _ _)
    have hcomp := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
      ![gatePolynomial j, A j, A (nextLayer j),
        MvPolynomial.aeval (neighborPolynomial j) (A (nextLayer j))]
      hcoordinates psi1
    have hbase : (target₁ j).totalDegree ≤
        psi1.totalDegree * max gateDegree assignmentDegree := by
      simpa [target₁] using hcomp
    exact hbase.trans (Nat.mul_le_mul_right _ hpsi)
  have hQ₀_eval (j : Fin l) (x : Fin m → F) :
      MvPolynomial.eval x (Q₀ j) =
        MvPolynomial.eval x (P j 0 0) -
          structuredEdgeRule₀ basis hh4 (j, x)
            (MvPolynomial.eval x (A j))
            (MvPolynomial.eval x (A (nextLayer j)))
            (MvPolynomial.eval
              (structuredNeighborOneAt basis hhf hm hhh j.1 x) (A (nextLayer j))) := by
    simp only [Q₀, MvPolynomial.eval_sub]
    rw [htarget₀_eval]
  have hQ₁_eval (j : Fin l) (x : Fin m → F) :
      MvPolynomial.eval x (Q₁ j) =
        MvPolynomial.eval x (P j 0 1) -
          structuredEdgeRule₁ psi1 gatePolynomial (j, x)
            (MvPolynomial.eval x (A j))
            (MvPolynomial.eval x (A (nextLayer j)))
            (MvPolynomial.eval
              (structuredNeighborOneAt basis hhf hm hhh j.1 x) (A (nextLayer j))) := by
    simp only [Q₁, MvPolynomial.eval_sub]
    rw [htarget₁_eval]
  have hQ₀_degree (j : Fin l) : (Q₀ j).totalDegree ≤
      max constraintDegree
        (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) := by
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le_max (hdegreeP j 0 0) (htarget₀_degree j))
  have hQ₁_degree (j : Fin l) : (Q₁ j).totalDegree ≤
      max constraintDegree (psiDegree * max gateDegree assignmentDegree) := by
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le_max (hdegreeP j 0 1) (htarget₁_degree j))
  have hnonzero : Q₀ i ≠ 0 ∨ Q₁ i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hnot
    intro x
    rw [structuredASConstraintValue_eq_structuredEdgeRules]
    apply Prod.ext
    · exact sub_eq_zero.mp (by
        simpa [hzero.1, nextLayer] using (hQ₀_eval i x).symm)
    · exact sub_eq_zero.mp (by
        simpa [hzero.2, nextLayer] using (hQ₁_eval i x).symm)
  exact ⟨Q₀, Q₁, hQ₀_eval, hQ₁_eval, hQ₀_degree, hQ₁_degree, hnonzero⟩

end

end
end PCP.BGHSV04
