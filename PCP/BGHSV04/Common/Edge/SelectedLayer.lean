import PCP.BGHSV04.Common.Edge.Residuals
import PCP.BGHSV04.Common.Edge.CorrectedIdentity

/-!
# Claim 8.3 on a single layer

This file proves the single-layer form of Claim 8.3 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan,
*Robust PCPs of Proximity*. If one edge residual is nonzero on a given layer `i`, the corrected
tables satisfy the edge rule on that layer with probability at most `degreeBound / |F|`
(`structuredEdge_correctedCode_eventProb_le_of_nonzero_residual_at`), and the expected edge
distance is at least `(1 / l) · (1 - 41ε) / 5`
(`algebraicTestFieldView_edgeDistance_avg_ge_claim83_at_of_univariate_identity`). The residual is
assumed nonzero on the one layer `i` only, as in Case 4 of the analysis in §8.1.
-/

namespace PCP.BGHSV04
section

open PCP.ALMSS
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 5000000 in
/-- If the corrected edge tables are univariate polynomials of the given degrees on each layer,
the residual degrees are at most `degreeBound`, and one of the two edge residuals on layer `i` is
nonzero, then the corrected view on layer `i` satisfies the edge rule with probability at most
`degreeBound / |F|`. -/
theorem structuredEdge_correctedCode_eventProb_le_of_nonzero_residual_at
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {f l : ℕ} [Nonempty (Fin l)]
    (basis : Module.Basis (Fin f) (ZMod 2) F) (hh4 : 4 ≤ f)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin 1) F)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin 1 → F)) → F)
    (q₀ q₁ qa qb₀ qb₁ : Fin l → Polynomial F)
    (i : Fin l)
    (gateDegree assignmentDegree qDegree₀ qDegree₁ b₀Degree b₁Degree psiDegree
      degreeBound : ℕ)
    (hp₀ : ∀ x, p₀' x = (q₀ x.1).eval (x.2 0))
    (hp₁ : ∀ x, p₁' x = (q₁ x.1).eval (x.2 0))
    (hpa : ∀ x, a' x = (qa x.1).eval (x.2 0))
    (hpb₀ : ∀ x, b₀' x = (qb₀ x.1).eval (x.2 0))
    (hpb₁ : ∀ x, b₁' x = (qb₁ x.1).eval (x.2 0))
    (hgate : ∀ j, (gatePolynomial j).totalDegree ≤ gateDegree)
    (hassignment : ∀ j, (qa j).natDegree ≤ assignmentDegree)
    (hq₀ : ∀ j, (q₀ j).natDegree ≤ qDegree₀)
    (hq₁ : ∀ j, (q₁ j).natDegree ≤ qDegree₁)
    (hqb₀ : ∀ j, (qb₀ j).natDegree ≤ b₀Degree)
    (hqb₁ : ∀ j, (qb₁ j).natDegree ≤ b₁Degree)
    (hpsi : psi1.totalDegree ≤ psiDegree)
    (hresDegree₀ :
      max qDegree₀ (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤ degreeBound)
    (hresDegree₁ :
      max qDegree₁
        (psiDegree * max gateDegree (max assignmentDegree (max b₀Degree b₁Degree))) ≤
      degreeBound)
    (hnonzero :
      q₀ i - (structuredAssignmentPolynomial basis hh4).comp (qa i) ≠ 0 ∨
      q₁ i - MvPolynomial.aeval
        ![MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) (gatePolynomial i),
          qa i, qb₀ i, qb₁ i] psi1 ≠ 0) :
    Probability.eventProb (fun x : Fin 1 → F =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
        edgeConsistencyCode (structuredEdgeRule₀ basis hh4)
          (structuredEdgeRule₁ psi1 gatePolynomial) (i, x)) ≤
      (degreeBound : ℝ) / (Fintype.card F : ℝ) := by
  obtain ⟨r₀, r₁, hr₀, hr₁, hev₀, hev₁, hdeg₀all, hdeg₁all⟩ :=
    structuredEdge_residualPolynomial_natDegree_le basis hh4 psi1 gatePolynomial
      p₀' p₁' a' b₀' b₁' q₀ q₁ qa qb₀ qb₁
      gateDegree assignmentDegree qDegree₀ qDegree₁ b₀Degree b₁Degree psiDegree
      hp₀ hp₁ hpa hpb₀ hpb₁ hgate hassignment hq₀ hq₁ hqb₀ hqb₁ hpsi
  have hpoly₀ : ∀ x : Fin 1 → F,
      (r₀ i).eval (x 0) =
        p₀' (i, x) - (structuredEdgeRule₀ basis hh4) (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) := by
    intro x
    simpa using hev₀ (i, x)
  have hpoly₁ : ∀ x : Fin 1 → F,
      (r₁ i).eval (x 0) =
        p₁' (i, x) - (structuredEdgeRule₁ psi1 gatePolynomial) (i, x)
          (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) := by
    intro x
    simpa using hev₁ (i, x)
  have hdeg₀ : (r₀ i).natDegree ≤ degreeBound :=
    (hdeg₀all i).trans hresDegree₀
  have hdeg₁ : (r₁ i).natDegree ≤ degreeBound :=
    (hdeg₁all i).trans hresDegree₁
  have hnonzero' : r₀ i ≠ 0 ∨ r₁ i ≠ 0 := by
    simpa [hr₀, hr₁] using hnonzero
  exact edgeConsistency_eventProb_le_of_univariate_identity_at
    (structuredEdgeRule₀ basis hh4) (structuredEdgeRule₁ psi1 gatePolynomial)
    p₀' p₁' a' b₀' b₁' r₀ r₁ i hpoly₀ hpoly₁ hdeg₀ hdeg₁ hnonzero'

set_option maxHeartbeats 5000000 in
/-- Claim 8.3 on layer `i`: if the five edge tables on layer `i` are `8ε`-close to corrected tables
whose residuals on layer `i` are univariate polynomials of degree `≤ d`, one of them nonzero, and
`d / |F| ≤ ε`, then the expected distance of the edge test's view from acceptance is at least
`(1 / l) · (1 - 41ε) / 5`. -/
theorem algebraicTestFieldView_edgeDistance_avg_ge_claim83_at_of_univariate_identity
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ} [Nonempty (Fin l)]
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (i : Fin l)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin 1 → F)) → F)
    (q₀ q₁ : Fin l → Polynomial F)
    (hclose₀ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (constraintSlot i 0 0) ≠
        p₀' (i, x)) ≤ 8 * ε)
    (hclose₁ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (constraintSlot i 0 1) ≠
        p₁' (i, x)) ≤ 8 * ε)
    (hclose₂ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (assignmentSlot i) ≠
        a' (i, x)) ≤ 8 * ε)
    (hclose₃ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint (gamma₀ i x)
          (assignmentSlot (nextLayer i)) ≠ b₀' (i, x)) ≤ 8 * ε)
    (hclose₄ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint (gamma₁ i x)
          (assignmentSlot (nextLayer i)) ≠ b₁' (i, x)) ≤ 8 * ε)
    (hpoly₀ : ∀ (x : Fin 1 → F),
      (q₀ i).eval (x 0) =
        p₀' (i, x) - edgeRule₀ (i, x) (a' (i, x))
          (b₀' (i, x)) (b₁' (i, x)))
    (hpoly₁ : ∀ (x : Fin 1 → F),
      (q₁ i).eval (x 0) =
        p₁' (i, x) - edgeRule₁ (i, x) (a' (i, x))
          (b₀' (i, x)) (b₁' (i, x)))
    (hdeg₀ : (q₀ i).natDegree ≤ d)
    (hdeg₁ : (q₁ i).natDegree ≤ d)
    (hnonzero : q₀ i ≠ 0 ∨ q₁ i ≠ 0)
    (hdegree : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    (1 / (Fintype.card (Fin l) : ℝ)) * ((1 - 41 * ε) / 5) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q : edgeQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl q)))) := by
  have hidentity := edgeConsistency_eventProb_le_of_univariate_identity_at
    edgeRule₀ edgeRule₁ p₀' p₁' a' b₀' b₁' q₀ q₁ i hpoly₀ hpoly₁ hdeg₀ hdeg₁ hnonzero
  have hidentity' : Probability.eventProb (fun x : Fin 1 → F =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
        edgeConsistencyCode edgeRule₀ edgeRule₁ (i, x)) ≤ ε :=
    hidentity.trans hdegree
  exact algebraicTestFieldView_edgeDistance_avg_ge_claim83_at
    assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁
    edgeRule₀ edgeRule₁ i p₀' p₁' a' b₀' b₁'
    hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hidentity'

end

end
end PCP.BGHSV04
