import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Robustness.TailDistance
import PCP.BGHSV04.Common.Identity.TailTransport

/-!
# Claim 8.2 in the terminal alternative of the common two-index verifier

In the terminal alternative `commonTwoIndexTerminalAlternative`, some last-row constraint table
is `8ε`-close to a nonzero polynomial of degree at most `d`. This file applies Claim 8.2 of
Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan (*Robust PCPs of Proximity*) to that table: it is
`1 - 9ε` far from the all-zero code
(`commonTwoIndex_terminalAlternative_identityComponentDistance`), and averaged over the random line
the identity-test view is at distance at least `(1 - 9ε) / (2l)` from the identity code
(`commonTwoIndex_terminalAlternative_identityFieldDistance`).
It also bounds the identity-test distance by the distance of the whole algebraic test view
(`algebraicTestFieldDistance_ge_identityTail`). These are field-valued statements; the transfer
to binary symbols is done separately.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 5000000 in
/-- If the algebraic test accepts some view, the identity-test tail of any field view is no
farther from the identity code, in absolute (unnormalized) Hamming count, than the whole view is
from the views the algebraic test accepts. -/
theorem algebraicTestFieldDistance_ge_identityTail
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l h : ℕ}
    [decAlg : DecidableEq (algebraicQuerySlot F l 0 h)]
    (hl : 0 < l)
    (pivot : Y → Fin 1)
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (fieldView : algebraicQuerySlot F l 0 h → F)
    (hC : ({view : algebraicQuerySlot F l 0 h → F |
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r view}).Nonempty) :
    (Fintype.card (identityQuerySlot F l) : ℝ) *
        distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) ≤
          (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
        distanceToCode
          {view : algebraicQuerySlot F l 0 h → F |
            algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r view}
          fieldView := by
  classical
  let : DecidableEq (algebraicQuerySlot F l 0 h) := decAlg
  let : Nonempty (lowDegreeQuerySlot F l 1) :=
    ⟨Sum.inl (⟨⟨0, hl⟩, 0⟩)⟩
  let : Nonempty (edgeQuerySlot F l) :=
    ⟨(⟨0, hl⟩, 0, 0)⟩
  let : Nonempty (zeroPropagationQueryIndex F h) :=
    ⟨Sum.inl (0, 0)⟩
  let : Nonempty (identityQuerySlot F l) :=
    ⟨(⟨0, hl⟩, 0, 0)⟩
  have hC' := hC
  rcases hC' with ⟨c, hc⟩
  have hCtail :
      ({view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l → F |
        algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}).Nonempty := by
    refine ⟨fun q => c (Sum.inr q), ?_⟩
    change algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r
      (fun q => c (Sum.inr q))
    change algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r c at hc
    exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
  let : Nonempty (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
      identityQuerySlot F l) := ⟨Sum.inl (⟨0, hl⟩, 0, 0)⟩
  have hdec :
      (instDecidableEqSum : DecidableEq (algebraicQuerySlot F l 0 h)) = decAlg :=
    Subsingleton.elim _ _
  have hsplit := algebraicTestFieldDistance_ge_lowDegree_add_tail
    pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r fieldView hC
  rw [hdec] at hsplit
  have htail := algebraicTailDistance_ge_edge_add_zero_add_identity
    pivot constraintDegree nodes edgeRule₀ edgeRule₁ r
    (fun q => fieldView (Sum.inr q)) hCtail
  have hlowNonneg :
      0 ≤ (Fintype.card (lowDegreeQuerySlot F l 1) : ℝ) *
          distanceToCode
          {view : lowDegreeQuerySlot F l 1 → F |
            algebraicLowDegreeAccepts assignmentDegree constraintDegree view}
          (fun q => fieldView (Sum.inl q)) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hedgeNonneg :
      0 ≤ (Fintype.card (edgeQuerySlot F l) : ℝ) *
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q => fieldView (Sum.inr (Sum.inl q))) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hzeroNonneg :
      0 ≤ (Fintype.card (zeroPropagationQueryIndex F h) : ℝ) *
        distanceToCode
          {view : zeroPropagationQueryIndex F h → F |
            algebraicZeroPropagationAccepts constraintDegree nodes view}
          (fun q => fieldView (Sum.inr (Sum.inr (Sum.inl q)))) := by
    exact mul_nonneg (Nat.cast_nonneg _) (distanceToCode_nonneg _ _)
  have hidentityTail :
      (Fintype.card (identityQuerySlot F l) : ℝ) *
          distanceToCode
            {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
            (fun q => fieldView (Sum.inr (Sum.inr (Sum.inr q)))) ≤
        (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l) : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                identityQuerySlot F l → F |
              algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
            (fun q => fieldView (Sum.inr q)) := by
    linarith [htail, hedgeNonneg, hzeroNonneg]
  have hfull :
      (Fintype.card (edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
          identityQuerySlot F l) : ℝ) *
          distanceToCode
            {view : edgeQuerySlot F l ⊕ zeroPropagationQueryIndex F h ⊕
                identityQuerySlot F l → F |
              algebraicTailAccepts pivot constraintDegree nodes edgeRule₀ edgeRule₁ r view}
            (fun q => fieldView (Sum.inr q)) ≤
        (Fintype.card (algebraicQuerySlot F l 0 h) : ℝ) *
          distanceToCode
            {view : algebraicQuerySlot F l 0 h → F |
              algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes edgeRule₀ edgeRule₁ r view}
            fieldView := by
    exact (le_add_of_nonneg_left hlowNonneg).trans (by
      simpa using hsplit)
  exact hidentityTail.trans hfull

/-- Claim 8.2 at the violating component, undiluted: in the terminal alternative, if
`d / |F| ≤ ε`, some last-row constraint table `(i, b)` is at relative distance at least `1 - 9ε`
from the all-zero function on the line's `|F|` points.

In contrast, `commonTwoIndex_terminalAlternative_identityFieldDistance` measures the distance on
the whole `l`-component identity query slot `identityQuerySlot F l`, where the violating
component contributes only a `1 / (2l)` fraction. In the paper one bundled symbol carries all `l`
components, so the violating component already forces a `1 - 9ε` fraction of the bundled symbols
on the line to change; this statement is the per-component bound used for that bundled
count. -/
theorem commonTwoIndex_terminalAlternative_identityComponentDistance
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l d : ℕ} {ε : ℝ}
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ d)
    (hterminal : commonTwoIndexTerminalAlternative ε constraint P)
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    ∃ (i : Fin l) (b : Fin 2),
      1 - 9 * ε ≤
        distanceToCode ({fun _ => 0} : Set ((Fin 1 → F) → F))
          (fun z : Fin 1 → F => constraint i (Fin.last 1) b z) := by
  classical
  rcases hterminal with ⟨i, b, hclose, x, hnonzero⟩
  refine ⟨i, b, ?_⟩
  have hPne : P i (Fin.last 1) b ≠ 0 := by
    intro hP
    apply hnonzero
    rw [hP]
    simp
  have hcloseEvent : Probability.eventProb (fun y : Fin 1 → F =>
      constraint i (Fin.last 1) b y ≠ MvPolynomial.eval y (P i (Fin.last 1) b)) ≤ 8 * ε := by
    have hrel : relativeDistance (constraint i (Fin.last 1) b)
        (fun y : Fin 1 → F => MvPolynomial.eval y (P i (Fin.last 1) b)) =
        Probability.eventProb (fun y : Fin 1 → F =>
          constraint i (Fin.last 1) b y ≠ MvPolynomial.eval y (P i (Fin.last 1) b)) := by
      unfold relativeDistance hammingDistance
      rw [Probability.eventProb_eq_filter_card_div]
      simp
    rw [← hrel]
    exact hclose
  have hselected : 1 - 9 * ε ≤
      Probability.avg (fun y : Fin 1 → F =>
        identityTestDistance (fun z : Fin 1 → F => constraint i (Fin.last 1) b z) y) :=
    identityTest_expectedDistance_ge_claim82
      (P i (Fin.last 1) b)
      (fun y : Fin 1 → F => constraint i (Fin.last 1) b y)
      hPne (hdegree i (Fin.last 1) b) hcloseEvent hroot
  rw [distanceToZeroCode_eq_avg_identityTestDistance]
  exact hselected

set_option maxHeartbeats 5000000 in
/-- Claim 8.2 averaged over the random line: in the terminal alternative, if `d / |F| ≤ ε`, the
expected distance of the identity-test view from the identity code is at least
`(1 - 9ε) / |Fin l × Fin 2|`. -/
theorem commonTwoIndex_terminalAlternative_identityFieldDistance
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
    (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ d)
    (hterminal : commonTwoIndexTerminalAlternative ε constraint P)
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) * (1 - 9 * ε) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q : identityQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q))))) := by
  classical
  let : Nonempty (identityQuerySlot F l) :=
    ⟨(⟨0, hl⟩, 0, 0)⟩
  rcases hterminal with ⟨i, b, hclose, x, hnonzero⟩
  have hPne : P i (Fin.last 1) b ≠ 0 := by
    intro hP
    apply hnonzero
    rw [hP]
    simp
  have hcloseEvent : Probability.eventProb (fun y : Fin 1 → F =>
      constraint i (Fin.last 1) b y ≠ MvPolynomial.eval y (P i (Fin.last 1) b)) ≤ 8 * ε := by
    have hrel : relativeDistance (constraint i (Fin.last 1) b)
        (fun y : Fin 1 → F => MvPolynomial.eval y (P i (Fin.last 1) b)) =
        Probability.eventProb (fun y : Fin 1 → F =>
          constraint i (Fin.last 1) b y ≠ MvPolynomial.eval y (P i (Fin.last 1) b)) := by
      unfold relativeDistance hammingDistance
      rw [Probability.eventProb_eq_filter_card_div]
      simp
    rw [← hrel]
    exact hclose
  have hselected : 1 - 9 * ε ≤
      Probability.avg (fun y : Fin 1 → F =>
        identityTestDistance (fun z : Fin 1 → F => constraint i (Fin.last 1) b z) y) := by
    exact identityTest_expectedDistance_ge_claim82
      (P i (Fin.last 1) b)
      (fun y : Fin 1 → F => constraint i (Fin.last 1) b y)
      hPne (hdegree i (Fin.last 1) b) hcloseEvent hroot
  let fiber : Fin l × Fin 2 → ℝ := fun ib =>
    Probability.avg (fun y : Fin 1 → F =>
      identityTestDistance
        (fun z : Fin 1 → F => constraint ib.1 (Fin.last 1) ib.2 z) y)
  have hfiber : 1 - 9 * ε ≤ fiber (i, b) := by
    simpa [fiber] using hselected
  have hfiberNonneg : ∀ ib, 0 ≤ fiber ib := by
    intro ib
    exact Probability.avg_nonneg (fun y => by
      simp [identityTestDistance]
      split <;> positivity)
  have hsum : fiber (i, b) ≤ ∑ ib : Fin l × Fin 2, fiber ib := by
    exact Finset.single_le_sum (fun ib _ => hfiberNonneg ib) (Finset.mem_univ (i, b))
  have hcardNonneg : (0 : ℝ) ≤ (Fintype.card (Fin l × Fin 2) : ℝ) :=
    Nat.cast_nonneg _
  have haggregate :
      (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) * (1 - 9 * ε) ≤
        Probability.avg fiber := by
    calc
      (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) * (1 - 9 * ε) ≤
          (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) * fiber (i, b) := by
        exact mul_le_mul_of_nonneg_left hfiber (by positivity)
      _ = fiber (i, b) / (Fintype.card (Fin l × Fin 2) : ℝ) := by ring
      _ ≤ (∑ ib : Fin l × Fin 2, fiber ib) /
          (Fintype.card (Fin l × Fin 2) : ℝ) :=
        div_le_div_of_nonneg_right hsum hcardNonneg
      _ = Probability.avg fiber := by rfl
  calc
    (1 / (Fintype.card (Fin l × Fin 2) : ℝ)) * (1 - 9 * ε) ≤ Probability.avg fiber := haggregate
    _ = Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : identityQuerySlot F l → F | algebraicIdentityAccepts view}
          (fun q : identityQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr q))))) := by
      symm
      simpa [fiber] using
        (algebraicTestFieldView_identityDistance_avg_eq assignment constraint direction pivot
          nodes nextLayer gamma₀ gamma₁)

end
end
end PCP.BGHSV04
