import PCP.BGHSV04.Robustness.SchwartzZippel
import PCP.BGHSV04.Robustness.Claim83
import PCP.BGHSV04.Robustness.TapeMarginals
import PCP.BGHSV04.Robustness.ComponentDistance

/-!
# The Edge-Consistency identity event over a general ambient space

Part of Claim 8.3 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity,
Shorter PCPs and Applications to Coding*. The robustness estimate
`edgeConsistency_expectedDistance_ge_claim83` (in `PCP.BGHSV04.Robustness.Claim83`) and the
averaging results built on it (`algebraicTestFieldView_edgeDistance_avg_ge_claim83`,
`algebraicTestFieldView_edgeComponentDistance_eq_avg`) hold in every ambient dimension: they take
the identity hypothesis in the probabilistic form

```
Pr_x[ the five corrected values satisfy Equation (3) at x ] ≤ ε.
```

For `m = 1` this hypothesis is discharged by
`edgeConsistency_eventProb_le_of_univariate_identity_at` (in
`PCP.BGHSV04.Common.Edge.CorrectedIdentity`), which transports the ambient space to `F` along
`F ≃ (Fin 1 → F)` and applies the univariate root count
`PCP.polynomial_zero_eventProb_le_natDegree_div_card`. Neither step applies for `m ≥ 2`.

`edgeConsistency_eventProb_le_of_mvIdentity_at` discharges it for general `m`: the defect in
Equation (3) is a multivariate polynomial `Q`, the identity event implies that `Q` vanishes at the
sampled point, and the Schwartz–Zippel lemma (`eventProb_eval_eq_zero_le_totalDegree`) bounds that
probability by `deg Q / |F|`. This is the `κmd/|F|` term of Claim 8.3 in the paper.
`algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_general` is the resulting Claim 8.3
bound at one component.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 800000 in
/-- **The Equation (3) identity event over a general ambient space.**

If the Edge-Consistency defect at component `i` is given by multivariate polynomials `Q₀, Q₁`
of total degree at most `D`, at least one of which is nonzero, then the probability that the five
corrected values satisfy Equation (3) at a uniformly random ambient point is at most `D/|F|`.

This is the general-`m` analogue of `edgeConsistency_eventProb_le_of_univariate_identity_at`; it
supplies the identity hypothesis of
`algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_general`. -/
theorem edgeConsistency_eventProb_le_of_mvIdentity_at
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {l d D : ℕ}
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin d → F)) → F → F → F → F)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin d → F)) → F)
    (Q₀ Q₁ : Fin l → MvPolynomial (Fin d) F)
    (i : Fin l)
    (hpoly₀ : ∀ x : Fin d → F,
      MvPolynomial.eval x (Q₀ i) =
        p₀' (i, x) - edgeRule₀ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))
    (hpoly₁ : ∀ x : Fin d → F,
      MvPolynomial.eval x (Q₁ i) =
        p₁' (i, x) - edgeRule₁ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))
    (hdeg₀ : (Q₀ i).totalDegree ≤ D)
    (hdeg₁ : (Q₁ i).totalDegree ≤ D)
    (hnonzero : Q₀ i ≠ 0 ∨ Q₁ i ≠ 0) :
    Probability.eventProb (fun x : Fin d → F =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
        edgeConsistencyCode edgeRule₀ edgeRule₁ (i, x)) ≤
      (D : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hFnonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  rcases hnonzero with hq₀ | hq₁
  · have hmono : ∀ x : Fin d → F,
        (edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
          edgeConsistencyCode edgeRule₀ edgeRule₁ (i, x)) →
        MvPolynomial.eval x (Q₀ i) = 0 := by
      intro x hx
      have hcode : p₀' (i, x) =
          edgeRule₀ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) := by
        simpa [edgeConsistencyView, edgeConsistencyCode] using hx.1
      rw [hpoly₀ x, hcode, sub_self]
    refine le_trans (Probability.eventProb_mono hmono) ?_
    refine (eventProb_eval_eq_zero_le_totalDegree hq₀).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdeg₀) hFnonneg
  · have hmono : ∀ x : Fin d → F,
        (edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
          edgeConsistencyCode edgeRule₀ edgeRule₁ (i, x)) →
        MvPolynomial.eval x (Q₁ i) = 0 := by
      intro x hx
      have hcode : p₁' (i, x) =
          edgeRule₁ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)) := by
        simpa [edgeConsistencyView, edgeConsistencyCode] using hx.2
      rw [hpoly₁ x, hcode, sub_self]
    refine le_trans (Probability.eventProb_mono hmono) ?_
    refine (eventProb_eval_eq_zero_le_totalDegree hq₁).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdeg₁) hFnonneg

set_option maxHeartbeats 4000000 in
/-- **Claim 8.3 at one component, over a general ambient space.**

If the five tables read by the Edge test at component `i` are each `8ε`-close to
`p₀', p₁', a', b₀', b₁'` and these satisfy Equation (3) with probability at most `ε`, then the
expected distance of the component-`i` Edge view of `algebraicTestFieldView` from
`bundledPhysicalAlgebraicEdgeComponentCode` is at least `(1 - 41ε)/5`.

This is the general-`m` analogue of
`algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_at`. It uses
`edgeConsistency_expectedDistance_ge_claim83` and the fiberwise identity
`algebraicTestFieldView_edgeComponentDistance_eq_avg`, which hold in every dimension. Where the
`m = 1` proof uses that a last-coordinate fiber is a single point (so the average over the random
string is constant, `Probability.avg_const`), this proof reindexes the average with
`avg_algebraicTestRandom_edgeFiber_point`. -/
theorem algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_general
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l n h : ℕ} {ε : ℝ} (hl : 0 < l)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (i : Fin l)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin (n + 1) → F)) → F)
    (hclose₀ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      bundledFieldOracle assignment constraint x
          (constraintSlot i (0 : Fin (n + 1 + 1)) 0) ≠ p₀' (i, x)) ≤ 8 * ε)
    (hclose₁ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      bundledFieldOracle assignment constraint x
          (constraintSlot i (0 : Fin (n + 1 + 1)) 1) ≠ p₁' (i, x)) ≤ 8 * ε)
    (hclose₂ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      bundledFieldOracle assignment constraint x (assignmentSlot i) ≠ a' (i, x)) ≤ 8 * ε)
    (hclose₃ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      bundledFieldOracle assignment constraint (gamma₀ i x)
          (assignmentSlot (nextLayer i)) ≠ b₀' (i, x)) ≤ 8 * ε)
    (hclose₄ : Probability.eventProb (fun x : Fin (n + 1) → F =>
      bundledFieldOracle assignment constraint (gamma₁ i x)
          (assignmentSlot (nextLayer i)) ≠ b₁' (i, x)) ≤ 8 * ε)
    (hidentity : Probability.eventProb (fun x : Fin (n + 1) → F =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
        edgeConsistencyCode edgeRule₀ edgeRule₁ (i, x)) ≤ ε) :
    (1 - 41 * ε) / 5 ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l n h pivot =>
        distanceToCode
          (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
          (fun q : Fin 5 × F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl (i, q.1, q.2))))) := by
  classical
  have hFne : Nonempty F := ⟨0⟩
  have hamb : Nonempty (Fin (n + 1) → F) := ⟨fun _ => 0⟩
  let P₀ : (Fin l × (Fin (n + 1) → F)) → F := fun z =>
    bundledFieldOracle assignment constraint z.2 (constraintSlot z.1 (0 : Fin (n + 1 + 1)) 0)
  let P₁ : (Fin l × (Fin (n + 1) → F)) → F := fun z =>
    bundledFieldOracle assignment constraint z.2 (constraintSlot z.1 (0 : Fin (n + 1 + 1)) 1)
  let A : (Fin l × (Fin (n + 1) → F)) → F := fun z =>
    bundledFieldOracle assignment constraint z.2 (assignmentSlot z.1)
  let B₀ : (Fin l × (Fin (n + 1) → F)) → F := fun z =>
    bundledFieldOracle assignment constraint (gamma₀ z.1 z.2) (assignmentSlot (nextLayer z.1))
  let B₁ : (Fin l × (Fin (n + 1) → F)) → F := fun z =>
    bundledFieldOracle assignment constraint (gamma₁ z.1 z.2) (assignmentSlot (nextLayer z.1))
  let edgeDist : (Fin l × (Fin (n + 1) → F)) → ℝ := fun z =>
    edgeConsistencyDistance edgeRule₀ edgeRule₁ P₀ P₁ A B₀ B₁ z
  -- Claim 8.3 at the violating component, from the dimension-free estimate
  have hfixed := edgeConsistency_expectedDistance_ge_claim83
    (Ω := Fin (n + 1) → F)
    (fun x : Fin (n + 1) → F => edgeRule₀ (i, x))
    (fun x : Fin (n + 1) → F => edgeRule₁ (i, x))
    (fun x : Fin (n + 1) → F => P₀ (i, x))
    (fun x : Fin (n + 1) → F => P₁ (i, x))
    (fun x : Fin (n + 1) → F => A (i, x))
    (fun x : Fin (n + 1) → F => B₀ (i, x))
    (fun x : Fin (n + 1) → F => B₁ (i, x))
    (fun x : Fin (n + 1) → F => p₀' (i, x))
    (fun x : Fin (n + 1) → F => p₁' (i, x))
    (fun x : Fin (n + 1) → F => a' (i, x))
    (fun x : Fin (n + 1) → F => b₀' (i, x))
    (fun x : Fin (n + 1) → F => b₁' (i, x))
    hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hidentity
  have hfixed' : (1 - 41 * ε) / 5 ≤
      Probability.avg (fun x : Fin (n + 1) → F => edgeDist (i, x)) := hfixed
  -- the fiberwise identity, then reindex the average over the random string as one over
  -- ambient points
  have hpoint : ∀ r : AlgebraicTestRandom F Y l n h pivot,
      distanceToCode
          (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
          (fun q : Fin 5 × F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl (i, q.1, q.2)))) =
        Probability.avg (fun t : F => edgeDist (i, lastCoordinateFiberPoint r.edgeFiber t)) := by
    intro r
    exact algebraicTestFieldView_edgeComponentDistance_eq_avg assignment constraint direction
      pivot nodes nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁ r i
  rw [show (fun r : AlgebraicTestRandom F Y l n h pivot =>
      distanceToCode
        (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
        (fun q : Fin 5 × F =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr (Sum.inl (i, q.1, q.2))))) =
      fun r : AlgebraicTestRandom F Y l n h pivot =>
        Probability.avg (fun t : F => edgeDist (i, lastCoordinateFiberPoint r.edgeFiber t)) from
    funext hpoint]
  rw [avg_algebraicTestRandom_edgeFiber_point (Y := Y) (h := h) (pivot := pivot) hl
    (fun x : Fin (n + 1) → F => edgeDist (i, x))]
  exact hfixed'

end

end
end PCP.BGHSV04
